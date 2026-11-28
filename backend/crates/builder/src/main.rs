use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;
use notes_builder::{BlueprintBuildOptions, BuildOptions, build, build_blueprint_only};
use tracing_subscriber::EnvFilter;

#[derive(Debug, Parser)]
#[command(
    name = "notes-builder",
    version,
    about = "Build web data or a Blueprint from Typst HTML and Lean references"
)]
struct Cli {
    /// Directory containing book-structure.json and <slug>.html files.
    #[arg(long, default_value = "build/web-raw")]
    web_raw: PathBuf,

    /// Directory containing diagram SVGs.
    #[arg(long, default_value = "build/diagram/svg")]
    diagrams: PathBuf,

    /// Directory containing the Lean extractor index (optional).
    #[arg(long, default_value = "build/lean-index")]
    lean_index: PathBuf,

    /// Output directory for the generated web data.
    #[arg(long, conflicts_with_all = ["blueprint_refs", "blueprint_out"])]
    out: Option<PathBuf>,

    /// JSON file containing compact `{book_refs}` Lean badges.
    #[arg(long, requires = "blueprint_out")]
    blueprint_refs: Option<PathBuf>,

    /// Output directory containing per-part Blueprint JSON files.
    #[arg(long, requires = "blueprint_refs")]
    blueprint_out: Option<PathBuf>,

    /// Fail when a Lean book reference points at a missing label.
    #[arg(long)]
    strict_refs: bool,
}

fn main() -> ExitCode {
    tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info")),
        )
        .with_target(false)
        .init();
    let cli = Cli::parse();
    match (cli.blueprint_refs, cli.blueprint_out) {
        (Some(blueprint_refs), Some(blueprint_out)) => {
            let options = BlueprintBuildOptions {
                web_raw: cli.web_raw,
                blueprint_refs,
                blueprint_out,
                strict_refs: cli.strict_refs,
            };
            match build_blueprint_only(&options) {
                Ok(report) => {
                    tracing::info!(
                        pages = report.pages,
                        labels = report.labels,
                        nodes = report.nodes,
                        warnings = report.warnings.len(),
                        "Blueprint written to {}",
                        options.blueprint_out.display()
                    );
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    tracing::error!(error = %error, "build failed");
                    ExitCode::FAILURE
                }
            }
        }
        (None, None) => {
            let options = BuildOptions {
                web_raw: cli.web_raw,
                diagrams: cli.diagrams,
                lean_index: cli.lean_index,
                out: cli.out.unwrap_or_else(|| BuildOptions::default().out),
                strict_refs: cli.strict_refs,
            };
            match build(&options) {
                Ok(report) => {
                    tracing::info!(
                        build_id = %report.build_id,
                        pages = report.pages,
                        labels = report.labels,
                        lean_modules = report.lean_modules,
                        lean_decls = report.lean_decls,
                        search_docs = report.search_docs,
                        warnings = report.warnings.len(),
                        "web data written to {}",
                        options.out.display()
                    );
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    tracing::error!(error = %error, "build failed");
                    ExitCode::FAILURE
                }
            }
        }
        _ => unreachable!("Clap requires both Blueprint flags together"),
    }
}

#[cfg(test)]
mod tests {
    use clap::Parser;

    use super::Cli;

    #[test]
    fn blueprint_options_are_paired_and_exclude_site_output() {
        assert!(Cli::try_parse_from(["notes-builder", "--blueprint-refs", "refs.json"]).is_err());
        assert!(Cli::try_parse_from(["notes-builder", "--blueprint-out", "out"]).is_err());
        assert!(
            Cli::try_parse_from([
                "notes-builder",
                "--blueprint-refs",
                "refs.json",
                "--blueprint-out",
                "out",
                "--out",
                "site",
            ])
            .is_err()
        );
    }

    #[test]
    fn site_output_remains_optional_for_the_full_build() {
        let cli = Cli::try_parse_from(["notes-builder"]).expect("default full-site CLI");
        assert!(cli.out.is_none());
    }
}
