use std::net::SocketAddr;
use std::path::PathBuf;

use anyhow::Context;
use clap::Parser;
use notes_server::{Config, create_state, serve};
use tracing_subscriber::EnvFilter;

#[derive(Debug, Parser)]
#[command(
    name = "notes-server",
    version,
    about = "Serve generated math notes web data"
)]
struct Cli {
    /// Address to bind.
    #[arg(long, default_value = "127.0.0.1:4100")]
    bind: SocketAddr,

    /// Generated web data directory.
    #[arg(long, default_value = "build/web-data")]
    data_dir: PathBuf,

    /// Built Vite client directory.
    #[arg(long, default_value = "frontend/dist")]
    web_dist: PathBuf,

    /// Directory containing downloadable PDFs.
    #[arg(long, default_value = "build")]
    downloads_dir: PathBuf,
}

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info")),
        )
        .with_target(false)
        .init();
    let cli = Cli::parse();
    let config = Config {
        data_dir: cli.data_dir,
        web_dist: cli.web_dist,
        downloads_dir: cli.downloads_dir,
    };
    let state = create_state(&config).context("failed to load web data")?;
    serve(state, cli.bind).await.context("server failed")
}
