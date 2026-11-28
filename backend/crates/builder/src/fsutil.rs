//! Atomic staging and publication of the output directory.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::error::BuildError;

/// A fresh staging directory that is removed on drop unless published.
pub(crate) struct StagingDir {
    path: PathBuf,
    keep: bool,
}

impl StagingDir {
    /// Create a hidden sibling directory next to `out`.
    pub(crate) fn new(out: &Path) -> Result<Self, BuildError> {
        let parent = out
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent).map_err(|source| BuildError::Write {
            path: parent.to_path_buf(),
            source,
        })?;
        let name = out
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("web-data");
        for attempt in 0..16_u32 {
            let candidate = parent.join(format!(
                ".{name}.tmp-{}-{}-{attempt}",
                std::process::id(),
                unique_nanos()
            ));
            match fs::create_dir(&candidate) {
                Ok(()) => {
                    return Ok(Self {
                        path: candidate,
                        keep: false,
                    });
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(source) => {
                    return Err(BuildError::Write {
                        path: candidate,
                        source,
                    });
                }
            }
        }
        Err(BuildError::Write {
            path: parent.join(format!(".{name}.tmp")),
            source: std::io::Error::other("could not allocate a staging directory"),
        })
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    /// Atomically replace `out` with the staged tree.
    pub(crate) fn publish(mut self, out: &Path) -> Result<(), BuildError> {
        if out.exists() {
            let name = out
                .file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("web-data");
            let old = out.with_file_name(format!(
                ".{name}.old-{}-{}",
                std::process::id(),
                unique_nanos()
            ));
            fs::rename(out, &old).map_err(|source| BuildError::Write {
                path: out.to_path_buf(),
                source,
            })?;
            if let Err(source) = fs::rename(&self.path, out) {
                let _ = fs::rename(&old, out);
                return Err(BuildError::Write {
                    path: out.to_path_buf(),
                    source,
                });
            }
            self.keep = true;
            let removed = if old.is_dir() {
                fs::remove_dir_all(&old)
            } else {
                fs::remove_file(&old)
            };
            if let Err(error) = removed {
                tracing::warn!(path = %old.display(), %error, "could not remove previous output tree");
            }
            Ok(())
        } else {
            fs::rename(&self.path, out).map_err(|source| BuildError::Write {
                path: out.to_path_buf(),
                source,
            })?;
            self.keep = true;
            Ok(())
        }
    }
}

impl Drop for StagingDir {
    fn drop(&mut self) {
        if !self.keep {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

fn unique_nanos() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or_default()
}

/// Read and deserialize a JSON file.
pub(crate) fn read_json<T: DeserializeOwned>(path: &Path) -> Result<T, BuildError> {
    let bytes = fs::read(path).map_err(|source| BuildError::Read {
        path: path.to_path_buf(),
        source,
    })?;
    serde_json::from_slice(&bytes).map_err(|source| BuildError::Json {
        path: path.to_path_buf(),
        source,
    })
}

/// Read a UTF-8 text file.
pub(crate) fn read_text(path: &Path) -> Result<String, BuildError> {
    fs::read_to_string(path).map_err(|source| BuildError::Read {
        path: path.to_path_buf(),
        source,
    })
}

/// Serialize a value to a JSON file, creating parent directories.
pub(crate) fn write_json<T: Serialize>(
    path: &Path,
    value: &T,
    pretty: bool,
) -> Result<(), BuildError> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|source| BuildError::Write {
            path: parent.to_path_buf(),
            source,
        })?;
    }
    let file = fs::File::create(path).map_err(|source| BuildError::Write {
        path: path.to_path_buf(),
        source,
    })?;
    let mut writer = std::io::BufWriter::new(file);
    let result = if pretty {
        serde_json::to_writer_pretty(&mut writer, value)
    } else {
        serde_json::to_writer(&mut writer, value)
    };
    result.map_err(|source| BuildError::Json {
        path: path.to_path_buf(),
        source,
    })?;
    use std::io::Write;
    writer.flush().map_err(|source| BuildError::Write {
        path: path.to_path_buf(),
        source,
    })
}
