#[cfg(feature = "disk-cache")]
use std::path::PathBuf;

use etas_cache::CacheNamespace;
#[cfg(feature = "disk-cache")]
use etas_cache::DiskArtifactStorePolicy;

#[cfg(feature = "disk-cache")]
use crate::artifact::DiskCacheAccess;
use crate::artifact::FRONTEND_CACHE_NAMESPACE;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrontendSessionOptions {
    pub cache: FrontendCacheConfig,
    pub cache_namespace: CacheNamespace,
    /// Capacity-based byte budget for derived RAM artifacts, not live snapshots.
    pub memory_cache_byte_budget: u64,
}

impl FrontendSessionOptions {
    pub fn memory_only() -> Self {
        Self {
            cache: FrontendCacheConfig::MemoryOnly,
            cache_namespace: CacheNamespace::new(FRONTEND_CACHE_NAMESPACE),
            memory_cache_byte_budget: etas_cache::DEFAULT_MEMORY_CACHE_BYTES,
        }
    }

    #[cfg(feature = "disk-cache")]
    pub fn disk_cache(root: impl Into<PathBuf>) -> Self {
        Self {
            cache: FrontendCacheConfig::Disk {
                root: root.into(),
                access: DiskCacheAccess::read_write(),
                policy: DiskArtifactStorePolicy::default(),
            },
            cache_namespace: CacheNamespace::new(FRONTEND_CACHE_NAMESPACE),
            memory_cache_byte_budget: etas_cache::DEFAULT_MEMORY_CACHE_BYTES,
        }
    }

    pub fn with_cache(mut self, cache: FrontendCacheConfig) -> Self {
        self.cache = cache;
        self
    }

    pub fn with_memory_cache_byte_budget(mut self, bytes: u64) -> Self {
        self.memory_cache_byte_budget = bytes;
        self
    }

    pub fn with_cache_namespace(mut self, namespace: impl Into<String>) -> Self {
        self.cache_namespace = CacheNamespace::new(namespace);
        self
    }

    #[cfg(feature = "disk-cache")]
    pub fn with_disk_cache_access(mut self, access: DiskCacheAccess) -> Self {
        if let FrontendCacheConfig::Disk {
            access: current, ..
        } = &mut self.cache
        {
            *current = access;
        }
        self
    }
}

impl Default for FrontendSessionOptions {
    fn default() -> Self {
        Self::memory_only()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrontendCacheConfig {
    MemoryOnly,
    #[cfg(feature = "disk-cache")]
    Disk {
        root: PathBuf,
        access: DiskCacheAccess,
        policy: DiskArtifactStorePolicy,
    },
}
