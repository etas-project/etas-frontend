use etas_cache::{
    ArtifactKey, ArtifactMeta, ArtifactStore, CacheResult, CachedArtifact, InvalidationReport,
    InvalidationSelector, MemoryArtifactStore, TypedArtifactStore,
};

use crate::artifact::DiskCacheAccess;
#[cfg(feature = "disk-cache")]
use crate::artifact::FrontendDiskArtifactStore;

use super::{FrontendCacheConfig, FrontendSessionOptions};

pub enum FrontendSessionStore {
    Memory(MemoryArtifactStore),
    #[cfg(feature = "disk-cache")]
    Disk(Box<FrontendDiskArtifactStore>),
}

impl FrontendSessionStore {
    pub fn from_options(options: &FrontendSessionOptions) -> CacheResult<Self> {
        match &options.cache {
            #[cfg(feature = "disk-cache")]
            FrontendCacheConfig::Disk {
                access: DiskCacheAccess::Disabled,
                ..
            } => Ok(Self::Memory(MemoryArtifactStore::with_byte_budget(
                options.memory_cache_byte_budget,
            ))),
            FrontendCacheConfig::MemoryOnly => Ok(Self::Memory(
                MemoryArtifactStore::with_byte_budget(options.memory_cache_byte_budget),
            )),
            #[cfg(feature = "disk-cache")]
            FrontendCacheConfig::Disk {
                root,
                access,
                policy,
            } => FrontendDiskArtifactStore::open_with_policy_namespace_access(
                root,
                policy.clone(),
                options.cache_namespace.clone(),
                *access,
            )
            .and_then(|mut store| {
                store.set_memory_byte_budget(options.memory_cache_byte_budget)?;
                Ok(Box::new(store))
            })
            .map(Self::Disk),
        }
    }
}

pub trait FrontendArtifactStore: TypedArtifactStore {
    /// None means a custom store does not expose RAM accounting, never zero.
    fn memory_usage(&self) -> Option<etas_cache::MemoryCacheUsage> {
        None
    }

    fn meta_with_disk_access(
        &self,
        key: &ArtifactKey,
        _access: DiskCacheAccess,
    ) -> CacheResult<Option<ArtifactMeta>> {
        self.meta(key)
    }

    fn get_with_disk_access<T: Clone + 'static>(
        &self,
        key: &ArtifactKey,
        _access: DiskCacheAccess,
    ) -> CacheResult<Option<CachedArtifact<T>>> {
        self.get(key)
    }

    fn put_with_disk_access<T: Clone + etas_core::memory::RetainedSize + 'static>(
        &mut self,
        artifact: CachedArtifact<T>,
        _access: DiskCacheAccess,
    ) -> CacheResult<etas_cache::ArtifactPutStatus> {
        self.put(artifact)
    }
}

impl FrontendArtifactStore for MemoryArtifactStore {
    fn memory_usage(&self) -> Option<etas_cache::MemoryCacheUsage> {
        Some(MemoryArtifactStore::memory_usage(self))
    }
}

#[cfg(feature = "disk-cache")]
impl FrontendArtifactStore for FrontendDiskArtifactStore {
    fn memory_usage(&self) -> Option<etas_cache::MemoryCacheUsage> {
        Some(FrontendDiskArtifactStore::memory_usage(self))
    }

    fn meta_with_disk_access(
        &self,
        key: &ArtifactKey,
        access: DiskCacheAccess,
    ) -> CacheResult<Option<ArtifactMeta>> {
        FrontendDiskArtifactStore::meta_with_disk_access(self, key, access)
    }

    fn get_with_disk_access<T: Clone + 'static>(
        &self,
        key: &ArtifactKey,
        access: DiskCacheAccess,
    ) -> CacheResult<Option<CachedArtifact<T>>> {
        FrontendDiskArtifactStore::get_with_disk_access(self, key, access)
    }

    fn put_with_disk_access<T: Clone + etas_core::memory::RetainedSize + 'static>(
        &mut self,
        artifact: CachedArtifact<T>,
        access: DiskCacheAccess,
    ) -> CacheResult<etas_cache::ArtifactPutStatus> {
        FrontendDiskArtifactStore::put_with_disk_access(self, artifact, access)
    }
}

impl FrontendArtifactStore for FrontendSessionStore {
    fn memory_usage(&self) -> Option<etas_cache::MemoryCacheUsage> {
        match self {
            Self::Memory(store) => FrontendArtifactStore::memory_usage(store),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => FrontendArtifactStore::memory_usage(&**store),
        }
    }

    fn meta_with_disk_access(
        &self,
        key: &ArtifactKey,
        access: DiskCacheAccess,
    ) -> CacheResult<Option<ArtifactMeta>> {
        match self {
            Self::Memory(store) => store.meta_with_disk_access(key, access),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.meta_with_disk_access(key, access),
        }
    }

    fn get_with_disk_access<T: Clone + 'static>(
        &self,
        key: &ArtifactKey,
        access: DiskCacheAccess,
    ) -> CacheResult<Option<CachedArtifact<T>>> {
        match self {
            Self::Memory(store) => store.get_with_disk_access(key, access),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.get_with_disk_access(key, access),
        }
    }

    fn put_with_disk_access<T: Clone + etas_core::memory::RetainedSize + 'static>(
        &mut self,
        artifact: CachedArtifact<T>,
        access: DiskCacheAccess,
    ) -> CacheResult<etas_cache::ArtifactPutStatus> {
        match self {
            Self::Memory(store) => store.put_with_disk_access(artifact, access),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.put_with_disk_access(artifact, access),
        }
    }
}

impl ArtifactStore for FrontendSessionStore {
    fn contains(&self, key: &ArtifactKey) -> CacheResult<bool> {
        match self {
            Self::Memory(store) => store.contains(key),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.contains(key),
        }
    }

    fn meta(&self, key: &ArtifactKey) -> CacheResult<Option<ArtifactMeta>> {
        match self {
            Self::Memory(store) => store.meta(key),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.meta(key),
        }
    }

    fn remove(&mut self, key: &ArtifactKey) -> CacheResult<()> {
        match self {
            Self::Memory(store) => store.remove(key),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.remove(key),
        }
    }

    fn invalidate(&mut self, selector: InvalidationSelector) -> CacheResult<InvalidationReport> {
        match self {
            Self::Memory(store) => store.invalidate(selector),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.invalidate(selector),
        }
    }
}

impl TypedArtifactStore for FrontendSessionStore {
    fn get<T: Clone + 'static>(&self, key: &ArtifactKey) -> CacheResult<Option<CachedArtifact<T>>> {
        match self {
            Self::Memory(store) => store.get(key),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.get(key),
        }
    }

    fn put<T: Clone + etas_core::memory::RetainedSize + 'static>(
        &mut self,
        artifact: CachedArtifact<T>,
    ) -> CacheResult<etas_cache::ArtifactPutStatus> {
        match self {
            Self::Memory(store) => store.put(artifact),
            #[cfg(feature = "disk-cache")]
            Self::Disk(store) => store.put(artifact),
        }
    }
}
