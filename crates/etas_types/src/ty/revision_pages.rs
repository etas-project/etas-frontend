//! Local slots of a checked type revision. The directory has one entry per
//! page. Revisions never refer to an older store or keep its caches alive.
use super::{Arc, Type};
use etas_core::memory::{MemoryVisitor, RetainedSize};

const PAGE: usize = 128;

#[derive(Debug, Default)]
pub(super) struct LocalTypes {
    pages: Vec<Arc<Vec<Type>>>,
    len: usize,
    // Only the compatibility API needs a contiguous slice.
    pub(super) contiguous: std::sync::OnceLock<Vec<Type>>,
}

impl Clone for LocalTypes {
    fn clone(&self) -> Self {
        self.prefix(self.len)
    }
}

impl RetainedSize for LocalTypes {
    fn visit_retained<'a>(&'a self, visitor: &mut MemoryVisitor<'a>) {
        visitor.enqueue(&self.pages);
        if let Some(flat) = self.contiguous.get() {
            visitor.enqueue(flat);
        }
    }
}

impl LocalTypes {
    pub(super) fn prefix(&self, len: usize) -> Self {
        debug_assert!(len <= self.len);
        Self {
            pages: self.pages[..len.div_ceil(PAGE)].to_vec(),
            len,
            contiguous: Default::default(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub(super) fn get(&self, index: usize) -> Option<&Type> {
        if index >= self.len {
            return None;
        }
        self.pages[index / PAGE].get(index % PAGE)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Type> {
        self.pages
            .iter()
            .flat_map(|page| page.iter())
            .take(self.len)
    }

    pub(super) fn single(&self) -> Option<&[Type]> {
        match &self.pages[..] {
            [] => Some(&[]),
            [page] => Some(&page[..self.len]),
            _ => None,
        }
    }

    pub(super) fn replace(&mut self, index: usize, ty: Type) {
        assert!(index < self.len);
        self.contiguous.take();
        Arc::make_mut(&mut self.pages[index / PAGE])[index % PAGE] = ty;
    }

    pub(super) fn push(&mut self, ty: Type) {
        self.contiguous.take();
        let slot = self.len % PAGE;
        if slot == 0 {
            self.pages.push(Arc::new(Vec::new()));
        }
        let page = Arc::make_mut(self.pages.last_mut().unwrap());
        // A checked prefix may end within the owner's last shared page.
        page.truncate(slot);
        page.push(ty);
        self.len += 1;
    }

    pub(super) fn into_vec(self) -> Vec<Type> {
        if let Some(types) = self.contiguous.into_inner() {
            return types;
        }
        let mut pages = self.pages.into_iter().map(Arc::unwrap_or_clone);
        let Some(mut result) = pages.next() else {
            return Vec::new();
        };
        result.reserve(self.len.saturating_sub(result.len()));
        for page in pages {
            result.extend(page);
        }
        result.truncate(self.len);
        result
    }
}

impl Extend<Type> for LocalTypes {
    fn extend<I: IntoIterator<Item = Type>>(&mut self, types: I) {
        for ty in types {
            self.push(ty);
        }
    }
}

impl FromIterator<Type> for LocalTypes {
    fn from_iter<I: IntoIterator<Item = Type>>(types: I) -> Self {
        let mut result = Self::default();
        result.extend(types);
        result
    }
}
