//! Map sorted checked IDs to offsets in an immutable array. Choose the index
//! representation from its actual byte cost, including gaps in linked arenas.
#[derive(Debug, Clone, etas_core::RetainedSize)]
pub(crate) struct IdDirectory {
    len: usize,
    keys: Keys,
}

#[derive(Debug, Clone, etas_core::RetainedSize)]
enum Keys {
    Dense(u32),
    Runs(Box<[Run]>),
    Sparse(Box<[u32]>),
    Masks(Box<[Block]>),
}

#[derive(Debug, Clone, etas_core::RetainedSize)]
struct Run {
    first: u32,
    last: u32,
    offset: u32,
}

#[derive(Debug, Clone, etas_core::RetainedSize)]
struct Block {
    number: u32,
    first: u32,
    mask: u64,
}

impl IdDirectory {
    pub(crate) fn from_sorted(ids: impl ExactSizeIterator<Item = u32> + Clone) -> Self {
        let len = ids.len();
        let mut scan = ids.clone();
        let Some(first) = scan.next() else {
            return Self {
                len: 0,
                keys: Keys::Dense(0),
            };
        };
        let mut prev = first;
        let (mut runs, mut blocks) = (1, 1);
        for id in scan {
            runs += usize::from(prev.checked_add(1) != Some(id));
            blocks += usize::from(prev / 64 != id / 64);
            prev = id;
        }
        let keys = if runs == 1 {
            Keys::Dense(first)
        } else if runs * size_of::<Run>() <= len * size_of::<u32>()
            && runs * size_of::<Run>() <= blocks * size_of::<Block>()
        {
            let mut out: Vec<Run> = Vec::with_capacity(runs);
            for (i, id) in ids.enumerate() {
                match out.last_mut() {
                    Some(run) if run.last.checked_add(1) == Some(id) => run.last = id,
                    _ => out.push(Run {
                        first: id,
                        last: id,
                        offset: i as u32,
                    }),
                }
            }
            Keys::Runs(out.into_boxed_slice())
        } else if blocks * size_of::<Block>() < len * size_of::<u32>() {
            let mut out: Vec<Block> = Vec::with_capacity(blocks);
            for (i, id) in ids.enumerate() {
                let number = id / 64;
                if out.last().is_none_or(|b| b.number != number) {
                    out.push(Block {
                        number,
                        first: i as u32,
                        mask: 0,
                    });
                }
                out.last_mut().unwrap().mask |= 1u64 << (id % 64);
            }
            Keys::Masks(out.into_boxed_slice())
        } else {
            Keys::Sparse(ids.collect())
        };
        Self { len, keys }
    }
    pub(crate) fn position(&self, id: u32) -> Option<usize> {
        match &self.keys {
            Keys::Dense(first) => id
                .checked_sub(*first)
                .map(|n| n as usize)
                .filter(|n| *n < self.len),
            Keys::Runs(runs) => {
                let run = runs.get(runs.partition_point(|r| r.last < id))?;
                (run.first <= id).then(|| run.offset as usize + (id - run.first) as usize)
            }
            Keys::Sparse(ids) => ids.binary_search(&id).ok(),
            Keys::Masks(blocks) => {
                let number = id / 64;
                let b = blocks
                    .get(number as usize)
                    .filter(|b| b.number == number)
                    .or_else(|| {
                        blocks
                            .binary_search_by_key(&number, |b| b.number)
                            .ok()
                            .map(|i| &blocks[i])
                    })?;
                let bit = 1u64 << (id % 64);
                (b.mask & bit != 0).then(|| (b.first + (b.mask & (bit - 1)).count_ones()) as usize)
            }
        }
    }
    pub(crate) fn iter(&self) -> Box<dyn Iterator<Item = u32> + '_> {
        match &self.keys {
            Keys::Dense(first) => Box::new((0..self.len).map(move |i| first + i as u32)),
            Keys::Runs(runs) => Box::new(runs.iter().flat_map(|r| r.first..=r.last)),
            Keys::Sparse(ids) => Box::new(ids.iter().copied()),
            Keys::Masks(blocks) => Box::new(blocks.iter().flat_map(|b| {
                let mut bits = b.mask;
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let bit = bits.trailing_zeros();
                    bits &= bits - 1;
                    Some(b.number * 64 + bit)
                })
            })),
        }
    }
    pub(crate) fn len(&self) -> usize {
        self.len
    }
    pub(crate) fn bytes(&self) -> usize {
        match &self.keys {
            Keys::Dense(_) => 0,
            Keys::Runs(r) => size_of_val(&**r),
            Keys::Sparse(r) => size_of_val(&**r),
            Keys::Masks(r) => size_of_val(&**r),
        }
    }
}
