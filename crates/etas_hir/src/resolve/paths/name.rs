//! Short HIR names and literal spellings fit inside the value itself.
use etas_core::memory::{MemoryVisitor, RetainedSize};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::{fmt, ops::Deref};

#[derive(Clone, PartialEq, Eq)]
pub struct HirText(Spelling);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Spelling {
    Inline(tinystr::TinyAsciiStr<14>),
    Medium { bytes: Box<[u8; 32]>, len: u8 },
    Long(Box<Box<str>>),
}

impl HirText {
    pub fn as_str(&self) -> &str {
        match &self.0 {
            Spelling::Inline(name) => name.as_str(),
            Spelling::Medium { bytes, len } => {
                std::str::from_utf8(&bytes[..*len as usize]).expect("stored UTF-8 name")
            }
            Spelling::Long(name) => name,
        }
    }
}

impl From<&str> for HirText {
    fn from(name: &str) -> Self {
        if let Ok(short) = tinystr::TinyAsciiStr::try_from_str(name) {
            Self(Spelling::Inline(short))
        } else if name.len() <= 32 {
            let mut bytes = Box::new([0; 32]);
            bytes[..name.len()].copy_from_slice(name.as_bytes());
            Self(Spelling::Medium {
                bytes,
                len: name.len() as u8,
            })
        } else {
            Self(Spelling::Long(Box::new(name.into())))
        }
    }
}

impl From<String> for HirText {
    fn from(name: String) -> Self {
        if name.len() > 32 {
            Self(Spelling::Long(Box::new(name.into_boxed_str())))
        } else {
            Self::from(name.as_str())
        }
    }
}

impl Deref for HirText {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl fmt::Debug for HirText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}
impl fmt::Display for HirText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}
impl AsRef<str> for HirText {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}
impl PartialEq<String> for HirText {
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other
    }
}
impl PartialEq<str> for HirText {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}
impl PartialEq<&str> for HirText {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}
impl Serialize for HirText {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self)
    }
}
impl<'de> Deserialize<'de> for HirText {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct NameVisitor;
        impl<'de> serde::de::Visitor<'de> for NameVisitor {
            type Value = HirText;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a UTF-8 string")
            }
            fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<HirText, E> {
                Ok(value.into())
            }
            fn visit_string<E: serde::de::Error>(self, value: String) -> Result<HirText, E> {
                Ok(value.into())
            }
        }
        // Portable CBOR can split text across chunks larger than its scratch buffer.
        d.deserialize_string(NameVisitor)
    }
}
impl RetainedSize for HirText {
    fn visit_retained<'a>(&'a self, visitor: &mut MemoryVisitor<'a>) {
        match &self.0 {
            Spelling::Inline(_) => {}
            Spelling::Medium { bytes, .. } => bytes.visit_retained(visitor),
            Spelling::Long(name) => name.visit_retained(visitor),
        }
    }
}

impl From<HirText> for String {
    fn from(value: HirText) -> Self {
        match value.0 {
            Spelling::Long(text) => String::from(*text),
            _ => value.as_str().to_owned(),
        }
    }
}
impl std::borrow::Borrow<str> for HirText {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}
impl Ord for HirText {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}
impl PartialOrd for HirText {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl std::hash::Hash for HirText {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_str().hash(state)
    }
}
impl PartialEq<HirText> for String {
    fn eq(&self, other: &HirText) -> bool {
        self.as_str() == other.as_str()
    }
}
impl PartialEq<HirText> for str {
    fn eq(&self, other: &HirText) -> bool {
        self == other.as_str()
    }
}
impl PartialEq<HirText> for &str {
    fn eq(&self, other: &HirText) -> bool {
        *self == other.as_str()
    }
}
