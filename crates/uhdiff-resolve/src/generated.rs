//! Shapes of generated values ([`uhdiff_hir::hir::GENERATED_SHAPE_GRAMMAR`]): what a member of a
//! generated name (a gRPC stub method, a stub factory) returns, and how a value still wrapped
//! in the generator's runtime types (a stream handle, a future, a `Result`) is named while it
//! flows through the resolver.
//!
//! A wrapped value is a [`crate::types::ResolvedType::Internal`] whose name is
//! [`WRAPPED_PREFIX`] followed by the remaining layers and a target marker, and whose ids are
//! the declarations of the target (the message a stream yields), or of the generated name the
//! value came from when the target is nothing the workspace declares.

/// Prefix of the name of a wrapped generated value.
pub(crate) const WRAPPED_PREFIX: &str = "#gen:";

/// One runtime-library layer of a shape slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Layer<'shape> {
    /// Whether a member the layer does not yield belongs to what it wraps.
    pub transparent: bool,
    /// Whether the layer's type is the language's standard library's.
    pub is_stdlib: bool,
    /// The module declaring the layer's type.
    pub origin: &'shape str,
    /// The layer's type.
    pub type_name: &'shape str,
    /// The comma-separated members that return what the layer wraps.
    pub yields: &'shape str,
}

/// How a layer answers a member call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Yield {
    /// The member is the layer's own and returns nothing the shape describes.
    Opaque,
    /// The member returns what the layer wraps; `extra_slots` says its other return slots
    /// are builtins (Go `Recv() (*Msg, error)`).
    Inner {
        /// Whether return slots past the first are builtins.
        extra_slots: bool,
    },
}

impl Layer<'_> {
    /// What calling `member` on the layer gives.
    pub(crate) fn yield_of(&self, member: &str) -> Yield {
        for entry in self.yields.split(',') {
            let (name, extra_slots) = entry
                .strip_suffix('+')
                .map_or((entry, false), |name| (name, true));
            if !name.is_empty() && name == member {
                return Yield::Inner { extra_slots };
            }
        }
        Yield::Opaque
    }
}

/// The slot `slot` of `shape`; the first slot when the shape has fewer (a language that asks
/// for a second slot to peel a wrapper, not to read a second return value).
pub(crate) fn slot_of(shape: &str, slot: usize) -> &str {
    shape
        .split(';')
        .nth(slot)
        .or_else(|| shape.split(';').next())
        .unwrap_or("")
}

/// Splits a slot into its outermost layer and the rest, or `None` when it has no layer left
/// (the rest is the target).
pub(crate) fn split_layer(slot: &str) -> Option<(Layer<'_>, &str)> {
    let body = slot.strip_prefix('[')?;
    let (written, rest) = body.split_once(']')?;
    let (transparent, flagged) = written
        .strip_prefix('?')
        .map_or((false, written), |tail| (true, tail));
    let (is_stdlib, described) = flagged
        .strip_prefix('!')
        .map_or((false, flagged), |tail| (true, tail));
    let mut parts = described.splitn(3, '|');
    let origin = parts.next()?;
    let type_name = parts.next()?;
    let yields = parts.next().unwrap_or("");
    Some((
        Layer {
            transparent,
            is_stdlib,
            origin,
            type_name,
            yields,
        },
        rest,
    ))
}

/// The target of a slot without layers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Target<'shape> {
    /// Nothing the workspace types.
    Nothing,
    /// A builtin of the language.
    Builtin,
    /// A message or enum: proto type text, or `""` in a wrapped value's name (the value's
    /// ids are the declarations).
    Message(&'shape str),
    /// A value of the generated name with this last segment.
    Name(&'shape str),
}

/// Parses the target that remains of a slot once its layers are peeled.
pub(crate) fn target_of(rest: &str) -> Target<'_> {
    match rest.split_at_checked(1) {
        Some(("=", message)) => Target::Message(message),
        Some(("@", name)) => Target::Name(name),
        Some(("~", "")) => Target::Builtin,
        _ => Target::Nothing,
    }
}

/// The layers of `slot`, without its target.
pub(crate) fn layers_of(slot: &str) -> &str {
    slot.rfind(']')
        .and_then(|end| slot.get(..=end))
        .unwrap_or("")
}

#[cfg(test)]
mod tests {
    use super::{Target, Yield, layers_of, slot_of, split_layer, target_of};

    #[test]
    fn slots_layers_and_targets_parse() {
        let shape = "[google.golang.org/grpc|ServerStreamingClient|Recv+,Peek]=chat.Msg;~";
        assert_eq!(slot_of(shape, 1), "~");
        assert_eq!(slot_of("=Msg", 1), "=Msg");
        let slot = slot_of(shape, 0);
        let (layer, rest) = split_layer(slot).expect("one layer");
        assert_eq!(
            (
                layer.origin,
                layer.type_name,
                layer.transparent,
                layer.is_stdlib
            ),
            (
                "google.golang.org/grpc",
                "ServerStreamingClient",
                false,
                false
            )
        );
        assert_eq!(layer.yield_of("Recv"), Yield::Inner { extra_slots: true });
        assert_eq!(layer.yield_of("Peek"), Yield::Inner { extra_slots: false });
        assert_eq!(layer.yield_of("Send"), Yield::Opaque);
        assert_eq!(target_of(rest), Target::Message("chat.Msg"));
        assert_eq!(split_layer(rest), None);
        assert_eq!(
            layers_of(slot),
            "[google.golang.org/grpc|ServerStreamingClient|Recv+,Peek]"
        );

        let (result, inner) =
            split_layer("[?!core::result|Result|unwrap,expect]@FooClient").expect("result layer");
        assert!(result.transparent && result.is_stdlib);
        assert_eq!(result.yield_of(""), Yield::Opaque);
        assert_eq!(target_of(inner), Target::Name("FooClient"));
        assert_eq!(target_of(""), Target::Nothing);
        assert_eq!(target_of("~"), Target::Builtin);
        assert_eq!(layers_of("=Msg"), "");
    }
}
