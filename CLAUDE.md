# Design intent for contributors

Read the opening of [README.ja.md](README.ja.md) or [README.md](README.md) before proposing changes.

永続性を集合から集合への写像として捉え、集合の性質に応じて操作を拡張する。
`A → A` は基本形だが、自己写像を作ること自体には意味を置かない。
性質が許す `A → B` が何を可能にするかを重視し、可逆性を一律に要求しない。
現在は、こうした写像が具体的に役立つ DB に注力している。

For a proposed change, explain the following in terms of a concrete use case.

1. Identify the input set, its properties and the useful result. What does the caller gain?
2. State the output set and the properties preserved, introduced or lost. If an operation stays within one set, explain what changes for the caller. An endomorphism need not be the identity.
3. Explain which properties permit the next operation. Use an existing trait or contract where it fits. Do not assume every mapping is a mutation, a reversible encoding or a database command.
4. Keep logical results separate from representation choices. Compare equivalent strategies on the same input, including order and multiplicity when promised. For a durable write, state the recovery guarantee and the fault assumptions separately.
5. Distinguish a design goal from an implemented API, a measured result and a proved theorem. State what a Lean model covers and which Rust paths are linked to it.

The current database work is one application of the design. Use generic examples in public changes and keep application data private.
