# Integral determinant algebra (2026-10-13)

The exact original algebra declarations are extracted from the two-term cone
transport facade into IntegralDeterminantAlgebraCore. Their statements and proofs
are unchanged. The core includes determinant-one shears, basis reindexing,
generic-fibre product transport with literal lattice images, scalar lattice
isomorphisms, inverse-ideal evaluation and two-term line coordinates.

The core and its own ordinary audit passed: two source checks and eleven reports,
all using only propext, Classical.choice and Quot.sound. Four source-identical
families were reused from the checked Mumford determinant-map milestone, including
the actual IntegralDeterminantLineMaps; no prerequisite was rebuilt. The shared
180-second and 6500-MiB bounds were unchanged.

IntegralTwoTermDeterminantTransport retains its old imports and every remaining
cone declaration, importing the extracted core atomically. That compatibility
facade, the cone/homotopy consumers and the original geometric determinant
attachments remain uncompiled. Detailed bindings and receipts stay local.
