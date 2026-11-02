# Actual ordered-family quotient rank

The checked theorem `ArithCoh.Archimedean.OrderedFamily.orderedQuotient_locallyRank`
constructs local rank-r frames for the actual quotient on the entire ordered
parameter scheme X_C^r. Its source is the original pullback line E, and its
quotient is the pushforward of the categorical cokernel of the literal composite
of the original adjunction-kernel inclusions. Repeated and coincident points are
included.

The final endpoint assumes the original smooth relative curve and that E is
locally rank one. It does not assume the desired rank, cohomology vanishing,
distinctness, a Cartier comparison, or a determinant compatibility map.
The affine obstruction vanishing, actual pushed-cokernel exact sequence, and
compatible local frame extension are proved before the arbitrary-length induction.

All eight new source/audit owners passed bounded Lean kernel checks. Three audits
contain 19 reports using only propext, Classical.choice, and Quot.sound, six
complete theorem types, and two definitions displaying the original maps. The
67-source closure and its artifact/receipt hashes passed independent review.
Exact pinned donor sources and existing branch dependencies are unchanged.

The adjacent JSON records the complete source/import/artifact inventory and
successful receipt hashes. The full local manifest hash is
`3ca41d17836f7a8ab3193729811b17c47f107ed9d9f6c90192734209ee6e785f`.

## Remaining direct consumers

The original global evaluation morphism and its exterior determinant section
must next be connected to this quotient. The theta/Abel identification, global
norm presentation independence, Hodge normalization, and arithmetic
Riemann–Roch are not established by this rank theorem.
