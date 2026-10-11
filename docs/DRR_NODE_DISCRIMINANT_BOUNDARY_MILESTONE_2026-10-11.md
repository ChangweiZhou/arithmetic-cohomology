# CP2 milestone: finite nodal cotangent correction = discriminant lattice (2026-10-11)

Branch: codex/drr-branch. Scope: finite local nodal models only.

## Original geometric objects, not new formal assumptions

This iteration uses the ACTUAL \`DRR.Noether.primeCorrection\` and
\`DRR.Noether.boundaryCorrection\` objects, not newly assigned arithmetic
degrees. It reuses \`Mumford.nodeDefect_length_thickness\` and the
existing \`Mumford.divisorIdeal\` / \`sectionOrd\` definitions.
A finite family z has an actual height-one prime v_z of O_K and
local node ring S_z with equation x y = t_z ^ e_z.
The proved cotangent defect length is

    n_z = e_z * [S_z/(t_z) : O_K/v_z].

The associated actual boundary factor is v_z^(-n_z).
For repeated nodes over one prime v, the contributions add:

    delta_v = sum_{z : v_z=v} n_z,
    Delta = sum_z n_z [v_z].

\`NodeDiscriminantLine.lean\` establishes the integral fractional-ideal
identity

    lattice (finiteTensor_z primeCorrection(v_z,n_z))
      = divisorIdeal_K(-Delta)
      = product_z v_z^(-n_z),

using Finsupp divisor products and the nonzero Dedekind prime ideals.
Its arithmetic degree is *derived* from ideal norms, not assumed:

    deg(boundary) = sum_z n_z log # (O_K/v_z).

\`CotangentBoundaryDiscriminant.lean\` then identifies this same
boundary with the EXISTING \`Noether.boundaryCorrection\` built from
the actual node cotangent-cokernel lengths. This discharges the
separate \`hBoundary\` parameter of the earlier
\`Noether.MumfordSectionBridge\` **for the specified finite local
node models**. It does not assert that these exhaust or glue to the
singularities of an arbitrary arithmetic surface.

## Consequence for the existing Mumford–Noether bridge

Given the SAME genuine generic Mumford section c and the CP2
geometric local-order proof ord_v(c) = delta_v, the new consumer
\`noether_degree_of_node_section_orders\` produces

    12 deg(lambda) = deg(kappa)
      + sum_z e_z f_z log # (O_K / v_z)
      + sum_{w infinite} m_w * infiniteDefect(lambda^12, kappa*boundary,
                                                c^(-1), w).

This uses the number-field product formula and preserves the
INVERSE scalar orientation of the Mumford map. Its isometry
specialization requires the actual metric equation on that same
canonical comparison, not a freely adjusted generator norm.
The boundary line's metric is zero-log at infinity BY ITS EXISTING
definition; this is not a proof of Deligne/Quillen normalization.

## What is *not* discharged

* Construction of the canonical geometric generic Mumford section c
  (CP1); an arbitrary choice of K-line equivalence is not canonical.
* The proof ord_v(c)=delta_v for the original curve, and the
  global identification of its cotangent discriminant with these
  local charts (remaining part of CP2).
* Its canonical integral Mumford isomorphism and arbitrary-L
  extension with all signs and base-change constraints (CP3–5).
* Actual Hodge/Quillen determinant metrics, analytic GAGA,
  Bott–Chern anomaly, Faltings/Wentworth/Deligne constants,
  and the 4 log(2 pi) normalization (CP6).

## Verification limits

No Lean or Lake executable and no mathlib cache are available in
the local container; external git clone is not possible from this
container. Source and #print axioms are supplied but are UNCOMPILED.
The previous Noether.MumfordSectionBridge is also uncompiled; therefore
its use is NOT a verified dependency. No \`sorry\`, \`admit\`,
\`axiom\`, or circular target-data record has been introduced.

As a sanity check, 10,000 locally executed finite-node multisets
(including repeated primes) and inverse-scalar valuation tests passed
the algebraic identities. This is not a Lean kernel receipt.

Focused verification commands once a Lean workspace is available:

    lake build RequestProject.DRR.Noether.NodeDiscriminantLine
    lake build RequestProject.DRR.Noether.CotangentBoundaryDiscriminant
    lake env lean RequestProject/DRR/Noether/NodeDiscriminantAudit.lean
