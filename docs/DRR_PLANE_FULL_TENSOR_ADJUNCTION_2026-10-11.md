# DRR CP2 — full intrinsic plane adjunction tensor under equation-unit changes

**Date:** October 11, 2026. **Branch:** codex/drr-branch.
**Verification status:** Lean source candidate UNCOMPILED. No Actions minutes used.

## This closes a genuine local source-level gap, not global Mumford

The existing PlaneResidueNaturality constructs the actual quotient
identification q:R[X,Y]/(wF) ≃ R[X,Y]/(F) and proves equality of two
adjunction maps in the IDENTIFIED presentation.

PlanePresentationUnitComparison constructs the genuine universal Kähler
map between the TWO distinct quotient presentations and proves the
independently constructed residue maps agree. The latest
PlaneSeparateAdjunctionTransport builds actual determinant/conormal/normal
factor maps across the distinct presentations and proves the existing
PlaneAdjunctionIsomorphism's two maps agree on PURE TENSORS.

The present PlaneSeparateAdjunctionTensor.lean constructs the ACTUAL
entire tensor module

  Input(H) = det(E_H) ⊗_(A_H) Hom_(A_H)(I_H/I_H²,A_H)

and its inputFrame from the existing determinantFrame, normalFrame,
TensorProduct.congr and TensorProduct.lid. It then defines tensorTransport
on ALL original tensor elements using the actual factor weights:
the ambient identity change has determinant character 1, and the
conormal-normal dual factor contributes (q(w))^-1.

The new endpoints are:

* inputFrame_adjunction: evaluation by the already existing intrinsic
  residue equivalence of the existing plane adjunction IS its actual
  tensor input frame, for arbitrary tensor elements.
* tensorTransport_add and tensorTransport_smul: the map on the WHOLE
  original tensor is additive and semilinear over the actual quotient
  algebra isomorphism q, not only a pointwise scalar expression.
* tensorTransport_tmul: for EVERY t in the ORIGINAL determinant
  and phi in the ORIGINAL normal dual,

    tensorTransport(t⊗phi)
       = determinantTransport(t) ⊗ normalTransport(phi).

  These factor transports are the independently constructed maps from
  PlaneSeparateAdjunctionTransport, not independent target data.
* adjunctionTransport_all: for EVERY original tensor z, not just pure
  tensors, the COMPLETE square with the ORIGINAL adjunction maps
  commutes:

    kaehlerIdentification(Adj_(wF)(z))
      = Adj_F(tensorTransport(z)).

  The proof uses the separately constructed original Kaehler-residue
  comparison, the intrinsic input frame, and the product of the genuine
  unit and its inverse.

No abstract MumfordIso, chosen metric, theorem-shaped geometric premise,
axiom, sorry or admit is added.

## Open obligations

1. LEAN COMPILATION: no lean/lake executables or pinned Mathlib cache
   are available in the session. The source and upstream recent CP2
   modules have not been kernel checked. The audit commands supplied
   here have NOT run. A compiler failure must be repaired before
   claiming completed formalization.
2. The current transport covers the smooth derivative charts of the
   same plane hypersurface under ambient equation multiplication by a
   globally invertible ambient polynomial w. Actual geometric overlaps
   also have local and étale units in rings of sections, different
   coordinates, general lci embedding changes, and singular nodes.
   Descent and full global conormal-complex gluing remain open.
3. The actual canonical global Mumford section, the exact nodal
   discriminant orders, Quillen/Deligne/Faltings analytic isometries
   and metric normalization, and the final arithmetic-degree
   identity are still open.

## Independent checks and commands

The companion exact regression ran 20,000 rational dual-number cases,
including nonconstant polynomial units and arbitrary finite sums of
pure tensors. It checked additive/semilinear transport, independent
determinant/normal factorization, the original new-gradient residue
scaling, and mixed two-unit cocycle. NOT Lean verification.

  lake build RequestProject.Mumford.PlaneSeparateAdjunctionTensor
  lake env lean RequestProject/Mumford/PlaneSeparateAdjunctionTensorAudit.lean
  python3 tests/drr_plane_full_tensor_adjunction_regression.py

Or use the existing bounded gate:

  python3 scripts/verify_drr_cp2.py --stage RequestProject.Mumford.PlaneSeparateAdjunctionTensor --timeout 300
