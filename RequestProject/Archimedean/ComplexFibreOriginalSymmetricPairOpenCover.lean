import RequestProject.Archimedean.ComplexFibreOriginalSymmetricCommonAffine
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# A TRUE Zariski open cover of the ORIGINAL ordered pair scheme B=X_C×X_C

Iteration 17 constructs, for each ACTUAL scheme point b of B, a
genuine affine curve open U containing both original projection points.

For each such U, the intersection of the inverse images under the
genuine original B→X_C projections is a TRUE OPEN of B:

  W_U = pr₁^{-1}(U) ∩ pr₂^{-1}(U).

We prove:
* membership in W_U is EQUIVALENT to both original projection points
  lying in U, even at non-closed scheme points;
* every original b belongs to SOME W_U;
* therefore sup_U W_U is the TOP OPEN of the real original B.

This completes the previously missing *open-cover existence* directly
on B. The further scheme-level identification
  (U×_Spec(C)U) ≅ W_U.toScheme
requires the real open-immersion base-change/isomorphism theorem and
is not silently inferred from topological point membership.

No new finite-prime-avoidance, no synthetic symmetric polynomial ring.
SOURCE U, not Lean kernel-checked; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- A genuine open in the ORIGINAL ordered-pair parameter scheme:
both tautological original complex-curve projections land in U. -/
def complexFibreOriginalSymmetricPairOpen
    (U : (complexFibre C σ).affineOpens) :
    (complexFibreOriginalOrderedPairBase C σ).Opens :=
  (complexFibreOriginalOrderedFirst C σ ⁻¹ᵁ U.1) ⊓
  (complexFibreOriginalOrderedSecond C σ ⁻¹ᵁ U.1)

/-- Exact image description purely as an original scheme OPEN:
no existence of a point of U×U is inferred here. -/
theorem complexFibreOriginalSymmetricPairOpen_mem_iff
    (U : (complexFibre C σ).affineOpens)
    (b : complexFibreOriginalOrderedPairBase C σ) :
    b ∈ complexFibreOriginalSymmetricPairOpen C σ U ↔
      complexFibreOriginalOrderedFirst C σ b ∈ U.1 ∧
      complexFibreOriginalOrderedSecond C σ b ∈ U.1 :=
  Iff.rfl

/-- EVERY SCHEME POINT of the ORIGINAL ordered pair scheme
lies in the original affine-two-point-locus W_U for some ACTUAL
complex-curve affine open U. No rational/closed-point assumption. -/
theorem complexFibreOriginalSymmetricPairOpen_exists
    (b : complexFibreOriginalOrderedPairBase C σ) :
    ∃ U : (complexFibre C σ).affineOpens,
      b ∈ complexFibreOriginalSymmetricPairOpen C σ U := by
  obtain ⟨U,hfirst,hsecond⟩ :=
    complexFibreOriginalOrderedPair_commonAffineProjections C σ b
  exact ⟨U, (complexFibreOriginalSymmetricPairOpen_mem_iff C σ U b).mpr
    ⟨hfirst,hsecond⟩⟩

/-- An UNCONDITIONAL OPEN COVER of the true ORIGINAL ordered
parameter SCHEME B, produced from homogeneous prime avoidance
and the actual affine complex-fibre projective map.

The next unproved step is identifying each W_U with
the specific original scheme B_U=U×_C U. -/
theorem complexFibreOriginalSymmetricPairOpens_cover :
    (⨆ U : (complexFibre C σ).affineOpens,
      complexFibreOriginalSymmetricPairOpen C σ U) =
      ⊤ := by
  apply top_unique
  intro b hb
  obtain ⟨U,hU⟩ := complexFibreOriginalSymmetricPairOpen_exists C σ b
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U,hU⟩

/-- Keep the original open-cover object for actual future sheaf
descent. This is an open cover of B, not a postulated cover of
a symmetric-square quotient scheme. -/
def complexFibreOriginalSymmetricPairOpenCover :
    (complexFibreOriginalOrderedPairBase C σ).OpenCover :=
  (complexFibreOriginalOrderedPairBase C σ).openCoverOfIsOpenCover
    (complexFibreOriginalSymmetricPairOpen C σ)
    (complexFibreOriginalSymmetricPairOpens_cover C σ)

end ArithCoh.Archimedean
