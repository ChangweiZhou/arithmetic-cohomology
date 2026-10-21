module

/- Private source-only exact degree-application cut. Not compiled. -/
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.RingTheory.OrderOfVanishing


/-! Existing dimension and finite-length theorems applied to actual affine
coordinate rings. The zero/unit quotient is included. No global finite scheme
or degree comparison is asserted by this local algebra cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}}

/-- The actual affine coordinate ring inherits the dimension bound of X. -/
theorem affine_section_ringKrullDim_le_one
    (hX : topologicalKrullDim X ≤ 1) (U : X.affineOpens) :
    ringKrullDim Γ(X, U) ≤ 1 := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
  change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
  exact (topologicalKrullDim_subspace_le X U).trans hX

/-- Reuse Mathlib's finite-length theorem for the literal coordinate quotient. -/
theorem affine_regular_quotient_isFiniteLength [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) (U : X.affineOpens)
    (r : Γ(X, U)) (hr : r ∈ nonZeroDivisors Γ(X, U)) :
    IsFiniteLength Γ(X, U) (Γ(X, U) ⧸ Ideal.span {r}) := by
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  letI : Ring.KrullDimLE 1 Γ(X, U) :=
    Ring.krullDimLE_iff.mpr (affine_section_ringKrullDim_le_one hX U)
  exact isFiniteLength_quotient_span_singleton Γ(X, U) hr

/-- The same quotient is Artinian as a ring, by restriction of scalar towers. -/
theorem affine_regular_quotient_isArtinianRing [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) (U : X.affineOpens)
    (r : Γ(X, U)) (hr : r ∈ nonZeroDivisors Γ(X, U)) :
    IsArtinianRing (Γ(X, U) ⧸ Ideal.span {r}) :=
  isArtinian_of_tower Γ(X, U)
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (affine_regular_quotient_isFiniteLength hX U r hr)).2

end ArithCoh.TwistGeneration
