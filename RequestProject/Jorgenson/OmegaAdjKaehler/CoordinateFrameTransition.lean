import RequestProject.Jorgenson.OmegaAdjKaehler.CoordinateDifferentialBasis

/-! Exact algebraic coordinate-basis and cotangent-sheaf transitions, before
point evaluation. This is the target side of the global adjunction gluing. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance coordinateTransitionAlgebra (Z : (complexFibre C σ).Opens) : Algebra ℂ Γ(complexFibre C σ, Z) :=
  affineSectionAlgebra (complexFibreMap C σ) Z

/-- Actual section-ring differential coordinates agree with actual Kähler
sheaf frame coordinates, without evaluation or an unknown unit. -/
theorem coordinateDifferentialBasis_repr (c : ComplexRationalPoint C σ)
    (Z : (complexFibre C σ).Opens) (hZ : IsAffineOpen Z)
    (hc : Z ≤ cotangentFrameDom C σ hSmooth c)
    (w : KaehlerDifferential ℂ Γ(complexFibre C σ, Z)) :
    (coordinateDifferentialBasis C σ hSmooth c Z hZ hc).repr w 0 =
      (cotangentFrame C σ hSmooth c).e Z hc
        (coordinateDifferentialSectionsEquiv C σ Z hZ w) := by
  simp only [coordinateDifferentialBasis, Module.Basis.map_repr,
    LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Module.Basis.singleton_repr]

/-- Basis-change scalar equals the literal cotangent-sheaf line transition
on every affine common subopen of the coordinate frame domains. -/
theorem coordinateDifferentialBasis_transition (c c' : ComplexRationalPoint C σ)
    (Z : (complexFibre C σ).Opens) (hZ : IsAffineOpen Z)
    (hc : Z ≤ cotangentFrameDom C σ hSmooth c)
    (hc' : Z ≤ cotangentFrameDom C σ hSmooth c') :
    (coordinateDifferentialBasis C σ hSmooth c Z hZ hc).repr
      (coordinateDifferentialBasis C σ hSmooth c' Z hZ hc' 0) 0 =
    lineTransition (cotangentFrame C σ hSmooth c)
      (cotangentFrame C σ hSmooth c') Z hc hc' := by
  rw [coordinateDifferentialBasis_repr]
  unfold lineTransition
  congr 1
  rw [coordinateDifferentialBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end ArithCoh.Jorgenson.OmegaAdjKaehler
