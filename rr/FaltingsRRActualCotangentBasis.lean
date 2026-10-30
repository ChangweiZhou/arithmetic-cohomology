import FaltingsRRActualCotangentFrame

/-! A basis of actual section-ring differentials on every affine subopen of
the smooth coordinate-frame neighborhood, constructed from the genuine
Kähler sheaf frame. No omegaAdj comparison is an input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Xσ" => complexFibre C σ
local instance coordinateBasisAlgebra (Z : (Xσ).Opens) : Algebra ℂ Γ(Xσ, Z) :=
  affineSectionAlgebra (complexFibreMap C σ) Z

def coordinateDifferentialSectionsEquiv (Z : (Xσ).Opens) (hZ : IsAffineOpen Z) :
    KaehlerDifferential ℂ Γ(Xσ, Z) ≃ₗ[Γ(Xσ, Z)] Γ((complexFibreMap C σ).kaehler, Z) :=
  LinearEquiv.ofBijective ((complexFibreMap C σ).kaehlerToSectionsₗ Z)
    (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen (complexFibreMap C σ) hZ)

/-- The actual coordinate differential is a module basis on every affine
subopen of its constructed smooth-frame neighborhood. -/
def coordinateDifferentialBasis (c : ComplexRationalPoint C σ)
    (Z : (Xσ).Opens) (hZ : IsAffineOpen Z) (hZc : Z ≤ cotangentFrameDom C σ hSmooth c) :
    Module.Basis (Fin 1) Γ(Xσ, Z) (KaehlerDifferential ℂ Γ(Xσ, Z)) :=
  (Module.Basis.singleton (Fin 1) Γ(Xσ, Z)).map
    (((cotangentFrame C σ hSmooth c).e Z hZc).symm.trans
      (coordinateDifferentialSectionsEquiv C σ Z hZ).symm)

lemma coordinateDifferentialBasis_apply (c : ComplexRationalPoint C σ)
    (Z : (Xσ).Opens) (hZ : IsAffineOpen Z) (hZc : Z ≤ cotangentFrameDom C σ hSmooth c) :
    coordinateDifferentialBasis C σ hSmooth c Z hZ hZc 0 =
      KaehlerDifferential.D ℂ Γ(Xσ, Z)
        (affineSectionRestriction (hZc.trans (cotangentFrameDom_le C σ hSmooth c))
          (complexFibreChosenChart C σ hSmooth c).coordinate) := by
  apply (coordinateDifferentialSectionsEquiv C σ Z hZ).injective
  rw [coordinateDifferentialBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change sectionFrameEquiv
    (complexFibreCotangentCoordinateSection C σ hSmooth c (cotangentFrameDom C σ hSmooth c)
      (cotangentFrameDom_le C σ hSmooth c))
    (cotangentFrameDom_isFrameOn C σ hSmooth c) Z hZc 1 = _
  rw [sectionFrameEquiv_apply, one_smul, complexFibreCotangentCoordinateSection_restrict]
  rfl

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


end ArithCoh.Jorgenson.OmegaAdjKaehler
