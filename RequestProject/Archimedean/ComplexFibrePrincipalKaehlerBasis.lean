import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation
import RequestProject.Reuse.AnthropicKaehlerSmoothBasis

/-! The actual smooth complex curve has a principal restriction of its
retained regular chart on which its section-ring Kähler module has a
one-element basis. The restriction and its genuine point are constructed.
The imported smooth-basis and affine-section results retain their upstream
copyright and attribution in their original source files. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance principalBasisSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The retained chart admits a genuine principal restriction through the
same point, with a proved rank-one algebraic Kähler basis. -/
theorem complexFibreChosenChart_exists_principalKaehlerBasis
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    ∃ (a : ComplexFibreChartSectionRing C σ hSmooth p)
      (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a)),
      mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le a) r =
        (complexFibreChosenChart C σ hSmooth p).center ∧
      Nonempty (Module.Basis (Fin 1)
        (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a))
        (KaehlerDifferential ℂ
          (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)))) := by
  let D := complexFibreChosenChart C σ hSmooth p
  let x : complexFibre C σ := (D.center.1 ≫ D.affineOpen.ι) default
  have hxD : x ∈ D.affineOpen := (D.center.1 default).property
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  obtain ⟨V, hxV, e, hV⟩ :=
    Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension
      (complexFibreMap C σ) 1 x
  obtain ⟨a, haV, hxa⟩ := D.isAffineOpen.exists_basicOpen_le ⟨x, hxV⟩ hxD
  let W : (complexFibre C σ).Opens := (complexFibre C σ).basicOpen a
  have i : W ≤ D.affineOpen := (complexFibre C σ).basicOpen_le a
  have hW : IsAffineOpen W := D.isAffineOpen.basicOpen a
  obtain ⟨r, hr⟩ := exists_affineSchemePoint_of_mem (complexFibreMap C σ) W
    (D.center.1 ≫ D.affineOpen.ι)
    (by simpa only [Category.assoc] using D.center.2) hxa
  have hrD : mapOfLE (complexFibreMap C σ) i r = D.center := by
    apply Subtype.ext
    apply (cancel_mono D.affineOpen.ι).1
    change (mapOfLE (complexFibreMap C σ) i r).1 ≫ D.affineOpen.ι =
      D.center.1 ≫ D.affineOpen.ι
    rw [mapOfLE_comp_ι]
    exact hr
  obtain ⟨b, _⟩ := hV W haV hW
  let τ : (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W)) ≃ₗ[
      ComplexFibreOpenSectionRing C σ W]
      ((Scheme.Modules.presheaf (complexFibreMap C σ).kaehler).obj (Opposite.op W)) :=
    LinearEquiv.ofBijective ((complexFibreMap C σ).kaehlerToSectionsₗ W)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen (complexFibreMap C σ) hW)
  exact ⟨a, r, hrD, ⟨b.map τ.symm⟩⟩

end ArithCoh.Archimedean
