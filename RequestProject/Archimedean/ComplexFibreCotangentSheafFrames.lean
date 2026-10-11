import RequestProject.Archimedean.AffineKaehlerSheafFrame

/-! Actual sheaf frames for the coordinate differentials of the smooth
complex curve, on the same constructed original principal overlaps.
Restriction compatibility is literal sheaf naturality, and the evaluated
sheaf-frame transition retains the proved full analytic Jacobian identity.
The conormal determinant and omegaAdj comparison are separate obligations. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance cotangentSheafPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance cotangentSheafSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The actual retained-coordinate differential as a section of the actual
Kähler module sheaf, through its canonical affine comparison. -/
def complexFibreCotangentCoordinateSection
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen) :
    (Scheme.Modules.presheaf (complexFibreMap C σ).kaehler).obj (Opposite.op W) :=
  (complexFibreMap C σ).kaehlerToSections W
    (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
      (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate))

/-- The original coordinate sheaf sections commute with actual restriction. -/
theorem complexFibreCotangentCoordinateSection_restrict
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) (W V : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen) (j : V ≤ W) :
    (complexFibreMap C σ).kaehler.presheaf.map (homOfLE j).op
      (complexFibreCotangentCoordinateSection C σ hSmooth p W i) =
      complexFibreCotangentCoordinateSection C σ hSmooth p V (j.trans i) := by
  letI : Algebra (ComplexFibreOpenSectionRing C σ W) (ComplexFibreOpenSectionRing C σ V) :=
    (affineSectionRestriction j).hom.toAlgebra
  letI : IsScalarTower ℂ (ComplexFibreOpenSectionRing C σ W)
      (ComplexFibreOpenSectionRing C σ V) :=
    IsScalarTower.of_algebraMap_eq fun t =>
      (congrArg (fun g => g.hom t) (affineSectionScalarMap_restrict (complexFibreMap C σ) j)).symm
  refine (AnthropicKaehlerSmoothBasis.res_toSh (complexFibreMap C σ) j
    (show (complexFibreMap C σ).kaehlerPresheaf.obj (Opposite.op W) from
      KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
        (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate))).trans ?_
  change (complexFibreMap C σ).kaehlerToSections V
    (KaehlerDifferential.map ℂ ℂ (ComplexFibreOpenSectionRing C σ W)
      (ComplexFibreOpenSectionRing C σ V)
      (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
        (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate))) = _
  rw [KaehlerDifferential.map_D]
  exact congrArg
    (fun s => (complexFibreMap C σ).kaehlerToSections V
      (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ V) s))
    (Scheme.Modules.RGlue.res_res' i j (complexFibreChosenChart C σ hSmooth p).coordinate)

/-- Both literal coordinate sections are genuine sheaf frames on the same
constructed principal overlap, and their evaluated frame coefficient is
the full analytic transition derivative. No frame is an input. -/
theorem complexFibreGlobalTransition_exists_cotangentSheafFrames
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)).source) :
    ∃ (Z : (complexFibre C σ).Opens) (hZ : IsAffineOpen Z)
      (i₀ : Z ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
      (i₁ : Z ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
      (a₀ : ComplexFibreChartSectionRing C σ hSmooth p)
      (a₁ : ComplexFibreChartSectionRing C σ hSmooth q)
      (hZ₀ : Z = (complexFibre C σ).basicOpen a₀)
      (hZ₁ : Z = (complexFibre C σ).basicOpen a₁)
      (r : ComplexFibreAffinePoint C σ Z)
      (b₀ b₁ : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ Z)
        (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ Z))),
      b₀ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₀ (complexFibreChosenChart C σ hSmooth p).coordinate) ∧
      b₁ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₁ (complexFibreChosenChart C σ hSmooth q).coordinate) ∧
      Scheme.Modules.IsFrameOn (complexFibreCotangentCoordinateSection C σ hSmooth p Z i₀) Z ∧
      Scheme.Modules.IsFrameOn (complexFibreCotangentCoordinateSection C σ hSmooth q Z i₁) Z ∧
      (complexFibrePrincipalChart C σ hSmooth p Z i₀ a₀ hZ₀ r) r = z ∧
      r ∈ (complexFibrePrincipalChart C σ hSmooth p Z i₀ a₀ hZ₀ r).source ∧
      r ∈ (complexFibrePrincipalChart C σ hSmooth q Z i₁ a₁ hZ₁ r).source ∧
      sectionEvaluation (complexFibreMap C σ) r
        (affineKaehlerFrameCoordinate (complexFibreMap C σ) Z hZ b₀ Z le_rfl
          (complexFibreCotangentCoordinateSection C σ hSmooth q Z i₁)) =
        deriv ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
          (complexFibreGlobalChartAt C σ hSmooth q)) z := by
  obtain ⟨Z, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁, hb₀, hb₁, hanchor, hs₀, hs₁, ht⟩ :=
    complexFibreGlobalTransition_exists_coordinateCotangentFrames C σ hSmooth p q z hz
  have hZ : IsAffineOpen Z := by
    rw [hZ₀]
    exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen a₀
  have hf₀ : Scheme.Modules.IsFrameOn
      (complexFibreCotangentCoordinateSection C σ hSmooth p Z i₀) Z := by
    rw [complexFibreCotangentCoordinateSection, ← hb₀]
    exact affineKaehlerBasis_isFrameOn (complexFibreMap C σ) Z hZ b₀
  have hf₁ : Scheme.Modules.IsFrameOn
      (complexFibreCotangentCoordinateSection C σ hSmooth q Z i₁) Z := by
    rw [complexFibreCotangentCoordinateSection, ← hb₁]
    exact affineKaehlerBasis_isFrameOn (complexFibreMap C σ) Z hZ b₁
  have hc : affineKaehlerFrameCoordinate (complexFibreMap C σ) Z hZ b₀ Z le_rfl
      (complexFibreCotangentCoordinateSection C σ hSmooth q Z i₁) = b₀.repr (b₁ 0) 0 := by
    rw [complexFibreCotangentCoordinateSection, ← hb₁]
    exact affineKaehlerFrameCoordinate_toSections (complexFibreMap C σ) Z hZ b₀ (b₁ 0)
  refine ⟨Z, hZ, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁,
    hb₀, hb₁, hf₀, hf₁, hanchor, hs₀, hs₁, ?_⟩
  rw [hc]
  exact ht

end ArithCoh.Archimedean
