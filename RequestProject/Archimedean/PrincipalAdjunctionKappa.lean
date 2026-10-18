import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation
import RequestProject.Archimedean.CommonRefinedAdjunctionSections

/-!
# The actual adjunction frame coefficient on a principal refinement

The internal evaluator lemmas below use only differentiation of actual section
evaluation. Every fixed algebraic differential has an analytic coefficient on
the retained principal chart. A rank-one generator has nonzero coefficient
because the differential of the retained coordinate evaluates to one.

The geometric specialization is supplied in this owner from the original
adjunction frame and its constructed section-to-differential equivalence.
No independence of refinement choices is asserted.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint
open scoped Topology

namespace ArithCoh.Archimedean.PrincipalAdjunctionKappa

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance coefficientSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

local notation "B" => ComplexFibreOpenSectionRing C σ W
local notation "d" => complexFibrePrincipalChart C σ hSmooth p W i a hW r
local notation "ev" => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r
local notation "E" => complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r

/-- Zero-extension is only a way of giving the genuine coefficient a total domain. -/
private def coefficient (ω : KaehlerDifferential ℂ B) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (d).target then E z hz ω else 0

local notation "κ" => coefficient C σ hSmooth p W i a hW r

private theorem coefficient_apply (ω : KaehlerDifferential ℂ B)
    (z : ℂ) (hz : z ∈ (d).target) : κ ω z = E z hz ω := by
  classical
  simp only [coefficient, dif_pos hz]

private theorem coefficient_zero (z : ℂ) : κ 0 z = 0 := by
  classical
  by_cases hz : z ∈ (d).target
  · simp only [coefficient, dif_pos hz, map_zero]
  · simp only [coefficient, dif_neg hz]

private theorem coefficient_add (ω η : KaehlerDifferential ℂ B) (z : ℂ) :
    κ (ω + η) z = κ ω z + κ η z := by
  classical
  by_cases hz : z ∈ (d).target
  · simp only [coefficient, dif_pos hz, map_add]
  · simp only [coefficient, dif_neg hz, add_zero]

private theorem coefficient_smul (b : B) (ω : KaehlerDifferential ℂ B) (z : ℂ) :
    κ (b • ω) z = ev z b * κ ω z := by
  classical
  by_cases hz : z ∈ (d).target
  · letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
    simp only [coefficient, dif_pos hz]
    exact (E z hz).map_smul b ω
  · simp only [coefficient, dif_neg hz, mul_zero]

/-- Generation by universal differentials proves regularity for every fixed form. -/
private theorem coefficient_analytic (ω : KaehlerDifferential ℂ B) :
    AnalyticOnNhd ℂ (κ ω) (d).target := by
  classical
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D ℂ B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨b, rfl⟩
    apply (complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r b).deriv.congr (d).open_target
    intro z hz
    simp only [coefficient, dif_pos hz, complexFibrePrincipalChartKaehlerEvaluation_D]
  · apply (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (d).target).congr (d).open_target
    intro z _
    exact (coefficient_zero C σ hSmooth p W i a hW r z).symm
  · intro ω η _ _ hω hη
    apply (hω.add hη).congr (d).open_target
    intro z _
    exact (coefficient_add C σ hSmooth p W i a hW r ω η z).symm
  · intro b ω _ hω
    apply ((complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r b).mul hω).congr (d).open_target
    intro z _
    exact (coefficient_smul C σ hSmooth p W i a hW r b ω z).symm

/-- Linear equivalence supplies the generator relation; coordinate evaluation forces nonvanishing. -/
private theorem coefficient_generator_ne_zero
    (e : B ≃ₗ[B] KaehlerDifferential ℂ B) (z : ℂ) (hz : z ∈ (d).target) :
    κ (e 1) z ≠ 0 := by
  rw [coefficient_apply C σ hSmooth p W i a hW r (e 1) z hz]
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
  intro hzero
  let δ := KaehlerDifferential.D ℂ B
    (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate)
  have hδ : (e.symm δ) • e 1 = δ := by
    calc
      (e.symm δ) • e 1 = e ((e.symm δ) • (1 : B)) := (e.map_smul _ _).symm
      _ = e (e.symm δ) := by rw [smul_eq_mul, mul_one]
      _ = δ := e.apply_symm_apply δ
  have hδzero : E z hz δ = 0 := by
    rw [← hδ, map_smul, hzero, smul_zero]
  have hcoord := complexFibrePrincipalChartKaehlerEvaluation_coordinate C σ hSmooth p W i a hW r z hz
  change E z hz δ = 1 at hcoord
  exact one_ne_zero (hcoord.symm.trans hδzero)

private theorem coefficient_equiv_apply
    (e : B ≃ₗ[B] KaehlerDifferential ℂ B) (b : B) (z : ℂ) :
    κ (e b) z = ev z b * κ (e 1) z := by
  have hb : e b = b • e 1 := by
    simpa only [smul_eq_mul, mul_one] using e.map_smul b (1 : B)
  rw [hb, coefficient_smul]

end ArithCoh.Archimedean.PrincipalAdjunctionKappa

open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections

namespace ArithCoh.Archimedean.PrincipalAdjunctionKappa

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance actualCoefficientChartAlgebra :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
local instance actualCoefficientPrincipalAlgebra : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance actualCoefficientLocalizedAlgebra : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
  (hAffine : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance actualCoefficientSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve σ W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
variable (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W)
variable {V : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens}
  (A : ModuleTrivialOn (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) V)
  (hFrame : W ≤ V)

local notation "d₀" =>
  complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0
local notation "ev₀" =>
  complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0
local notation "E₀" =>
  complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0
local notation "Ψ₀" =>
  actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hAffine hRange
local notation "e₀" =>
  actualFrameDifferentialEquiv C σ i a r k b h hSmooth q W hAffine hRange A hFrame

/-- The coefficient of the retained original `omegaAdj` frame, obtained by
evaluating its image under the constructed adjunction on the common open. -/
def actualFrameCoefficient : ℂ → ℂ :=
  coefficient C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0 (e₀ 1)

local notation "κ₀" =>
  actualFrameCoefficient C σ i a r k b h hSmooth q W hAffine hRange p j t hPrincipal x0 A hFrame

/-- Analyticity is derived for the literal original adjunction frame. -/
theorem actualFrameCoefficient_analytic : AnalyticOnNhd ℂ κ₀ (d₀).target :=
  coefficient_analytic C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0 (e₀ 1)

/-- The actual retained frame has nonzero coefficient throughout the genuine target. -/
theorem actualFrameCoefficient_ne_zero (z : ℂ) (hz : z ∈ (d₀).target) : κ₀ z ≠ 0 := by
  unfold actualFrameCoefficient
  generalize he : e₀ = e
  exact coefficient_generator_ne_zero C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0 e z hz

/-- Every original section is evaluated using its original frame coordinate
and the constructed coefficient. No differential compatibility is an input. -/
theorem actualSectionDifferentialEquiv_evaluation
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W))
    (z : ℂ) (hz : z ∈ (d₀).target) :
    E₀ z hz (Ψ₀ s) = ev₀ z (A.e W hFrame s) * κ₀ z := by
  unfold actualFrameCoefficient
  rw [actualSectionDifferentialEquiv_frameCoordinates C σ i a r k b h hSmooth q W hAffine hRange A hFrame s]
  rw [← coefficient_apply C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0
    (e₀ (A.e W hFrame s)) z hz]
  generalize he : e₀ = e
  exact coefficient_equiv_apply C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hPrincipal x0
    e (A.e W hFrame s) z

/-- The refined-local original-frame endpoint, with its analyticity,
nonvanishing, and actual section-coefficient multiplication all derived. -/
theorem actualFrameCoefficient_spec :
    AnalyticOnNhd ℂ κ₀ (d₀).target ∧
      (∀ z ∈ (d₀).target, κ₀ z ≠ 0) ∧
      ∀ (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W))
        (z : ℂ) (hz : z ∈ (d₀).target),
        E₀ z hz (Ψ₀ s) = ev₀ z (A.e W hFrame s) * κ₀ z :=
  ⟨actualFrameCoefficient_analytic C σ i a r k b h hSmooth q W hAffine hRange p j t hPrincipal x0 A hFrame,
    actualFrameCoefficient_ne_zero C σ i a r k b h hSmooth q W hAffine hRange p j t hPrincipal x0 A hFrame,
    actualSectionDifferentialEquiv_evaluation C σ i a r k b h hSmooth q W hAffine hRange p j t hPrincipal x0 A hFrame⟩

end ArithCoh.Archimedean.PrincipalAdjunctionKappa
