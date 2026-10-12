module

public import RequestProject.Archimedean.ComplexFibreChartKaehlerEvaluation
public import RequestProject.Archimedean.PrincipalChartAnalytic

/-! Actual Kähler evaluation on a principal restriction of a retained chart.
The localization theorem supplies analytic evaluation for every section of
the smaller affine open. Differentiation constructs the genuine point
module derivation and its universal evaluator. All restriction and coordinate
properties come from the original chart and structure-sheaf maps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The original structure-presheaf section carrier on an actual fibre open. -/
abbrev ComplexFibreOpenSectionRing (W : (complexFibre C σ).Opens) : Type :=
  (complexFibre C σ).presheaf.obj (Opposite.op W)

local instance principalKaehlerSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) := affineSectionAlgebra (complexFibreMap C σ) W

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

/-- The original chart restricted using the proved actual point open embedding. -/
def complexFibrePrincipalChart : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ W) ℂ :=
  restrictChart (complexFibreMap C σ) i
    (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).isAffineOpen a i hW)
    r (complexFibreChosenChart C σ hSmooth p).chart

/-- Actual algebra evaluation on the principal restriction. -/
def complexFibrePrincipalChartEvaluationAlgHom (z : ℂ) : (ComplexFibreOpenSectionRing C σ W) →ₐ[ℂ] ℂ :=
  (AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ)
    (by rw [hW]; exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen a)
    ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z)).toAlgHom

theorem complexFibrePrincipalChartEvaluationAlgHom_apply (z : ℂ) (b : (ComplexFibreOpenSectionRing C σ W)) :
    (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z b = sectionEvaluation (complexFibreMap C σ) ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z) b :=
  AffineSchemePoint.toAffineComplexPoint_apply (complexFibreMap C σ)
    (by rw [hW]; exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen a) _ b

/-- Localization supplies analyticity of every actual restricted section. -/
theorem complexFibrePrincipalChartEvaluationAlgHom_analytic (b : (ComplexFibreOpenSectionRing C σ W)) :
    AnalyticOnNhd ℂ (fun z => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z b) (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target := by
  simpa only [complexFibrePrincipalChartEvaluationAlgHom_apply] using
    analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth p).isAffineOpen a i hW
      (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).isAffineOpen a i hW)
      r (complexFibreChosenChart C σ hSmooth p).chart (complexFibreChosenChart C σ hSmooth p).analytic_inverse_evaluation b

/-- Scalar action through the actual point of the restricted open. -/
def complexFibrePrincipalChartPointModule (z : ℂ) : Module (ComplexFibreOpenSectionRing C σ W) ℂ :=
  ((complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z).toRingHom.toModule

def complexFibrePrincipalChartDerivativeLinear (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    (ComplexFibreOpenSectionRing C σ W) →ₗ[ℂ] ℂ where
  toFun b := deriv (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) w b) z
  map_add' b c := by
    simp only [map_add]
    exact deriv_fun_add ((complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r b z hz).differentiableAt)
      ((complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r c z hz).differentiableAt)
  map_smul' c b := by
    simp only [map_smul, smul_eq_mul]
    exact deriv_const_mul_field c

def complexFibrePrincipalChartPointDerivation (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
    Derivation ℂ (ComplexFibreOpenSectionRing C σ W) ℂ := by
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
  refine Derivation.mk' (complexFibrePrincipalChartDerivativeLinear C σ hSmooth p W i a hW r z hz) ?_
  intro b c
  change deriv (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) w (b * c)) z =
    (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z b * deriv (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) w c) z +
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z c * deriv (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) w b) z
  simp only [map_mul]
  rw [deriv_fun_mul ((complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r b z hz).differentiableAt)
    ((complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r c z hz).differentiableAt)]
  ring

def complexFibrePrincipalChartKaehlerEvaluation (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
    KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W) →ₗ[(ComplexFibreOpenSectionRing C σ W)] ℂ := by
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
  letI : IsScalarTower ℂ (ComplexFibreOpenSectionRing C σ W) ℂ := IsScalarTower.of_algebraMap_smul fun c v => by
    change (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z (algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) c) * v = c * v
    exact congrArg (fun w : ℂ => w * v) (((complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z).commutes c)
  exact (complexFibrePrincipalChartPointDerivation C σ hSmooth p W i a hW r z hz).liftKaehlerDifferential

theorem complexFibrePrincipalChartKaehlerEvaluation_D
    (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) (b : (ComplexFibreOpenSectionRing C σ W)) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r z hz (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) b) = deriv (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) w b) z := by
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
  letI : IsScalarTower ℂ (ComplexFibreOpenSectionRing C σ W) ℂ := IsScalarTower.of_algebraMap_smul fun c v => by
    change (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z (algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) c) * v = c * v
    exact congrArg (fun w : ℂ => w * v) (((complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) z).commutes c)
  exact Derivation.liftKaehlerDifferential_comp_D (complexFibrePrincipalChartPointDerivation C σ hSmooth p W i a hW r z hz) b

/-- The restricted original coordinate is still normalized by actual differentiation. -/
theorem complexFibrePrincipalChartKaehlerEvaluation_coordinate
    (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r z hz (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate)) = 1 := by
  let centerValue := sectionEvaluation (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).center (complexFibreChosenChart C σ hSmooth p).coordinate
  have heval : (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r) w (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate)) =ᶠ[𝓝 z]
      (fun w => w + centerValue) := by
    filter_upwards [(complexFibrePrincipalChart C σ hSmooth p W i a hW r).open_target.mem_nhds hz] with w hw
    have hcoord := restrictChart_regularCoordinate (complexFibreMap C σ) i
      (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).isAffineOpen a i hW)
      r (complexFibreChosenChart C σ hSmooth p).chart (complexFibreChosenChart C σ hSmooth p).coordinate centerValue (complexFibreChosenChart C σ hSmooth p).regularCoordinate ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm w)
    change (complexFibrePrincipalChart C σ hSmooth p W i a hW r) ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm w) =
      sectionEvaluation (complexFibreMap C σ) ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm w) (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate) - centerValue at hcoord
    rw [(complexFibrePrincipalChart C σ hSmooth p W i a hW r).right_inv hw] at hcoord
    rw [complexFibrePrincipalChartEvaluationAlgHom_apply]
    exact (sub_eq_iff_eq_add).mp hcoord.symm
  rw [complexFibrePrincipalChartKaehlerEvaluation_D, heval.deriv_eq]
  exact ((hasDerivAt_id z).add_const centerValue).deriv

end ArithCoh.Archimedean
