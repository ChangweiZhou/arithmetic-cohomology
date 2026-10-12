module

public import RequestProject.Archimedean.ComplexFibreChosenChart
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.RingTheory.Kaehler.Basic

/-! Pointwise Kähler evaluation from the actual retained regular chart.

Actual section evaluation is a complex algebra homomorphism. Differentiating
its analytic chart expressions gives a derivation into the point-evaluation
module, hence a universal Kähler evaluator. The retained coordinate has
coefficient one because its analytic evaluation is the chart variable plus
its value at the center. No cotangent frame or Jacobian comparison is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

/-- The actual section-ring carrier, written without overloaded section notation. -/
abbrev ComplexFibreChartSectionRing : Type :=
  (complexFibre C σ).presheaf.obj
    (Opposite.op (complexFibreChosenChart C σ hSmooth p).affineOpen)


local instance chartKaehlerSectionAlgebra : Algebra ℂ (ComplexFibreChartSectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).affineOpen

/-- The actual point evaluation homomorphism of the retained affine chart. -/
def complexFibreChartEvaluationAlgHom (z : ℂ) : (ComplexFibreChartSectionRing C σ hSmooth p) →ₐ[ℂ] ℂ :=
  (AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ)
    (complexFibreChosenChart C σ hSmooth p).isAffineOpen ((complexFibreChosenChart C σ hSmooth p).chart.symm z)).toAlgHom


theorem complexFibreChartEvaluationAlgHom_apply (z : ℂ) (a : (ComplexFibreChartSectionRing C σ hSmooth p)) :
    (complexFibreChartEvaluationAlgHom C σ hSmooth p) z a = AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
      ((complexFibreChosenChart C σ hSmooth p).chart.symm z) a :=
  AffineSchemePoint.toAffineComplexPoint_apply (complexFibreMap C σ)
    (complexFibreChosenChart C σ hSmooth p).isAffineOpen ((complexFibreChosenChart C σ hSmooth p).chart.symm z) a

theorem complexFibreChartEvaluationAlgHom_analytic (a : (ComplexFibreChartSectionRing C σ hSmooth p)) :
    AnalyticOnNhd ℂ (fun z => (complexFibreChartEvaluationAlgHom C σ hSmooth p) z a) (complexFibreChosenChart C σ hSmooth p).chart.target := by
  simpa only [complexFibreChartEvaluationAlgHom_apply] using (complexFibreChosenChart C σ hSmooth p).analytic_inverse_evaluation a

/-- Scalars from the section algebra act through the genuine point evaluation. -/
def complexFibreChartPointModule (z : ℂ) : Module (ComplexFibreChartSectionRing C σ hSmooth p) ℂ :=
  ((complexFibreChartEvaluationAlgHom C σ hSmooth p) z).toRingHom.toModule


/-- Differentiation of actual analytic section expressions is complex-linear. -/
def complexFibreChartDerivativeLinear (z : ℂ)
    (hz : z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target) : (ComplexFibreChartSectionRing C σ hSmooth p) →ₗ[ℂ] ℂ where
  toFun a := deriv (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w a) z
  map_add' a b := by
    simp only [map_add]
    exact deriv_fun_add
      ((complexFibreChartEvaluationAlgHom_analytic C σ hSmooth p a z hz).differentiableAt)
      ((complexFibreChartEvaluationAlgHom_analytic C σ hSmooth p b z hz).differentiableAt)
  map_smul' c a := by
    simp only [map_smul, smul_eq_mul]
    exact deriv_const_mul_field c

/-- The Leibniz law uses precisely the point-evaluation module action. -/
def complexFibreChartPointDerivation (z : ℂ)
    (hz : z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    letI := complexFibreChartPointModule C σ hSmooth p z
    Derivation ℂ (ComplexFibreChartSectionRing C σ hSmooth p) ℂ := by
  letI := complexFibreChartPointModule C σ hSmooth p z
  refine Derivation.mk' (complexFibreChartDerivativeLinear C σ hSmooth p z hz) ?_
  intro a b
  change deriv (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w (a * b)) z =
    (complexFibreChartEvaluationAlgHom C σ hSmooth p) z a * deriv (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w b) z + (complexFibreChartEvaluationAlgHom C σ hSmooth p) z b * deriv (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w a) z
  simp only [map_mul]
  rw [deriv_fun_mul
    ((complexFibreChartEvaluationAlgHom_analytic C σ hSmooth p a z hz).differentiableAt)
    ((complexFibreChartEvaluationAlgHom_analytic C σ hSmooth p b z hz).differentiableAt)]
  ring

/-- The universal evaluator of the original algebraic Kähler module at the
actual chart point, with its section-algebra action specified explicitly. -/
def complexFibreChartKaehlerEvaluation (z : ℂ)
    (hz : z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    letI := complexFibreChartPointModule C σ hSmooth p z
    KaehlerDifferential ℂ (ComplexFibreChartSectionRing C σ hSmooth p) →ₗ[(ComplexFibreChartSectionRing C σ hSmooth p)] ℂ := by
  letI := complexFibreChartPointModule C σ hSmooth p z
  letI : IsScalarTower ℂ (ComplexFibreChartSectionRing C σ hSmooth p) ℂ := IsScalarTower.of_algebraMap_smul fun c v => by
    change (complexFibreChartEvaluationAlgHom C σ hSmooth p) z (algebraMap ℂ (ComplexFibreChartSectionRing C σ hSmooth p) c) * v = c * v
    exact congrArg (fun w : ℂ => w * v) (((complexFibreChartEvaluationAlgHom C σ hSmooth p) z).commutes c)
  exact (complexFibreChartPointDerivation C σ hSmooth p z hz).liftKaehlerDifferential

/-- Evaluation of each universal differential is the literal analytic derivative. -/
theorem complexFibreChartKaehlerEvaluation_D (z : ℂ)
    (hz : z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (a : (ComplexFibreChartSectionRing C σ hSmooth p)) :
    complexFibreChartKaehlerEvaluation C σ hSmooth p z hz (KaehlerDifferential.D ℂ (ComplexFibreChartSectionRing C σ hSmooth p) a) =
      deriv (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w a) z := by
  letI := complexFibreChartPointModule C σ hSmooth p z
  letI : IsScalarTower ℂ (ComplexFibreChartSectionRing C σ hSmooth p) ℂ := IsScalarTower.of_algebraMap_smul fun c v => by
    change (complexFibreChartEvaluationAlgHom C σ hSmooth p) z (algebraMap ℂ (ComplexFibreChartSectionRing C σ hSmooth p) c) * v = c * v
    exact congrArg (fun w : ℂ => w * v) (((complexFibreChartEvaluationAlgHom C σ hSmooth p) z).commutes c)
  exact Derivation.liftKaehlerDifferential_comp_D
    (complexFibreChartPointDerivation C σ hSmooth p z hz) a

/-- The actual retained coordinate has derivative one. This follows from
regularCoordinate on the open target, not from a cotangent-frame premise. -/
theorem complexFibreChartPointDerivation_coordinate (z : ℂ)
    (hz : z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    complexFibreChartPointDerivation C σ hSmooth p z hz (complexFibreChosenChart C σ hSmooth p).coordinate = 1 := by
  let c := AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).center (complexFibreChosenChart C σ hSmooth p).coordinate
  have heval : (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w (complexFibreChosenChart C σ hSmooth p).coordinate) =ᶠ[𝓝 z] (fun w => w + c) := by
    filter_upwards [(complexFibreChosenChart C σ hSmooth p).chart.open_target.mem_nhds hz] with w hw
    have hcoord := (complexFibreChosenChart C σ hSmooth p).regularCoordinate ((complexFibreChosenChart C σ hSmooth p).chart.symm w)
    rw [(complexFibreChosenChart C σ hSmooth p).chart.right_inv hw] at hcoord
    rw [complexFibreChartEvaluationAlgHom_apply]
    exact (sub_eq_iff_eq_add).mp hcoord.symm
  change deriv (fun w => (complexFibreChartEvaluationAlgHom C σ hSmooth p) w (complexFibreChosenChart C σ hSmooth p).coordinate) z = 1
  rw [heval.deriv_eq]
  exact ((hasDerivAt_id z).add_const c).deriv

/-- The universal differential of the original retained algebraic coordinate
is evaluated to one by the genuinely constructed Kähler evaluator. -/
theorem complexFibreChartKaehlerEvaluation_coordinate (z : ℂ)
    (hz : z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target) :
    complexFibreChartKaehlerEvaluation C σ hSmooth p z hz
      (KaehlerDifferential.D ℂ (ComplexFibreChartSectionRing C σ hSmooth p) (complexFibreChosenChart C σ hSmooth p).coordinate) = 1 := by
  rw [complexFibreChartKaehlerEvaluation_D]
  exact complexFibreChartPointDerivation_coordinate C σ hSmooth p z hz

end ArithCoh.Archimedean
