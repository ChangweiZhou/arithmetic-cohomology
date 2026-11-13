module

public import RequestProject.Faltings.Calculus.PulledUnitFrame
public import RequestProject.Archimedean.ComplexFibreUnitLineBridge
public import RequestProject.Archimedean.ComplexFibreSmoothLineMetric

/-!
# The canonical unit metric in the original complex-fibre coefficient atlas

The canonical algebraic base-change frame of the actual pulled-back O_X
defines its unit coefficients in every existing frame chart. Their
nonvanishing and analyticity are consequences of the proved geometric
frame transitions. The literal inverse squared coefficients then construct
the canonical metric, with unit length one and the exact metric cocycle.

This supplies the canonical coefficient metric required for the scalar
specialization of the existing Dolbeault theory. It neither selects the
canonical probability area form nor identifies the normalized scalar
generator or constructs its Green kernel.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Faltings.Calculus
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The global frame is furnished by the genuine base-change map. -/
def complexFibreCanonicalUnitFrame :
    ModuleTrivialOn (complexLine C σ O) ⊤ :=
  pulledStructureSheafGlobalFrame (complexFibreι C σ)

/-- At a specified center use the actual coordinate chart with the
canonical algebraic unit frame on the whole complex fibre. -/
def complexFibreCanonicalUnitFrameChart (p : ComplexRationalPoint C σ) :
    ComplexFibreLineFrameChartIndex C σ O where
  center := p
  frameOpen := ⊤
  frame := complexFibreCanonicalUnitFrame C σ
  center_mem := by trivial

/-- The actual unit coefficient, expressed using the existing geometric
frame-transition function. -/
def complexFibreCanonicalUnitCoefficient
    (i : ComplexFibreLineFrameChartIndex C σ O) : ℂ → ℂ :=
  complexFibreLineFrameCoefficient C σ hSmooth O i
    (complexFibreCanonicalUnitFrameChart C σ i.center)

theorem complexFibreCanonicalUnitCoefficient_domain
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ i.center))).source := by
  refine ⟨hz, ?_⟩
  exact ⟨((complexFibreLineFrameChart C σ hSmooth O i).map_target hz).1, by trivial⟩

theorem complexFibreCanonicalUnitCoefficient_eq_at
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z =
      complexLineTransitionAt C σ i.frame (complexFibreCanonicalUnitFrame C σ)
        ((complexFibreLineFrameChart C σ hSmooth O i).symm z) hz.2 (by trivial) :=
  complexFibreLineFrameCoefficient_eq_at C σ hSmooth O i
    (complexFibreCanonicalUnitFrameChart C σ i.center) z
    (complexFibreCanonicalUnitCoefficient_domain C σ hSmooth i z hz)

/-- The coefficient really evaluates the previously constructed
pulled-back unit section in the original frame, on its original open. -/
theorem complexFibreCanonicalUnitCoefficient_eq_evaluated_section
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z =
      sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ i.frameOpen
          ((complexFibreLineFrameChart C σ hSmooth O i).symm z) hz.2)
        (i.frame.e i.frameOpen le_rfl
          ((complexFibrePulledUnitSection C σ).val (op i.frameOpen))) := by
  rw [complexFibreCanonicalUnitCoefficient_eq_at C σ hSmooth i z hz]
  rw [complexLineTransitionAt_eq_evaluated C σ i.frame
    (complexFibreCanonicalUnitFrame C σ)
    ((complexFibreLineFrameChart C σ hSmooth O i).symm z) hz.2 (by trivial)
    i.frameOpen le_rfl le_top
    (complexRationalPointLift C σ i.frameOpen
      ((complexFibreLineFrameChart C σ hSmooth O i).symm z) hz.2)
    (complexRationalPointLift_inclusion C σ i.frameOpen
      ((complexFibreLineFrameChart C σ hSmooth O i).symm z) hz.2)]
  unfold evaluatedLineTransition lineTransition
  exact congrArg (fun s => sectionEvaluation (complexFibreMap C σ)
    (complexRationalPointLift C σ i.frameOpen
      ((complexFibreLineFrameChart C σ hSmooth O i).symm z) hz.2)
    (i.frame.e i.frameOpen le_rfl s))
    (pulledStructureSheafUnitSection_eq_frame_inv
      (complexFibreι C σ) i.frameOpen).symm

theorem complexFibreCanonicalUnitCoefficient_ne_zero
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z ≠ 0 := by
  rw [complexFibreCanonicalUnitCoefficient_eq_at C σ hSmooth i z hz]
  exact complexLineTransitionAt_ne_zero C σ i.frame
    (complexFibreCanonicalUnitFrame C σ) _ _ _

theorem complexFibreCanonicalUnitCoefficient_analyticOnNhd
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    AnalyticOnNhd ℂ (complexFibreCanonicalUnitCoefficient C σ hSmooth i)
      (complexFibreLineFrameChart C σ hSmooth O i).target :=
  (complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth O i
    (complexFibreCanonicalUnitFrameChart C σ i.center)).mono
    (complexFibreCanonicalUnitCoefficient_domain C σ hSmooth i)

/-- Unit coefficients obey the original descent cocycle because both
are actual transitions to the same global algebraic frame. -/
theorem complexFibreCanonicalUnitCoefficient_overlap
    (i j : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z =
      complexFibreLineFrameCoefficient C σ hSmooth O i j z *
        complexFibreCanonicalUnitCoefficient C σ hSmooth j
          (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth O j)) z) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let p := (φ i).symm z
  have hpj : p ∈ (φ j).source := hz.2
  have hzj : (φ j) p ∈ (φ j).target := (φ j).map_source hpj
  change complexFibreCanonicalUnitCoefficient C σ hSmooth i z =
    complexFibreLineFrameCoefficient C σ hSmooth O i j z *
      complexFibreCanonicalUnitCoefficient C σ hSmooth j ((φ j) p)
  rw [complexFibreCanonicalUnitCoefficient_eq_at C σ hSmooth i z hz.1,
    complexFibreLineFrameCoefficient_eq_at C σ hSmooth O i j z hz,
    complexFibreCanonicalUnitCoefficient_eq_at C σ hSmooth j ((φ j) p) hzj]
  change complexLineTransitionAt C σ i.frame (complexFibreCanonicalUnitFrame C σ) p _ _ =
    complexLineTransitionAt C σ i.frame j.frame p _ _ *
      complexLineTransitionAt C σ j.frame (complexFibreCanonicalUnitFrame C σ)
        ((φ j).symm ((φ j) p)) _ _
  have hsame : ∀ (q r : ComplexRationalPoint C σ)
      (hq : q.val default ∈ j.frameOpen) (hr : r.val default ∈ j.frameOpen),
      q = r →
        complexLineTransitionAt C σ j.frame (complexFibreCanonicalUnitFrame C σ)
          q hq (by trivial) =
        complexLineTransitionAt C σ j.frame (complexFibreCanonicalUnitFrame C σ)
          r hr (by trivial) := by
    intro q r hq hr h
    cases h
    rfl
  rw [hsame ((φ j).symm ((φ j) p)) p hzj.2 hpj.2 ((φ j).left_inv hpj)]
  exact (complexLineTransitionAt_comp C σ i.frame j.frame
    (complexFibreCanonicalUnitFrame C σ) p hz.1.2 hz.2.2 (by trivial)).symm

/-- The literal inverse squared coefficient of the actual unit. -/
def complexFibreCanonicalUnitWeight
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℝ :=
  (Complex.normSq (complexFibreCanonicalUnitCoefficient C σ hSmooth i z))⁻¹

theorem complexFibreCanonicalUnitWeight_smooth
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContDiffOn ℝ ∞ (complexFibreCanonicalUnitWeight C σ hSmooth i)
      (complexFibreLineFrameChart C σ hSmooth O i).target :=
  (complexFibreLineFrameCoefficient_inv_normSq_smooth C σ hSmooth O i
    (complexFibreCanonicalUnitFrameChart C σ i.center)).mono
    (complexFibreCanonicalUnitCoefficient_domain C σ hSmooth i)

theorem complexFibreCanonicalUnitWeight_positive
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    0 < complexFibreCanonicalUnitWeight C σ hSmooth i z :=
  inv_pos.mpr (Complex.normSq_pos.mpr
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz))

theorem complexFibreCanonicalUnitWeight_unit_norm
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreCanonicalUnitWeight C σ hSmooth i z *
      Complex.normSq (complexFibreCanonicalUnitCoefficient C σ hSmooth i z) = 1 :=
  inv_mul_cancel₀ (Complex.normSq_pos.mpr
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz)).ne'

theorem complexFibreCanonicalUnitWeight_transition
    (i j : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    complexFibreCanonicalUnitWeight C σ hSmooth i z =
      Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth O j i
        (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j)) z)) *
      complexFibreCanonicalUnitWeight C σ hSmooth j
        (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j)) z) := by
  have hrev := congrArg Complex.normSq
    (complexFibreLineFrameCoefficient_mul_reverse_transport C σ hSmooth O i j z hz)
  rw [Complex.normSq_mul, map_one] at hrev
  have hg : Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth O i j z) ≠ 0 :=
    (Complex.normSq_pos.mpr
      (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth O i j z hz)).ne'
  have hinv := ((mul_eq_one_iff_inv_eq₀ hg).mp hrev).symm
  unfold complexFibreCanonicalUnitWeight
  rw [complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz,
    Complex.normSq_mul, mul_inv_rev, hinv]
  exact mul_comm _ _

/-- The canonical positive smooth metric on the genuine pulled-back O_X,
constructed in the original line-coefficient metric type. -/
def complexFibreCanonicalUnitMetric :
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth O where
  weight := complexFibreCanonicalUnitWeight C σ hSmooth
  smooth := complexFibreCanonicalUnitWeight_smooth C σ hSmooth
  positive := complexFibreCanonicalUnitWeight_positive C σ hSmooth
  transition := complexFibreCanonicalUnitWeight_transition C σ hSmooth

/-- Any coefficient metric making the actual global unit have squared
length one has these same weights on every genuine chart target. -/
theorem complexFibreCanonicalUnitMetric_unique
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth O)
    (hH : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target →
      H.weight i z * Complex.normSq
        (complexFibreCanonicalUnitCoefficient C σ hSmooth i z) = 1)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    H.weight i z = (complexFibreCanonicalUnitMetric C σ hSmooth).weight i z := by
  exact (mul_eq_one_iff_eq_inv₀ (Complex.normSq_pos.mpr
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz)).ne').mp (hH i z hz)

end ArithCoh.Archimedean
