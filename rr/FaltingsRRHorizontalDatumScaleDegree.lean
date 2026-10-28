import FaltingsRRHorizontalUnitRestrictionDegree

/-! SOURCE ONLY / UNCOMPILED. Constant exponential scaling of the SAME
computed point coefficient, read directly in the original support matrix.
This is the finite-word canonical infinity contribution, not a norm premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical BigOperators
local macro "scaleDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (N : C.X.Modules) (hN : LocallyRankOne N)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E

/-- No new coordinate: only multiply the already computed coefficient. -/
def actualRRDatumExpScale (σ : K →+* ℂ) (a : ℝ)
    (d : ∀ q : ComplexRationalPoint C σ, (scaleDatum% ActualRRPointGreenDatum) C σ N q)
    (q : ComplexRationalPoint C σ) : (scaleDatum% ActualRRPointGreenDatum) C σ N q :=
  (scaleDatum% ActualRRPointGreenDatum.mk) ((scaleDatum% ActualRRPointGreenDatum.coordinate) (d q))
    (Real.exp a * (scaleDatum% ActualRRPointGreenDatum.coefficient) (d q))
    (mul_pos (Real.exp_pos a) ((scaleDatum% ActualRRPointGreenDatum.coefficient_pos) (d q)))

theorem actualRRDatumRestrictionFrameNorm_expScale_log
    (σ : K →+* ℂ) (a : ℝ)
    (d : ∀ q : ComplexRationalPoint C σ, (scaleDatum% ActualRRPointGreenDatum) C σ N q) :
    Real.log (actualRRDatumRestrictionFrameNorm C E N hN σ (actualRRDatumExpScale C N σ a d)) =
      Real.log (actualRRDatumRestrictionFrameNorm C E N hN σ d) -
        ((originalSupportedCanonicalDetData C E N hN).rank : ℝ) * a := by
  let c := fun j => (scaleDatum% ActualRRPointGreenDatum.coordinate) (d (primeHorizontalOriginalPoint C E σ j))
  let w := fun j => (scaleDatum% ActualRRPointGreenDatum.coefficient) (d (primeHorizontalOriginalPoint C E σ j))
  let hw := fun j => (scaleDatum% ActualRRPointGreenDatum.coefficient_pos) (d (primeHorizontalOriginalPoint C E σ j))
  let B := actualRRSupportFrameMetricMatrix C E σ N hN c w hw
  have hmat : actualRRSupportFrameMetricMatrix C E σ N hN c
      (fun j => Real.exp a * w j) (fun j => mul_pos (Real.exp_pos a) (hw j)) =
      ((Real.exp a : ℂ)⁻¹) • B := by
    have hidx : actualRRSupportFramePointIndex C E σ N hN c (fun j => Real.exp a * w j)
        (fun j => mul_pos (Real.exp_pos a) (hw j)) =
        actualRRSupportFramePointIndex C E σ N hN c w hw := rfl
    ext i k
    rw [actualRRSupportFrameMetricMatrix_apply, hidx, Matrix.smul_apply, smul_eq_mul,
      show B i k = actualRRSupportFrameMetricMatrix C E σ N hN c w hw i k from rfl,
      actualRRSupportFrameMetricMatrix_apply]
    simp only [Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  change Real.log ‖(actualRRSupportFrameMetricMatrix C E σ N hN c
    (fun j => Real.exp a * w j) (fun j => mul_pos (Real.exp_pos a) (hw j))).det‖ = Real.log ‖B.det‖ - _
  rw [hmat, Matrix.det_smul, norm_mul, norm_pow, norm_inv]
  simp only [Fintype.card_fin]
  have hn : ‖B.det‖ ≠ 0 := norm_ne_zero_iff.mpr
    (actualRRSupportFrameMetricMatrix_det_ne_zero C E σ N hN c w hw)
  have hc : ‖(Real.exp a : ℂ)‖ = Real.exp a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos a)]
  rw [hc, Real.log_mul (pow_ne_zero _ (inv_ne_zero (Real.exp_ne_zero a))) hn,
    Real.log_pow, Real.log_inv, Real.log_exp]
  ring

theorem actualRRDatumRestrictionDegree_expScale
    (a : InfinitePlace K → ℝ)
    (d : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (scaleDatum% ActualRRPointGreenDatum) C w.embedding N q) :
    actualRRDatumRestrictionDegree C E N hN
      (fun w => actualRRDatumExpScale C N w.embedding (a w) (d w)) =
    actualRRDatumRestrictionDegree C E N hN d +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((originalSupportedCanonicalDetData C E N hN).rank : ℝ) * a w) := by
  simp only [actualRRDatumRestrictionDegree]
  simp_rw [actualRRDatumRestrictionFrameNorm_expScale_log]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
end ArithCoh.Faltings.RiemannRochConstruction
