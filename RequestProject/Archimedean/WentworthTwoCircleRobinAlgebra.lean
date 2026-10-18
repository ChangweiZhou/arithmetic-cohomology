module

public import RequestProject.Archimedean.WentworthGrowingFourierTransport
public import RequestProject.Archimedean.WentworthCircleAbsD
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

/-!
# Algebraic elimination of the exterior normal from two harmonic Wronskians

The input is precisely the growing/decaying Wronskian conservation
already produced from real harmonic fields. The conclusion expresses
the initial -∂t-|n| Robin component using boundary VALUES at both
ends of a positive-width collar. This is the exact algebraic link
needed for the geometric input-to-remainder L² bound.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar

open ArithCoh.Archimedean.WentworthCircle

/-- Pure elimination: p and q are the two independent Robin
components at each endpoint and v are boundary values. -/
private theorem twoCircleRobin_eliminate
    (E I S omega va vb pa pb qa qb : ℝ)
    (hEI : E * I = 1)
    (hS : E - I = 2 * S)
    (hP : pa = E * pb)
    (hQ : qa = I * qb)
    (hVa : pa - qa = 2 * omega * va)
    (hVb : pb - qb = 2 * omega * vb) :
    S * qa = omega * (I * va - vb) := by
  have hPb : pb = I * pa := by
    calc
      pb = (I * E) * pb := by rw [mul_comm I E, hEI, one_mul]
      _ = I * (E * pb) := by ring
      _ = I * pa := by rw [← hP]
  have hQb : qb = E * qa := by
    calc
      qb = (E * I) * qb := by rw [hEI, one_mul]
      _ = E * (I * qb) := by ring
      _ = E * qa := by rw [← hQ]
  have hPa : pa = qa + 2 * omega * va := by linarith
  have hVb' : I * pa - E * qa = 2 * omega * vb := by
    rw [← hPb, ← hQb]
    exact hVb
  have hAlgebra : (E - I) * qa = 2 * omega * (I * va - vb) := by
    calc
      _ = I * (2 * omega * va) - (I * pa - E * qa) := by
        rw [hPa]
        ring
      _ = I * (2 * omega * va) - 2 * omega * vb := by rw [hVb']
      _ = 2 * omega * (I * va - vb) := by ring
  calc
    S * qa = ((2 * S) * qa) / 2 := by ring
    _ = ((E - I) * qa) / 2 := by rw [hS]
    _ = (2 * omega * (I * va - vb)) / 2 := by rw [hAlgebra]
    _ = omega * (I * va - vb) := by ring

/-- Actual smooth periodic HARMONIC collar: the real Fourier-tested
Robin remainder at the inner radius is determined by the two
REAL boundary-value Fourier tests, with NO outer normal on the RHS.
This is deduced from BOTH ACTUAL growing and decaying tests. -/
theorem decayingModeRobinComponent_twoCircle_mul_sinh
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    Real.sinh (frequency n * (b - a)) *
      decayingModeRobinComponent u L n a =
    frequency n *
      (Real.exp (-(frequency n * (b - a))) *
        harmonicModeValueComponent u L n a -
        harmonicModeValueComponent u L n b) := by
  let omega := frequency n
  let s := b - a
  let E := Real.exp (omega * s)
  let I := Real.exp (-(omega * s))
  let S := Real.sinh (omega * s)
  let pa := growingModeRobinComponent u L n a
  let pb := growingModeRobinComponent u L n b
  let qa := decayingModeRobinComponent u L n a
  let qb := decayingModeRobinComponent u L n b
  let va := harmonicModeValueComponent u L n a
  let vb := harmonicModeValueComponent u L n b
  have hEI : E * I = 1 := by
    dsimp [E, I]
    rw [← Real.exp_add]
    simp
  have hS : E - I = 2 * S := by
    dsimp [E, I, S]
    have hPlus : Real.exp (omega * s) =
        Real.cosh (omega * s) + Real.sinh (omega * s) :=
      (Real.cosh_add_sinh (omega * s)).symm
    have hMinus : Real.exp (-(omega * s)) =
        Real.cosh (omega * s) - Real.sinh (omega * s) :=
      (Real.cosh_sub_sinh (omega * s)).symm
    rw [hPlus, hMinus]
    ring
  have hP : pa = E * pb :=
    growingModeRobinComponent_transport u hu hper a b hab hharm L n
  have hQ : qa = I * qb := by
    dsimp only [qa, qb, I, omega, s]
    simpa only [show frequency n * (a - b) =
      -(frequency n * (b - a)) by ring] using
        (decayingModeRobinComponent_transport
          u hu hper a b hab hharm L n)
  have hVa : pa - qa = 2 * omega * va :=
    growing_sub_decaying_eq_twice_frequency_value u L n a
  have hVb : pb - qb = 2 * omega * vb :=
    growing_sub_decaying_eq_twice_frequency_value u L n b
  exact twoCircleRobin_eliminate E I S omega va vb pa pb qa qb
    hEI hS hP hQ hVa hVb

/-- A uniform, frequency-independent positive-width two-circle estimate
from the exact harmonic endpoint identity. This is the real analytic
smoothing mechanism: NO outer boundary derivative appears. -/
theorem abs_robin_le_twoValues_of_sinh_identity
    (omega s ua ub q : ℝ) (homega : 0 < omega) (hs : 0 < s)
    (h : Real.sinh (omega * s) * q =
      omega * (Real.exp (-(omega * s)) * ua - ub)) :
    |q| ≤ (|ua| + |ub|) / s := by
  have hx : 0 < omega * s := mul_pos homega hs
  have hSinh : 0 < Real.sinh (omega * s) := Real.sinh_pos_iff.mpr hx
  have hSinhLe : omega * s ≤ Real.sinh (omega * s) :=
    Real.self_le_sinh_iff.mpr hx.le
  have hExp : Real.exp (-(omega * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
  have hMul : |Real.exp (-(omega * s)) * ua| ≤ |ua| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hExp (abs_nonneg ua))
  have hTri : |Real.exp (-(omega * s)) * ua - ub| ≤ |ua| + |ub| := by
    calc
      _ ≤ |Real.exp (-(omega * s)) * ua| + |ub| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (Real.exp (-(omega * s)) * ua) (-ub))
      _ ≤ |ua| + |ub| := by linarith
  have hAbs : Real.sinh (omega * s) * |q| =
      omega * |Real.exp (-(omega * s)) * ua - ub| := by
    have hh := congrArg abs h
    simpa only [abs_mul, abs_of_pos hSinh, abs_of_pos homega] using hh
  have hNumerator : Real.sinh (omega * s) * |q| ≤
      omega * (|ua| + |ub|) :=
    hAbs.trans_le (mul_le_mul_of_nonneg_left hTri homega.le)
  have hCoeff : omega / Real.sinh (omega * s) ≤ 1 / s :=
    (div_le_div_iff₀ hSinh hs).mpr
      (by simpa only [one_mul] using hSinhLe)
  have hBound : |q| ≤ (omega * (|ua| + |ub|)) / Real.sinh (omega * s) := by
    apply (le_div_iff₀ hSinh).mpr
    calc
      |q| * Real.sinh (omega * s) =
          Real.sinh (omega * s) * |q| := mul_comm _ _
      _ ≤ omega * (|ua| + |ub|) := hNumerator
  calc
    |q| ≤ (omega * (|ua| + |ub|)) / Real.sinh (omega * s) := hBound
    _ = (omega / Real.sinh (omega * s)) * (|ua| + |ub|) := by ring
    _ ≤ (1 / s) * (|ua| + |ub|) :=
      mul_le_mul_of_nonneg_right hCoeff (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (|ua| + |ub|) / s := by ring

/-- For every nonzero signed frequency, the ORIGINAL C² harmonic
collar's real Robin remainder is controlled solely by two
REAL boundary VALUE coefficients, with the sharp width^{-1} scale. -/
theorem decayingModeRobinComponent_abs_le_twoValues
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a < b)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (hn : n ≠ 0) :
    |decayingModeRobinComponent u L n a| ≤
      (|harmonicModeValueComponent u L n a| +
        |harmonicModeValueComponent u L n b|) / (b - a) := by
  have hFrequency : 0 < frequency n := by
    have hnzero : frequency n ≠ 0 := fun h => hn ((frequency_eq_zero n).mp h)
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hnzero)
  exact abs_robin_le_twoValues_of_sinh_identity
    (frequency n) (b - a)
    (harmonicModeValueComponent u L n a)
    (harmonicModeValueComponent u L n b)
    (decayingModeRobinComponent u L n a)
    hFrequency (sub_pos.mpr hab)
    (decayingModeRobinComponent_twoCircle_mul_sinh
      u hu hper a b hab.le hharm L n)

end ArithCoh.Archimedean.WentworthCollar
end
