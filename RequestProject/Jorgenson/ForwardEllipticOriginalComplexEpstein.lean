module

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinEpstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Literal ORIGINAL complex Epstein Dirichlet series and genuine scalar spectrum

Previous J08 modules attached the independent real s>1 Epstein sum
to the normalized theta Mellin and identified the raw/area zetas
holomorphically at s=0. This source strengthens the Dirichlet
identification to every COMPLEX s with Re(s)>1, without defining
the Epstein series as the target regularized zeta.

E_tau(s)= sum_(m,n in Z²\{0})
            [(n-a*m)^2+(b*m)^2]^(-s), b>0.
The quadratic is strictly positive on the genuine punctured
integer lattice. Absolute convergence follows by comparing the
norm of the complex power to the independently proved real
Epstein kernel at exponent Re(s)>1.

Each original Fourier eigenvalue is
  lambda=(4*pi²/b²)*Q_tau.
The original positive-index equivalence and genuine complex
positive-real-base cpow factorization yield

  Z_raw(s)=(4*pi²/b²)^(-s)*E_tau(s),  Re(s)>1,
  Lambda_area(s)=(pi/b)^(-s)*Gamma(s)*E_tau(s), Re(s)>1.

This closes the complex spectral Dirichlet matching subcut J08,
without importing the desired eta determinant as an assumption.
No Lean/Lake/CI: uncompiled source candidate.
-/

@[expose] public noncomputable section

open Complex Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Original punctured integer-lattice quadratic is strictly
positive, so complex cpow carries no branch ambiguity. -/
theorem originalPuncturedEpsteinQuadratic_pos
    (a b : ℝ) (hb : 0 < b)
    (p : {p : ℤ × ℤ // p ≠ (0,0)}) :
    0 < originalEllipticQuadratic a b p.val.1 p.val.2 := by
  have hnonneg :
      0 ≤ originalEllipticQuadratic a b p.val.1 p.val.2 := by
    unfold originalEllipticQuadratic
    positivity
  have hne :
      originalEllipticQuadratic a b p.val.1 p.val.2 ≠ 0 := by
    intro hz
    have h := (originalEllipticQuadratic_eq_zero_iff
      a b hb p.val.1 p.val.2).mp hz
    apply p.property
    exact Prod.ext h.1 h.2
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- Independently defined genuine complex Epstein Dirichlet
series. It is neither the original scalar zeta definition nor
an eta-valued regularized determinant. -/
def originalGeneralComplexEpstein
    (a b : ℝ) (s : ℂ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
    (((originalEllipticQuadratic a b p.val.1 p.val.2 : ℝ) : ℂ)^(-s))

/-- Absolute convergence of the literal original complex Epstein
series on its TRUE half-plane Re(s)>1. -/
theorem originalGeneralComplexEpstein_summable
    (a b : ℝ) (hb : 0 < b)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
      (((originalEllipticQuadratic a b p.val.1 p.val.2 : ℝ) : ℂ)^(-s))) := by
  have hreal :
      Summable (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
        originalGeneralEpsteinKernel a b s.re p.val) :=
    (originalGeneralEpsteinKernel_summable a b s.re hb hs).subtype
      {p : ℤ × ℤ | p ≠ (0,0)}
  have hnorm :
      Summable (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
        ‖(((originalEllipticQuadratic a b
          p.val.1 p.val.2 : ℝ) : ℂ)^(-s))‖) := by
    convert hreal using 1
    ext p
    have hq := originalPuncturedEpsteinQuadratic_pos a b hb p
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq,
      neg_re,Real.rpow_neg hq.le]
    unfold originalGeneralEpsteinKernel
    rw [one_div, Real.inv_rpow hq.le]
  exact hnorm.of_norm

/-- On the real convergence line, the original complex series
agrees with the previous independently defined REAL Epstein
Z² Dirichlet, with the true zero mode removed. -/
theorem originalGeneralComplexEpstein_real_eq_original
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalGeneralComplexEpstein a b (s : ℂ) =
      (originalGeneralEpsteinSeries a b s : ℂ) := by
  rw [originalGeneralEpsteinSeries_eq_punctured a b s hb hs,
    Complex.ofReal_tsum]
  unfold originalGeneralComplexEpstein
  apply tsum_congr
  intro p
  have hq := originalPuncturedEpsteinQuadratic_pos a b hb p
  rw [show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hq.le (-s)]
  unfold originalGeneralEpsteinKernel
  congr 1
  rw [Real.rpow_neg hq.le, one_div, Real.inv_rpow hq.le]

/-- ORIGINAL positive eigenvalue at any nonzero integer frequency,
with the real factors of the complex power split using their
PROVED positivity, not a generic false cpow multiplication law. -/
theorem originalScalarPositiveIndex_complexPower
    (a b : ℝ) (hb : 0 < b)
    (s : ℂ)
    (k : PositiveIndex (spinHalfIndexEigenvalue a b false false)) :
    (spinHalfIndexEigenvalue a b false false k.val : ℂ)^(-s) =
      (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-s)) *
      (((originalEllipticQuadratic a b (k.val 0)
        (k.val 1) : ℝ) : ℂ)^(-s)) := by
  have hQ := originalScalarPositiveIndex_quadratic_pos a b hb k
  have hC : 0 ≤ 4*Real.pi^2/b^2 := by positivity
  rw [originalUntwistedSpinEigenvalue_eq_flat,
    originalEllipticEigenvalue_formula a b hb]
  rw [Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hC hQ.le]

/-- The original complex heat-defined scalar spectral zeta
equals the INDEPENDENT original Epstein complex Dirichlet
series throughout Re(s)>1, with exact b^-2 normalization. -/
theorem originalEllipticScalarZeta_eq_originalComplexEpstein
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-s)) *
        originalGeneralComplexEpstein a b s := by
  have hz := originalEllipticScalarZeta_eq_positiveDirichlet a b hb hs
  rw [hz]
  simp_rw [originalScalarPositiveIndex_complexPower a b hb s]
  rw [tsum_mul_left]
  unfold originalGeneralComplexEpstein
  rw [← (originalScalarPositiveIndexPairEquiv a b hb).tsum_eq
    (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
      (((originalEllipticQuadratic a b p.val.1 p.val.2 : ℝ) : ℂ)^(-s)))]
  rfl

/-- The completed AREA-ONE theta Mellin has the exact original
COMPLEX Epstein Gamma factor throughout the convergent half-plane,
stronger than the previously proved real-only identity. -/
theorem originalAreaOneCompletedMellin_eq_complexEpstein
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalAreaOneCompletedMellin a b hb s =
      (((Real.pi/b : ℝ) : ℂ)^(-s)) *
      Complex.Gamma s * originalGeneralComplexEpstein a b s := by
  let A : ℂ := (((4*Real.pi/b : ℝ) : ℂ)^(-s))
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ)^(-s))
  let Γ : ℂ := Complex.Gamma s
  let E : ℂ := originalGeneralComplexEpstein a b s
  let Λ : ℂ := originalAreaOneCompletedMellin a b hb s
  have hΓ : Γ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hA0 : ((4*Real.pi/b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hA : A ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr (Or.inl hA0)
  have hZ : A*Λ/Γ = (A*P)*E := by
    calc
      _ = originalEllipticScalarZeta a b hb s :=
        (originalScalarZeta_eq_areaOneCompleted a b hb hs).symm
      _ = (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-s))*E :=
        originalEllipticScalarZeta_eq_originalComplexEpstein a b hb hs
      _ = (A*P)*E := by
        rw [originalRawEigenvalueScale_cpow_factor b hb s]
  have hcancel : A*Λ = A*(P*Γ*E) := by
    calc
      A*Λ = (A*Λ/Γ)*Γ := by rw [div_mul_cancel₀ _ hΓ]
      _ = ((A*P)*E)*Γ := congrArg (fun x : ℂ => x*Γ) hZ
      _ = A*(P*Γ*E) := by ring
  exact mul_left_cancel₀ hA hcancel

end ArithCoh.Jorgenson.ForwardElliptic
