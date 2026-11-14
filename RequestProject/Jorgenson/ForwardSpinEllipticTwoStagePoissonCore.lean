module

public import RequestProject.Jorgenson.ForwardSpinEllipticPoissonFubiniCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# True arbitrary-τ spin heat trace: TWO actual Poisson transforms

This is the original geometric Fourier spectrum of the flat elliptic
spin line, with half-shifts epsilon/2, delta/2. Its heat trace was
independently constructed as a positive real Z² tsum.

No transformed value is input. We compute it by

  1. Apply the ACTUAL Mathlib Gaussian-Poisson theorem to n, at
     A=4*pi*t/b² and shift delta/2-a*(m+epsilon/2).
  2. Prove absolute convergence of the resulting complex (m,l)
     double sum from TWO genuine real Gaussian factors.
  3. Apply the same actual translated/modulated Poisson theorem
     to m, at B=4*pi*t with Floquet frequency -a*l.
  4. Use the exact metric-dual Gram identity and spin character
     to identify every term of the resulting (k,l) series.
  5. Multiply its Gaussian Jacobians: A^-1/2 B^-1/2=b/(4*pi*t).

The full original-object transformation is

   Heat_(epsilon,delta)(t)
      = b/(4*pi*t) * sum_(k,l∈Z²)
           exp(-[(k+a*l)^2+(b*l)^2]/(4*t))
           * (-1)^(epsilon*k+delta*l).

The equality is expressed in C since Poisson temporarily uses
unit-modulus complex phases. The original heat trace remains real.

This does NOT assert an eta determinant or a Quillen isometry.
No Lean/Lake compilation or CI; source-level proof candidate.
-/

@[expose] public noncomputable section

open Complex
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

private def spinM (ε : Bool) (m : ℤ) : ℝ :=
  (m : ℝ) + halfTwist ε

private def spinU (a : ℝ) (ε δ : Bool) (m : ℤ) : ℝ :=
  halfTwist δ - a * spinM ε m

private def spinFirstGaussianFactor (t : ℝ) (ε : Bool) (m : ℤ) : ℂ :=
  ((Real.exp (-Real.pi * originalSpinPoissonB t * spinM ε m ^ 2) : ℝ) : ℂ)

private def spinSecondGaussianFactor (b t : ℝ) (l : ℤ) : ℂ :=
  ((Real.exp (-Real.pi * (l : ℝ)^2 / originalSpinPoissonA b t) : ℝ) : ℂ)

/-- The ACTUAL original heat eigenvalue exponent is exactly the
Gaussian to which the first one-dimensional Poisson formula applies. -/
private theorem spinOriginalKernel_as_shiftedGaussian
    (a b t : ℝ) (hb : 0 < b) (ε δ : Bool) (m n : ℤ) :
    originalSpinPoissonKernel a b t ε δ m n =
      spinFirstGaussianFactor t ε m *
        shiftedModulatedGaussian
          (originalSpinPoissonA b t) (spinU a ε δ m) 0 n := by
  have hquad := spinOriginalHeatExponent_eq_PoissonQuadratic
    a b t hb ε δ m n
  unfold originalSpinPoissonKernel spinFirstGaussianFactor
    shiftedModulatedGaussian spinU spinM
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,add_zero,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  rw [neg_mul,hquad,← originalSpinPoissonA_mul_bsq b t hb]
  push_cast
  ring

private theorem spinMixedKernel_as_shiftedFourier
    (a b t : ℝ) (ε δ : Bool) (m l : ℤ) :
    originalSpinPoissonMixedKernel a b t ε δ m l =
      spinFirstGaussianFactor t ε m *
        shiftedModulatedFourierGaussian
          (originalSpinPoissonA b t) (spinU a ε δ m) 0 l := by
  unfold originalSpinPoissonMixedKernel
    shiftedModulatedFourierGaussian
    spinFirstGaussianFactor spinU spinM
  simp only [Complex.ofReal_zero,sub_zero,Complex.ofReal_mul,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The genuine original n-row, for each actual m Fourier mode,
has a Poisson expansion with no assumed theta identity. -/
theorem originalSpinPoisson_firstRow
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) (m : ℤ) :
    (∑' n : ℤ, originalSpinPoissonKernel a b t ε δ m n) =
      (1 / ((originalSpinPoissonA b t : ℂ)^((1/2 : ℝ) : ℂ))) *
        (∑' l : ℤ, originalSpinPoissonMixedKernel a b t ε δ m l) := by
  have hA := originalSpinPoissonA_pos b t hb ht
  calc
    (∑' n : ℤ, originalSpinPoissonKernel a b t ε δ m n) =
        spinFirstGaussianFactor t ε m *
          (∑' n : ℤ, shiftedModulatedGaussian
            (originalSpinPoissonA b t) (spinU a ε δ m) 0 n) := by
      simp_rw [spinOriginalKernel_as_shiftedGaussian a b t hb ε δ m]
      rw [tsum_mul_left]
    _ = spinFirstGaussianFactor t ε m *
        ((1 / ((originalSpinPoissonA b t : ℂ)^((1/2 : ℝ) : ℂ))) *
         (∑' l : ℤ, shiftedModulatedFourierGaussian
           (originalSpinPoissonA b t) (spinU a ε δ m) 0 l)) := by
      rw [shiftedModulatedGaussian_poisson _ _ _ hA]
    _ = (1 / ((originalSpinPoissonA b t : ℂ)^((1/2 : ℝ) : ℂ))) *
        (∑' l : ℤ, originalSpinPoissonMixedKernel a b t ε δ m l) := by
      simp_rw [spinMixedKernel_as_shiftedFourier a b t ε δ m]
      rw [tsum_mul_left]
      ring

private def spinSecondStagePrefactor (a b t : ℝ)
    (δ : Bool) (l : ℤ) : ℂ :=
  spinSecondGaussianFactor b t l *
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) *
        (halfTwist δ : ℂ))

/-- The mixed original kernel is precisely a shifted and
MODULATED Gaussian in m, with parameter v=-a*l. The off-diagonal
period a is not discarded. -/
private theorem spinMixedKernel_as_modulatedGaussian
    (a b t : ℝ) (ε δ : Bool) (m l : ℤ) :
    originalSpinPoissonMixedKernel a b t ε δ m l =
      spinSecondStagePrefactor a b t δ l *
        shiftedModulatedGaussian (originalSpinPoissonB t)
          (halfTwist ε) (-a * (l : ℝ)) m := by
  unfold originalSpinPoissonMixedKernel
    spinSecondStagePrefactor spinSecondGaussianFactor
    shiftedModulatedGaussian
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Fourier coefficients after the second Poisson transform
are IDENTICALLY those of the original metric dual heat kernel,
with the actual epsilon/delta spin holonomy. -/
private theorem spinDualKernel_as_secondFourier
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) (k l : ℤ) :
    originalSpinPoissonDualKernel a b t ε δ k l =
      spinSecondStagePrefactor a b t δ l *
        shiftedModulatedFourierGaussian (originalSpinPoissonB t)
          (halfTwist ε) (-a * (l : ℝ)) k := by
  have hexp := spinDualPoissonExponent_eq_originalMetric
    a b t hb ht k l
  unfold originalSpinPoissonDualKernel originalSpinDualGaussian
    spinSecondStagePrefactor spinSecondGaussianFactor
    shiftedModulatedFourierGaussian
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  rw [neg_div,← hexp]
  push_cast
  ring

/-- ACTUAL original m-frequency second transform, with all the
nonreal m/l coupling from Re(tau) retained. -/
theorem originalSpinPoisson_secondRow
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) (l : ℤ) :
    (∑' m : ℤ, originalSpinPoissonMixedKernel a b t ε δ m l) =
      (1 / ((originalSpinPoissonB t : ℂ)^((1/2 : ℝ) : ℂ))) *
        (∑' k : ℤ, originalSpinPoissonDualKernel a b t ε δ k l) := by
  have hB := originalSpinPoissonB_pos t ht
  calc
    (∑' m : ℤ, originalSpinPoissonMixedKernel a b t ε δ m l) =
        spinSecondStagePrefactor a b t δ l *
        (∑' m : ℤ, shiftedModulatedGaussian
          (originalSpinPoissonB t) (halfTwist ε)
            (-a * (l : ℝ)) m) := by
      simp_rw [spinMixedKernel_as_modulatedGaussian a b t ε δ]
      rw [tsum_mul_left]
    _ = spinSecondStagePrefactor a b t δ l *
        ((1 / ((originalSpinPoissonB t : ℂ)^((1/2 : ℝ) : ℂ))) *
          (∑' k : ℤ, shiftedModulatedFourierGaussian
            (originalSpinPoissonB t) (halfTwist ε)
              (-a * (l : ℝ)) k)) := by
      rw [shiftedModulatedGaussian_poisson _ _ _ hB]
    _ = (1 / ((originalSpinPoissonB t : ℂ)^((1/2 : ℝ) : ℂ))) *
        (∑' k : ℤ, originalSpinPoissonDualKernel a b t ε δ k l) := by
      simp_rw [spinDualKernel_as_secondFourier a b t hb ht ε δ]
      rw [tsum_mul_left]
      ring

/-- Original complex-quotient half-spin heat trace is the actual
double Z² sum of the independently differentiated eigenfunctions.
No geometric heat trace is installed as a field. -/
theorem spinHalfHeat_eq_complexDoubleSum
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) :
    ((spinHalfFourierHeat a b ε δ t : ℝ) : ℂ) =
      ∑' m : ℤ, ∑' n : ℤ,
        originalSpinPoissonKernel a b t ε δ m n := by
  have hreal := spinHalfFourierHeat_summable a b t hb.ne' ht ε δ
  have hcomplex : Summable (fun k : Fin 2 → ℤ =>
      ((Real.exp (-t * spinHalfIndexEigenvalue a b ε δ k) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr hreal
  have hprod : Summable (fun p : ℤ × ℤ =>
      originalSpinPoissonKernel a b t ε δ p.1 p.2) := by
    have h := hcomplex.comp_injective
      ((finTwoArrowEquiv ℤ).symm.injective)
    simpa only [originalSpinPoissonKernel,spinHalfIndexEigenvalue,
      finTwoArrowEquiv_symm_apply] using h
  calc
    ((spinHalfFourierHeat a b ε δ t : ℝ) : ℂ) =
        ∑' k : Fin 2 → ℤ,
          ((Real.exp (-t * spinHalfIndexEigenvalue a b ε δ k) : ℝ) : ℂ) := by
      unfold spinHalfFourierHeat
      exact Complex.ofReal_tsum _
    _ = ∑' p : ℤ × ℤ,
        originalSpinPoissonKernel a b t ε δ p.1 p.2 := by
      exact (finTwoArrowEquiv ℤ).tsum_eq
        (fun p : ℤ × ℤ =>
          originalSpinPoissonKernel a b t ε δ p.1 p.2)
    _ = ∑' m : ℤ, ∑' n : ℤ,
        originalSpinPoissonKernel a b t ε δ m n :=
      hprod.tsum_prod

/-- THE original arbitrary complex elliptic half-spin Poisson heat
identity. This is deduced through TWO genuine Gaussian Poisson
applications and independently proved absolute Fubini majorants.

The result contains no unexplained 2*pi factor, free spin character,
or assumed theta transformation. -/
theorem spinHalfFourierHeat_twoStagePoisson
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) :
    ((spinHalfFourierHeat a b ε δ t : ℝ) : ℂ) =
      ((b/(4*Real.pi*t) : ℝ) : ℂ) *
        (∑' p : ℤ × ℤ,
          originalSpinPoissonDualKernel a b t ε δ p.1 p.2) := by
  have hMixed :=
    originalSpinPoissonMixedKernel_summable a b t ε δ hb ht
  have hDual :=
    originalSpinPoissonDualKernel_summable a b t hb ht ε δ
  calc
    ((spinHalfFourierHeat a b ε δ t : ℝ) : ℂ) =
        ∑' m : ℤ, ∑' n : ℤ,
          originalSpinPoissonKernel a b t ε δ m n :=
      spinHalfHeat_eq_complexDoubleSum a b t hb ht ε δ
    _ = ∑' m : ℤ,
        (1 / ((originalSpinPoissonA b t : ℂ)^((1/2 : ℝ) : ℂ))) *
          (∑' l : ℤ, originalSpinPoissonMixedKernel a b t ε δ m l) := by
      apply tsum_congr
      intro m
      exact originalSpinPoisson_firstRow a b t hb ht ε δ m
    _ = (1 / ((originalSpinPoissonA b t : ℂ)^((1/2 : ℝ) : ℂ))) *
        (∑' l : ℤ, ∑' m : ℤ,
          originalSpinPoissonMixedKernel a b t ε δ m l) := by
      rw [tsum_mul_left]
      congr 1
      exact hMixed.tsum_comm.symm
    _ = (1 / ((originalSpinPoissonA b t : ℂ)^((1/2 : ℝ) : ℂ))) *
        (∑' l : ℤ,
          (1 / ((originalSpinPoissonB t : ℂ)^((1/2 : ℝ) : ℂ))) *
            (∑' k : ℤ,
              originalSpinPoissonDualKernel a b t ε δ k l)) := by
      congr 1
      apply tsum_congr
      intro l
      exact originalSpinPoisson_secondRow a b t hb ht ε δ l
    _ = ((b/(4*Real.pi*t) : ℝ) : ℂ) *
        (∑' p : ℤ × ℤ,
          originalSpinPoissonDualKernel a b t ε δ p.1 p.2) := by
      rw [tsum_mul_left,← mul_assoc,
        spinPoissonJacobian_complex_eq_area b t hb ht]
      congr 1
      have hswap :
          (∑' l : ℤ, ∑' k : ℤ,
            originalSpinPoissonDualKernel a b t ε δ k l) =
          ∑' k : ℤ, ∑' l : ℤ,
            originalSpinPoissonDualKernel a b t ε δ k l :=
        Summable.tsum_comm
          (f := fun k l : ℤ =>
            originalSpinPoissonDualKernel a b t ε δ k l) hDual
      have hprod :
          (∑' p : ℤ × ℤ,
            originalSpinPoissonDualKernel a b t ε δ p.1 p.2) =
          ∑' k : ℤ, ∑' l : ℤ,
            originalSpinPoissonDualKernel a b t ε δ k l :=
        Summable.tsum_prod
          (f := fun p : ℤ × ℤ =>
            originalSpinPoissonDualKernel a b t ε δ p.1 p.2) hDual
      exact hswap.trans hprod.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
