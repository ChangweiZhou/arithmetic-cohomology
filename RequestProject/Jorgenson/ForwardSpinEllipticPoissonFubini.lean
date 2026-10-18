module

public import RequestProject.Jorgenson.ForwardSpinEllipticPoissonAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# True Fubini majorants for both elliptic spin Poisson transforms

The ORIGINAL half-shifted differential spectrum produces the real heat
kernel on Z², with absolute summability already derived from coercivity.

After the first Poisson transform, the mixed sum over (m,l) is an
oscillatory Gaussian. Its modulus is bounded by the literal PRODUCT

  exp[-pi B(m+epsilon/2)^2] * exp[-pi l²/A],

where B=4*pi*t and A=4*pi*t/b². Each factor is an actual summable
integer Gaussian, so Mathlib's genuine product-series theorem
supplies absolute Fubini interchange.

After the second transform, the dual sum is bounded in norm by the
actual original direct-lattice Gaussian
  exp[-Q_dual(k,l)/(4t)],
whose absolute convergence and exponentially small nonzero tail
were independently constructed in ForwardSpinEllipticDualGaussian.

No artificial Fubini field or trace-asymptotic input is introduced.
The next producer applies the two actual shifted-modulated Gaussian
Poisson identities using these summability results.
No Lean compilation/CI.
-/

@[expose] public noncomputable section

open Complex
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def originalSpinPoissonKernel (a b t : ℝ)
    (ε δ : Bool) (m n : ℤ) : ℂ :=
  ((Real.exp (-t * spinHalfEigenvalue a b ε δ m n) : ℝ) : ℂ)

/-- The literal kernel after Poisson summation of only the SECOND
integer spectral coordinate n, including the original m-mode
Gaussian mass and exact Floquet phase. -/
def originalSpinPoissonMixedKernel (a b t : ℝ)
    (ε δ : Bool) (m l : ℤ) : ℂ :=
  ((Real.exp (-Real.pi * originalSpinPoissonB t *
        ((m : ℝ) + halfTwist ε) ^ 2) *
      Real.exp (-Real.pi * (l : ℝ)^2 /
        originalSpinPoissonA b t) : ℝ) : ℂ) *
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) *
        ((halfTwist δ : ℂ) -
          (a : ℂ) * ((m : ℂ) + (halfTwist ε : ℂ))))

/-- The TRUE final dual Gaussian and its actual theta-characteristic
phase. The unphased part was independently proved summable and
exponentially small away from the lattice origin. -/
def originalSpinPoissonDualKernel (a b t : ℝ)
    (ε δ : Bool) (k l : ℤ) : ℂ :=
  ((originalSpinDualGaussian a b t (![k,l]) : ℝ) : ℂ) *
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) * (halfTwist ε : ℂ) +
         (l : ℂ) * (halfTwist δ : ℂ)))

/-- Every exact elliptic spin character phase has unit complex norm.
This uses the fact that the phase is purely imaginary, rather than
assuming a separate bound on its modulus. -/
theorem originalSpinPhase_norm_one (v : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hzero :
      (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hzero,Real.exp_zero]

/-- The first-Poisson mixed kernel has EXACT positive real norm
equal to a product of TWO genuine summable Gaussian functions. -/
theorem originalSpinPoissonMixedKernel_norm
    (a b t : ℝ) (ε δ : Bool) (m l : ℤ) :
    ‖originalSpinPoissonMixedKernel a b t ε δ m l‖ =
      Real.exp (-Real.pi * originalSpinPoissonB t *
        ((m : ℝ) + halfTwist ε) ^ 2) *
      Real.exp (-Real.pi * (l : ℝ)^2 /
        originalSpinPoissonA b t) := by
  unfold originalSpinPoissonMixedKernel
  rw [norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le)]
  have hphase := originalSpinPhase_norm_one
    (l * (halfTwist δ - a * ((m : ℝ) + halfTwist ε)))
  have heq :
      2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) *
        ((halfTwist δ : ℂ) -
          (a : ℂ) * ((m : ℂ) + (halfTwist ε : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((l * (halfTwist δ - a * ((m : ℝ) +
          halfTwist ε)) : ℝ) : ℂ) := by push_cast; ring
  rw [heq,hphase,mul_one]

theorem originalSpinPoissonMixedKernel_summable
    (a b t : ℝ) (ε δ : Bool)
    (hb : 0 < b) (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ =>
      originalSpinPoissonMixedKernel a b t ε δ p.1 p.2) := by
  have hA : 0 < originalSpinPoissonA b t :=
    originalSpinPoissonA_pos b t hb ht
  have hB : 0 < originalSpinPoissonB t :=
    originalSpinPoissonB_pos t ht
  have hM : Summable (fun m : ℤ =>
      Real.exp (-Real.pi * originalSpinPoissonB t *
        ((m : ℝ) + halfTwist ε)^2)) := by
    simpa only [mul_comm,mul_left_comm,mul_assoc] using
      shiftedGaussian_summable (halfTwist ε)
        (originalSpinPoissonB t) hB
  have hL : Summable (fun l : ℤ =>
      Real.exp (-Real.pi * (l : ℝ)^2 /
        originalSpinPoissonA b t)) := by
    have hrec : 0 < 1 / originalSpinPoissonA b t :=
      one_div_pos.mpr hA
    convert shiftedGaussian_summable 0
      (1 / originalSpinPoissonA b t) hrec using 1
    ext l
    simp only [add_zero]
    congr 1
    ring
  have hmajor : Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * originalSpinPoissonB t *
        ((p.1 : ℝ) + halfTwist ε)^2) *
      Real.exp (-Real.pi * (p.2 : ℝ)^2 /
        originalSpinPoissonA b t)) :=
    summable_mul_of_summable_norm hM.norm hL.norm
  exact Summable.of_norm_bounded hmajor
    (fun p => le_of_eq
      (originalSpinPoissonMixedKernel_norm a b t ε δ p.1 p.2))

theorem originalSpinPoissonDualKernel_norm
    (a b t : ℝ) (ε δ : Bool) (k l : ℤ) :
    ‖originalSpinPoissonDualKernel a b t ε δ k l‖ =
      originalSpinDualGaussian a b t (![k,l]) := by
  unfold originalSpinPoissonDualKernel
  rw [norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by unfold originalSpinDualGaussian; exact (Real.exp_pos _).le)]
  have hphase := originalSpinPhase_norm_one
    ((k : ℝ)*halfTwist ε+(l : ℝ)*halfTwist δ)
  have heq :
      2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) * (halfTwist ε : ℂ) +
         (l : ℂ) * (halfTwist δ : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((((k : ℝ)*halfTwist ε +
           (l : ℝ)*halfTwist δ) : ℝ) : ℂ) := by push_cast; ring
  rw [heq,hphase,mul_one]

theorem originalSpinPoissonDualKernel_summable
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (ε δ : Bool) :
    Summable (fun p : ℤ × ℤ =>
      originalSpinPoissonDualKernel a b t ε δ p.1 p.2) := by
  have h := originalSpinDualGaussian_summable a b t hb ht
  have hh : Summable (fun p : ℤ × ℤ =>
      originalSpinDualGaussian a b t (![p.1,p.2])) := by
    exact h.comp_injective (finTwoArrowEquiv ℤ).symm.injective
  apply Summable.of_norm_bounded hh
  intro p
  exact le_of_eq (originalSpinPoissonDualKernel_norm
    a b t ε δ p.1 p.2)

end ArithCoh.Jorgenson.ForwardFlatTorus
