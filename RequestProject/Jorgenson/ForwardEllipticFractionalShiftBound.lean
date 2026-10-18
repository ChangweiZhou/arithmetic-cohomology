module

public import RequestProject.Jorgenson.ForwardKroneckerActualRowDomination
public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Shift-UNIFORM real spectral row estimate: fundamental fractional interval

The square-lattice unshifted integral comparison does not itself handle
the moving Fourier center -m*a. The essential elementary replacement
is a two-half-lattice sandwich, requiring NO derivative integration:

For an even, nonnegative, decreasing integrable kernel f on [0,infty),
and EVERY fractional shift 0<=theta<=1,

  2 * sum_(n>=1) f(n)
    <= sum_(n>=0) f(n+theta) + sum_(n>=0) f(n+1-theta)
    <= 2 * sum_(n>=0) f(n),

while ordinary integral comparison gives

  sum_(n>=1) f(n) <= int_0^infty f(x) dx
                  <= sum_(n>=0) f(n).

Subtracting twice the half-line integral yields the UNIFORM bound

  | S_theta - int_R f | <= 2*f(0).

We apply this to the ACTUAL real Epstein row
  f(x)=(r^2+x^2)^(-p), r>=1, p>1/2.

The shift bound is independent of theta, hence independent of
the horizontal real part of the elliptic modulus after integer
reindexing. That last reindexing of the actual two-sided Z-sum is
a separate dependency to discharge, as is continuity in p.
No assumed Kronecker constant, eta value, or free error field.
SOURCE-LEVEL CANDIDATE ONLY: no Lean compilation or CI.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker

/-- The TWO genuine positive half-lattices associated to a
fractional shift, with no factor 2 inserted into either half.
When theta=0 these give one origin term plus two positive tails. -/
def actualFractionalShiftedRow (r p θ : ℝ) : ℝ :=
  (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) +
  (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + (1 - θ)))

/-- The row kernel is decreasing in x on the positive half-line.
The center r is the ACTUAL transverse Fourier scale. -/
private theorem actualRow_halfAntitone (r p : ℝ)
    (hr : 1 ≤ r) (hp : 1 / 2 < p) :
    AntitoneOn (actualRealRowKernel r p) (Ici 0) :=
  actualRealRowKernel_antitone r p
    (lt_of_lt_of_le zero_lt_one hr) (by linarith)

/-- Each fractional shifted half-lattice is trapped between the
genuine nonshifted tail and full half-lattice. Importantly,
the bounds are independent of theta in [0,1]. -/
theorem actualFractionalShiftedHalf_sandwich
    (r p θ : ℝ) (hr : 1 ≤ r) (hp : 1 / 2 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + 1)) ≤
      (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) ∧
    (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) ≤
      (∑' n : ℕ, actualRealRowKernel r p (n : ℝ)) := by
  let f := actualRealRowKernel r p
  have ha : AntitoneOn f (Ici 0) := actualRow_halfAntitone r p hr hp
  have hf : Summable (fun n : ℕ => f (n : ℝ)) :=
    actualRealRowKernel_summable r p hr hp
  have ht : Summable (fun n : ℕ => f ((n : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hf
  have hright (n : ℕ) :
      f ((n : ℝ) + θ) ≤ f (n : ℝ) := by
    apply ha
    · exact Set.mem_Ici.mpr (Nat.cast_nonneg n)
    · exact Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ0)
    · linarith
  have hleft (n : ℕ) :
      f ((n : ℝ) + 1) ≤ f ((n : ℝ) + θ) := by
    apply ha
    · exact Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ0)
    · exact Set.mem_Ici.mpr (by positivity)
    · linarith
  have hs : Summable (fun n : ℕ => f ((n : ℝ) + θ)) :=
    Summable.of_nonneg_of_le
      (fun n => actualRealRowKernel_nonneg r p ((n : ℝ) + θ))
      hright hf
  constructor
  · exact Summable.tsum_le_tsum hleft ht hs
  · exact Summable.tsum_le_tsum hright hs hf

/-- For ANY theta in the fundamental interval, the entire
two-sided *fractionally indexed* row is uniformly close to its
literal continuum integral. The bound 2*f(0) is elementary and
does not depend on theta, nor on the phase m*a. -/
theorem actualFractionalShiftedRow_uniform_integral_bound
    (r p θ : ℝ) (hr : 1 ≤ r) (hp : 1 / 2 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |actualFractionalShiftedRow r p θ -
        2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)| ≤
      2 * (1 / r ^ 2) ^ p := by
  let f := actualRealRowKernel r p
  let T : ℝ := ∑' n : ℕ, f ((n : ℝ) + 1)
  let U : ℝ := ∑' n : ℕ, f (n : ℝ)
  let J : ℝ := ∫ x : ℝ in Ioi 0, f x
  let A : ℝ := ∑' n : ℕ, f ((n : ℝ) + θ)
  let B : ℝ := ∑' n : ℕ, f ((n : ℝ) + (1 - θ))
  have ha : AntitoneOn f (Ici 0) := actualRow_halfAntitone r p hr hp
  have hi : IntegrableOn f (Ioi 0) :=
    (actualRealRowKernel_integrable r p hr hp).integrableOn
  have hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x :=
    fun x hx => actualRealRowKernel_nonneg r p x
  have hs : Summable (fun n : ℕ => f (n : ℝ)) :=
    actualRealRowKernel_summable r p hr hp
  have hres := actualMonotoneRowResidual_bound f ha hi hn
  have hT' : (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) = T := by
    simp only [T, Nat.cast_add, Nat.cast_one]
  rw [hT'] at hres
  have hUT : U = f 0 + T := by
    simpa only [U, T, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      hs.tsum_eq_zero_add
  obtain ⟨hres1, hres2⟩ := abs_le.mp hres
  have hTJ : T ≤ J := by linarith
  have hJU : J ≤ U := by linarith
  obtain ⟨hTA,hAU⟩ :=
    actualFractionalShiftedHalf_sandwich r p θ hr hp hθ0 hθ1
  have hc0 : 0 ≤ 1-θ := by linarith
  have hc1 : 1-θ ≤ 1 := by linarith
  obtain ⟨hTB,hBU⟩ :=
    actualFractionalShiftedHalf_sandwich r p (1-θ)
      hr hp hc0 hc1
  change T ≤ A at hTA
  change A ≤ U at hAU
  change T ≤ B at hTB
  change B ≤ U at hBU
  have hbound : |(A+B)-2*J| ≤ 2*f 0 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hf0 : f 0 = (1 / r ^ 2) ^ p := by
    simp only [f, actualRealRowKernel]
    norm_num
  rw [hf0] at hbound
  exact hbound

/-- A uniform shifted Fourier row estimate with r^-3/2 decay
throughout p>=3/4. In particular the error is summable over
positive transverse Fourier modes whenever r=m*b >=1. -/
theorem actualFractionalShiftedRow_uniform_power_majorant
    (r p θ : ℝ) (hr : 1 ≤ r)
    (hp : (3 : ℝ) / 4 ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |actualFractionalShiftedRow r p θ -
        2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)| ≤
      2 / r ^ ((3 : ℝ) / 2) := by
  have hbasic := actualFractionalShiftedRow_uniform_integral_bound
    r p θ hr (by linarith) hθ0 hθ1
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr2 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
  have hq0 : 0 < 1 / r ^ 2 := by positivity
  have hq1 : 1 / r ^ 2 ≤ (1 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < r ^ 2)).mpr
    nlinarith
  have hpbound :
      (1 / r ^ 2) ^ p ≤ (1 / r ^ 2) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hp
  have hpow :
      (1 / r ^ 2) ^ ((3 : ℝ) / 4) =
        1 / r ^ ((3 : ℝ) / 2) := by
    calc
      (1 / r ^ 2) ^ ((3 : ℝ) / 4) =
          (r ^ 2) ^ (-((3 : ℝ) / 4)) := by
            rw [one_div, Real.rpow_neg_eq_inv_rpow]
      _ = (r ^ (2 : ℝ)) ^ (-((3 : ℝ) / 4)) := by
            rw [Real.rpow_two]
      _ = r ^ (-((3 : ℝ) / 2)) := by
            rw [← Real.rpow_mul hr0.le]
            congr 1
            ring
      _ = 1 / r ^ ((3 : ℝ) / 2) := by
            rw [Real.rpow_neg hr0.le, one_div]
  calc
    _ ≤ 2*(1/r^2)^p := hbasic
    _ ≤ 2*(1/r^2)^((3:ℝ)/4) :=
      mul_le_mul_of_nonneg_left hpbound (by norm_num)
    _ = 2/r^((3:ℝ)/2) := by rw [hpow]; ring

end ArithCoh.Jorgenson.ForwardElliptic
