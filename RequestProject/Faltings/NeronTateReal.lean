import RequestProject.Faltings.ThetaHeight
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped Topology
open Filter

/-!
# Faltings 1984, §5: the Néron–Tate canonical height via Tate's limit

This file constructs the Néron–Tate canonical height **for real**: given a
Weil height satisfying the standard quasi-quadraticity bounds, Tate's
telescoping argument is carried out in full — the limit defining `ĥ` is
proved to exist, quadraticity `ĥ(nP) = n²ĥ(P)` is proved (not assumed),
and nonnegativity is proved from the Weil height being bounded below.

## The geometric input (precisely identified)

`WeilHeightData` packages exactly what the Weil height machine provides for
a symmetric ample line bundle `L` on an abelian variety (here `L = 𝒪(Θ)`):

* `dup_bound`: `|h(2P) − 4h(P)| ≤ C`, from `[2]^*L ≅ L^⊗4`;
* `cube_bound`: `|h(P+Q) + h(P−Q) − 2h(P) − 2h(Q)| ≤ C'`, from the theorem
  of the cube;
* `low_bound`: `h` bounded below, since `L` is ample.

These are the standard, well-understood consequences of the height machine.
Everything else — existence of the limit, the parallelogram law,
quadraticity, nonnegativity, and the approximation bound feeding the
`hThetaGrowth` hypothesis of `hodge_height_identity_of_rr_theta` — is proved.

## What this does not do

The comparison `hThetaDegree`, i.e. `χ(E + n•d) = metricConstant − [K:ℚ]·θ(n)`
identifying the determinant line bundle with `𝒪(−Θ)`, is the theta-divisor
geometry proper and remains a separate geometric input (see
`ThetaHeightData` in `RequestProject/Faltings/ThetaHeight.lean`).
`toThetaHeightData` below shows how the height side proved here plugs in.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.NeronTate

variable {A : Type*} [AddCommGroup A]

/-- The Weil-height input for Tate's construction.

`A` is the group of `K`-points of the Jacobian (kept abstract: Tate's
argument is group-theoretic plus analysis).  `h` is a Weil height for a
symmetric ample line bundle.  The three bounds are exactly what the Weil
height machine yields from `[2]^*L ≅ L^⊗4`, the theorem of the cube, and
ampleness. -/
structure WeilHeightData (A : Type*) [AddCommGroup A] where
  h : A → ℝ
  dupC : ℝ
  dupC_nonneg : 0 ≤ dupC
  dup_bound : ∀ P : A, |h (2 • P) - 4 * h P| ≤ dupC
  cubeC : ℝ
  cubeC_nonneg : 0 ≤ cubeC
  cube_bound : ∀ P Q : A,
    |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ cubeC
  lowB : ℝ
  low_bound : ∀ P : A, lowB ≤ h P

variable (W : WeilHeightData A)

/-- Tate's approximating sequence `aₙ = h(2ⁿP)/4ⁿ`. -/
def tateSeq (P : A) (n : ℕ) : ℝ := W.h ((2 ^ n : ℕ) • P) / (4 ^ n : ℝ)

/-- One-step estimate: the duplication bound gives
`|aₙ₊₁ − aₙ| ≤ C/4ⁿ⁺¹`. -/
theorem tateSeq_step (P : A) (n : ℕ) :
    |tateSeq W P (n + 1) - tateSeq W P n| ≤ W.dupC / (4 : ℝ) ^ (n + 1) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  have h4n1 : (4 : ℝ) ^ (n + 1) ≠ 0 := ne_of_gt h4pos
  have key : ((2 ^ (n + 1) : ℕ)) • P = 2 • ((2 ^ n : ℕ) • P) := by
    have h1 : ((2 ^ (n + 1) : ℕ)) = 2 ^ n + 2 ^ n := by ring
    rw [h1, add_nsmul, two_nsmul]
  have hdecomp : tateSeq W P (n + 1) - tateSeq W P n
      = (W.h (2 • (2 ^ n : ℕ) • P) - 4 * W.h ((2 ^ n : ℕ) • P))
        / (4 : ℝ) ^ (n + 1) := by
    simp only [tateSeq]
    rw [key]
    field_simp
    ring
  rw [hdecomp, abs_div, abs_of_pos h4pos,
    div_le_div_iff_of_pos_right h4pos]
  exact W.dup_bound _

/-- Finite geometric sum bound: `∑_{j<L} (1/4)^j ≤ 4/3`. -/
theorem geom_sum_quarter_le (L : ℕ) :
    ∑ j ∈ Finset.range L, ((1 / 4 : ℝ)) ^ j ≤ 4 / 3 := by
  have h := geom_sum_mul (1 / 4 : ℝ) L
  have hpos : (0 : ℝ) ≤ ((1 / 4 : ℝ)) ^ L := by positivity
  have hS : (∑ j ∈ Finset.range L, ((1 / 4 : ℝ)) ^ j) * (3 / 4)
      = 1 - (1 / 4 : ℝ) ^ L := by
    linear_combination -h
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  have h2 : (∑ j ∈ Finset.range L, ((1 / 4 : ℝ)) ^ j) * (3 / 4) ≤ 1 := by
    rw [hS]; linarith
  have h3 : (4 / 3 : ℝ) * (3 / 4) = 1 := by norm_num
  have h4 : (∑ j ∈ Finset.range L, ((1 / 4 : ℝ)) ^ j) ≤ 4 / 3 := by
    apply le_of_mul_le_mul_right _ h34
    rw [h3]
    exact h2
  exact h4

/-- `C/4ⁿ → 0`. -/
theorem tendsto_const_div_pow (C : ℝ) :
    Tendsto (fun n : ℕ => C / (4 : ℝ) ^ n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((1 / 4 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul := hpow.const_mul C
  rw [mul_zero] at hmul
  have heq : (fun n : ℕ => C / (4 : ℝ) ^ n)
      = (fun n : ℕ => C * ((1 / 4 : ℝ)) ^ n) := by
    funext n
    rw [div_eq_mul_inv]
    congr 1
    rw [one_div, inv_pow]
  rw [heq]
  exact hmul

/-- Telescoping identity: `aₘ − aₙ = ∑_{k∈[n,m)} (aₖ₊₁ − aₖ)`. -/
theorem tateSeq_telescope (P : A) (n m : ℕ) (hnm : n ≤ m) :
    tateSeq W P m - tateSeq W P n
      = ∑ k ∈ Finset.Ico n m, (tateSeq W P (k + 1) - tateSeq W P k) := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    rw [hn0]
    simp
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; simp
    · have hnm' : n ≤ m := by omega
      have ih' := ih hnm'
      rw [Finset.sum_Ico_succ_top hnm', ← ih']
      ring

/-- Tail estimate: `|aₘ − aₙ| ≤ C/(3·4ⁿ)` for `m ≥ n`. -/
theorem tateSeq_tail (P : A) (n m : ℕ) (hnm : n ≤ m) :
    |tateSeq W P m - tateSeq W P n| ≤ W.dupC / (3 * (4 : ℝ) ^ n) := by
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hIco : ∑ k ∈ Finset.Ico n m, W.dupC / (4 : ℝ) ^ (k + 1)
      = (W.dupC / (4 : ℝ) ^ (n + 1))
        * ∑ j ∈ Finset.range (m - n), ((1 / 4 : ℝ)) ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e1 : n + j + 1 = (n + 1) + j := by omega
    have h41 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
    rw [e1, pow_add, div_pow]
    simp only [one_pow]
    field_simp
  calc |tateSeq W P m - tateSeq W P n|
      = |∑ k ∈ Finset.Ico n m, (tateSeq W P (k + 1) - tateSeq W P k)| := by
        rw [tateSeq_telescope W P n m hnm]
    _ ≤ ∑ k ∈ Finset.Ico n m, |tateSeq W P (k + 1) - tateSeq W P k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico n m, W.dupC / (4 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum fun k _ => tateSeq_step W P k
    _ = (W.dupC / (4 : ℝ) ^ (n + 1))
          * ∑ j ∈ Finset.range (m - n), ((1 / 4 : ℝ)) ^ j := hIco
    _ ≤ (W.dupC / (4 : ℝ) ^ (n + 1)) * (4 / 3) := by
        apply mul_le_mul_of_nonneg_left (geom_sum_quarter_le (m - n))
        exact div_nonneg W.dupC_nonneg (by positivity)
    _ = W.dupC / (3 * (4 : ℝ) ^ n) := by
        have h4n' : (4 : ℝ) ^ n ≠ 0 := ne_of_gt h4n
        field_simp
        ring

/-- The Tate sequence is Cauchy (this is Tate's convergence argument). -/
theorem tateSeq_cauchy (P : A) : CauchySeq (tateSeq W P) := by
  have hbound_tendsto : Tendsto (fun N : ℕ => W.dupC / (3 * (4 : ℝ) ^ N))
      atTop (𝓝 0) := by
    have heq : (fun N : ℕ => W.dupC / (3 * (4 : ℝ) ^ N))
        = (fun N : ℕ => (W.dupC / 3) / (4 : ℝ) ^ N) := by
      funext N; rw [div_div]
    rw [heq]
    exact tendsto_const_div_pow (W.dupC / 3)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbound_tendsto) ε hε
  have hN' : W.dupC / (3 * (4 : ℝ) ^ N) < ε := by
    have h0 : (0 : ℝ) ≤ W.dupC / (3 * (4 : ℝ) ^ N) :=
      div_nonneg W.dupC_nonneg (by positivity)
    have h1 := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at h1
    exact h1
  have hmono : ∀ k : ℕ, N ≤ k →
      W.dupC / (3 * (4 : ℝ) ^ k) ≤ W.dupC / (3 * (4 : ℝ) ^ N) := by
    intro k hk
    have h1 : (0 : ℝ) < 3 * (4 : ℝ) ^ N := by positivity
    have h3 : (3 : ℝ) * (4 : ℝ) ^ N ≤ 3 * (4 : ℝ) ^ k := by
      have h4 : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith
    have h4 : (1 : ℝ) / (3 * (4 : ℝ) ^ k) ≤ 1 / (3 * (4 : ℝ) ^ N) :=
      one_div_le_one_div_of_le h1 h3
    calc W.dupC / (3 * (4 : ℝ) ^ k)
        = W.dupC * (1 / (3 * (4 : ℝ) ^ k)) := by ring
      _ ≤ W.dupC * (1 / (3 * (4 : ℝ) ^ N)) :=
          mul_le_mul_of_nonneg_left h4 W.dupC_nonneg
      _ = W.dupC / (3 * (4 : ℝ) ^ N) := by ring
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  by_cases hmn : m ≤ n
  · calc |tateSeq W P m - tateSeq W P n|
        = |tateSeq W P n - tateSeq W P m| := abs_sub_comm _ _
      _ ≤ W.dupC / (3 * (4 : ℝ) ^ m) := tateSeq_tail W P m n hmn
      _ ≤ W.dupC / (3 * (4 : ℝ) ^ N) := hmono m hm
      _ < ε := hN'
  · push_neg at hmn
    calc |tateSeq W P m - tateSeq W P n|
        ≤ W.dupC / (3 * (4 : ℝ) ^ n) := tateSeq_tail W P n m (by omega)
      _ ≤ W.dupC / (3 * (4 : ℝ) ^ N) := hmono n hn
      _ < ε := hN'

/-- The Néron–Tate canonical height: `ĥ(P) = limₙ h(2ⁿP)/4ⁿ`.
Tate's argument above shows the limit exists. -/
noncomputable def tateHeight (P : A) : ℝ := limUnder atTop (tateSeq W P)

/-- The Tate sequence converges to the canonical height. -/
theorem tateHeight_tendsto (P : A) :
    Tendsto (tateSeq W P) atTop (𝓝 (tateHeight W P)) :=
  (tateSeq_cauchy W P).tendsto_limUnder

/-- Doubling: `ĥ(2P) = 4ĥ(P)`. -/
theorem tateHeight_double (P : A) :
    tateHeight W (2 • P) = 4 * tateHeight W P := by
  have hshift : Tendsto (fun n => tateSeq W P (n + 1)) atTop
      (𝓝 (tateHeight W P)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tateHeight_tendsto W P)
  have hmul : Tendsto (fun n => 4 * tateSeq W P (n + 1)) atTop
      (𝓝 (4 * tateHeight W P)) :=
    hshift.const_mul 4
  have heq : (fun n => tateSeq W (2 • P) n)
      = (fun n => 4 * tateSeq W P (n + 1)) := by
    funext n
    have h1 : ((2 ^ n : ℕ)) • (2 • P) = ((2 ^ (n + 1) : ℕ)) • P := by
      have h2 : ((2 ^ (n + 1) : ℕ)) = 2 ^ n + 2 ^ n := by ring
      rw [h2, add_nsmul, two_nsmul, nsmul_add]
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    have h4n1 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    simp only [tateSeq, h1]
    field_simp
    ring
  have h1 := tateHeight_tendsto W (2 • P)
  have heq' : tateSeq W (2 • P) = (fun n => 4 * tateSeq W P (n + 1)) := heq
  rw [heq'] at h1
  exact tendsto_nhds_unique h1 hmul

/-- The parallelogram law holds exactly for `ĥ` (the `O(1)` error
from the theorem of the cube is killed by the limit). -/
theorem tateHeight_parallelogram (P Q : A) :
    tateHeight W (P + Q) + tateHeight W (P - Q)
      = 2 * tateHeight W P + 2 * tateHeight W Q := by
  have herr : ∀ n : ℕ,
      |tateSeq W (P + Q) n + tateSeq W (P - Q) n
        - 2 * tateSeq W P n - 2 * tateSeq W Q n|
        ≤ W.cubeC / (4 : ℝ) ^ n := by
    intro n
    have hPQ : ((2 ^ n : ℕ)) • (P + Q)
        = (2 ^ n : ℕ) • P + (2 ^ n : ℕ) • Q := smul_add _ _ _
    have hPQ' : ((2 ^ n : ℕ)) • (P - Q)
        = (2 ^ n : ℕ) • P - (2 ^ n : ℕ) • Q := smul_sub _ _ _
    have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have h4n : (4 : ℝ) ^ n ≠ 0 := ne_of_gt h4
    have hdecomp :
        tateSeq W (P + Q) n + tateSeq W (P - Q) n
          - 2 * tateSeq W P n - 2 * tateSeq W Q n
        = (W.h ((2 ^ n : ℕ) • P + (2 ^ n : ℕ) • Q)
            + W.h ((2 ^ n : ℕ) • P - (2 ^ n : ℕ) • Q)
            - 2 * W.h ((2 ^ n : ℕ) • P)
            - 2 * W.h ((2 ^ n : ℕ) • Q)) / (4 : ℝ) ^ n := by
      simp only [tateSeq, hPQ, hPQ']
      field_simp
    rw [hdecomp, abs_div, abs_of_pos h4,
      div_le_div_iff_of_pos_right h4]
    exact W.cube_bound _ _
  have hlim0 : Tendsto
      (fun n => tateSeq W (P + Q) n + tateSeq W (P - Q) n
        - 2 * tateSeq W P n - 2 * tateSeq W Q n)
      atTop (𝓝 0) := by
    have hpos : Tendsto (fun n : ℕ => W.cubeC / (4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_div_pow W.cubeC
    have hneg : Tendsto (fun n : ℕ => -(W.cubeC / (4 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using hpos.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hpos
      (fun n => (abs_le.mp (herr n)).1) (fun n => (abs_le.mp (herr n)).2)
  have hlim : Tendsto
      (fun n => tateSeq W (P + Q) n + tateSeq W (P - Q) n
        - 2 * tateSeq W P n - 2 * tateSeq W Q n)
      atTop (𝓝 (tateHeight W (P + Q) + tateHeight W (P - Q)
        - 2 * tateHeight W P - 2 * tateHeight W Q)) :=
    ((tateHeight_tendsto W (P + Q)).add
      (tateHeight_tendsto W (P - Q))).sub
      ((tateHeight_tendsto W P).const_mul 2) |>.sub
      ((tateHeight_tendsto W Q).const_mul 2)
  have heq := tendsto_nhds_unique hlim hlim0
  linarith

/-- `ĥ(0) = 0`. -/
theorem tateHeight_zero : tateHeight W 0 = 0 := by
  have h := tateHeight_parallelogram W 0 0
  simp only [add_zero, sub_zero] at h
  linarith

/-- `ĥ(−P) = ĥ(P)`. -/
theorem tateHeight_neg (P : A) :
    tateHeight W (-P) = tateHeight W P := by
  have h := tateHeight_parallelogram W 0 P
  have hz := tateHeight_zero W
  simp only [zero_add, zero_sub, hz] at h
  linarith

/-- Quadraticity on `ℕ`: `ĥ(nP) = n²ĥ(P)`, proved by strong induction
(even case via doubling, odd case via the parallelogram law). -/
theorem tateHeight_nsmul (P : A) (n : ℕ) :
    tateHeight W (n • P) = (n : ℝ) ^ 2 * tateHeight W P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [tateHeight_zero W]
    | 1 => simp
    | n + 2 =>
      rcases Nat.even_or_odd (n + 2) with hev | hod
      · obtain ⟨k, hk⟩ := hev
        have hkn : k < n + 2 := by omega
        have hdecomp : (n + 2) • P = 2 • (k • P) := by
          conv_lhs => rw [hk]
          rw [add_nsmul, ← two_nsmul]
        have hk2 : n + 2 = 2 * k := by omega
        have hnk : (n : ℝ) + 2 = 2 * (k : ℝ) := by exact_mod_cast hk2
        rw [hdecomp, tateHeight_double W, ih k hkn]
        push_cast
        rw [hnk]
        ring
      · obtain ⟨k, hk⟩ := hod
        have hk1 : k < n + 2 := by omega
        have hk2 : k + 1 < n + 2 := by omega
        have hpara := tateHeight_parallelogram W ((k + 1) • P) (k • P)
        have hsum : (k + 1) • P + k • P = (n + 2) • P := by
          rw [← add_nsmul]; congr 1; omega
        have hdiff : (k + 1) • P - k • P = P := by
          have h1 : ((k + 1 : ℕ)) • P = k • P + P := by
            rw [add_nsmul, one_nsmul]
          rw [h1, add_sub_cancel_left]
        rw [hsum, hdiff, ih (k + 1) hk2, ih k hk1] at hpara
        push_cast at hpara ⊢
        have hnk : (n : ℝ) + 2 = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        have hcoeff : (2 : ℝ) * ((k : ℝ) + 1) ^ 2 + 2 * (k : ℝ) ^ 2 - 1
            = ((n : ℝ) + 2) ^ 2 := by
          rw [hnk]; ring
        linear_combination hpara + tateHeight W P * hcoeff

/-- Quadraticity on `ℤ`: `ĥ(zP) = z²ĥ(P)`. -/
theorem tateHeight_zsmul (P : A) (z : ℤ) :
    tateHeight W (z • P) = (z : ℝ) ^ 2 * tateHeight W P := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [natCast_zsmul, tateHeight_nsmul W P n]
    push_cast
    ring
  · have h1 : ((-↑n : ℤ)) • P = -((n : ℕ) • P) := by
      rw [neg_smul, natCast_zsmul]
    rw [h1, tateHeight_neg W, tateHeight_nsmul W P n]
    push_cast
    ring

/-- Nonnegativity: `ĥ(P) ≥ 0`, since the Weil height is bounded below
and `lowB/4ⁿ → 0`. -/
theorem tateHeight_nonneg (P : A) : 0 ≤ tateHeight W P := by
  have h1 : Tendsto (fun n : ℕ => W.lowB / (4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_div_pow W.lowB
  have h2 : ∀ᶠ n : ℕ in atTop, W.lowB / (4 : ℝ) ^ n ≤ tateSeq W P n := by
    apply Eventually.of_forall
    intro n
    have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    rw [tateSeq, (div_le_div_iff_of_pos_right h4)]
    exact W.low_bound _
  exact le_of_tendsto_of_tendsto h1 (tateHeight_tendsto W P) h2

/-- Approximation: `|ĥ(P) − h(P)| ≤ C/3`.  In particular the naive
height is quadratically close to the canonical height, which is exactly
the `hThetaGrowth` shape. -/
theorem tateHeight_approx (P : A) :
    |tateHeight W P - W.h P| ≤ W.dupC / 3 := by
  have hmem : ∀ m : ℕ, |tateSeq W P m - tateSeq W P 0| ≤ W.dupC / 3 := by
    intro m
    have h := tateSeq_tail W P 0 m (Nat.zero_le m)
    simpa using h
  have h0 : tateSeq W P 0 = W.h P := by simp [tateSeq]
  have htend : Tendsto (fun m => |tateSeq W P m - tateSeq W P 0|) atTop
      (𝓝 |tateHeight W P - tateSeq W P 0|) :=
    ((tateHeight_tendsto W P).sub tendsto_const_nhds).abs
  have hle := le_of_tendsto_of_tendsto htend tendsto_const_nhds
    (Eventually.of_forall hmem)
  rwa [h0] at hle

/-- The theta-height package for the RR→Hodge chain, from Tate data.

`x : A` is the Abel–Jacobi image of the degree-zero divisor `d`, so
`thetaHeight n = h(n•x)` is the naive height along the ray and
`hNeron = ĥ(x)` is the canonical height.  Quadraticity
(`tateHeight_nsmul`) yields the `thetaGrowth` estimate, and
`tateHeight_nonneg` yields `heightNonneg`.

The remaining hypothesis `hThetaDegree`, i.e.
`χ(E + n•d) = metricConstant − [K:ℚ]·θ(n)`, is the determinant-line
versus `𝒪(−Θ)` comparison — the theta-divisor geometry proper, not
proved here. -/
noncomputable def toThetaHeightData {D : Type*} [AddCommGroup D]
    (x : A) (chi : D → ℝ) (degreeK : ℝ) (E d : D)
    (metricConstant : ℝ)
    (hThetaDegree : ∀ n : ℕ,
      chi (E + n • d) = metricConstant - degreeK * W.h (n • x)) :
    ArithCoh.Faltings.ThetaHeightData chi degreeK E d :=
  { thetaHeight := fun n => W.h (n • x)
    hNeron := tateHeight W x
    metricConstant := metricConstant
    growthConstant := W.dupC / 3
    heightNonneg := tateHeight_nonneg W x
    thetaDegree := hThetaDegree
    thetaGrowth := fun n => by
      have happ := tateHeight_approx W (n • x)
      rw [tateHeight_nsmul W x n] at happ
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle : W.dupC / 3 ≤ (W.dupC / 3) * ((n : ℝ) + 1) := by
        calc W.dupC / 3 = (W.dupC / 3) * 1 := by ring
          _ ≤ (W.dupC / 3) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_nonneg W.dupC_nonneg (by norm_num))
      calc |W.h (n • x) - (n : ℝ) ^ 2 * tateHeight W x|
          = |(n : ℝ) ^ 2 * tateHeight W x - W.h (n • x)| :=
            abs_sub_comm _ _
        _ ≤ W.dupC / 3 := happ
        _ ≤ (W.dupC / 3) * ((n : ℝ) + 1) := hle }

end ArithCoh.Faltings.NeronTate
