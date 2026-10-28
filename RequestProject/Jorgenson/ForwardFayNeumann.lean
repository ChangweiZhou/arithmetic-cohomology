module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Fay sewing, analytic toolkit: Neumann series for summable kernels

The sewing equations of Fay's plumbing construction ([F2], ch. III) form an
infinite linear system `u = b + A u` on the Laurent coefficients of the glued
differential, whose kernel `A` has summable column bounds that are `O(|τ|)`.
This file solves such systems by the Neumann series, without any Banach-space
packaging:

* `neumannSol a b i = ∑' n, (Aⁿ b) i`;
* `neumannSol_eq`: `u i = b i + ∑' j, a i j * u j`;
* `neumannSol_bound`: `‖u i‖ ≤ B / (1 - q)` where `‖b i‖ ≤ B`, `‖a i j‖ ≤ w j`,
  `∑ w = q < 1`;
* `neumannSol_unique`: any bounded solution equals `neumannSol a b`.

It also contains small helpers used for the period estimates: sums over the
index set `Bool × ℕ` (two punctures, Laurent orders), the primitive of a power
series and its bound, and a squeeze lemma for `τ`-dependent sums.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Jorgenson.FaySewing

section Neumann

variable {J : Type*}

/-- The Neumann iterates `Aⁿ b`. -/
def neumannIter (a : J → J → ℂ) (b : J → ℂ) : ℕ → J → ℂ
  | 0 => b
  | n + 1 => fun i => ∑' j, a i j * neumannIter a b n j

/-- The Neumann-series solution of `u = b + A u`. -/
def neumannSol (a : J → J → ℂ) (b : J → ℂ) : J → ℂ := fun i => ∑' n, neumannIter a b n i

variable {a : J → J → ℂ} {b : J → ℂ} {w : J → ℝ} {B q : ℝ}

theorem neumannIter_bound (ha : ∀ i j, ‖a i j‖ ≤ w j) (hw0 : ∀ j, 0 ≤ w j) (hw : HasSum w q)
    (hB : ∀ i, ‖b i‖ ≤ B) : ∀ n i, ‖neumannIter a b n i‖ ≤ B * q ^ n := by
  intro n
  induction n with
  | zero => intro i; simpa [neumannIter] using hB i
  | succ n ih =>
    intro i
    simp only [neumannIter]
    have hB0 : 0 ≤ B * q ^ n := le_trans (norm_nonneg _) (ih i)
    refine (tsum_of_norm_bounded (g := fun j => w j * (B * q ^ n)) (hw.mul_right _)
      (fun j => ?_)).trans (le_of_eq (by ring))
    rw [norm_mul]
    exact mul_le_mul (ha i j) (ih j) (norm_nonneg _) (hw0 j)

theorem summable_neumannIter (ha : ∀ i j, ‖a i j‖ ≤ w j) (hw0 : ∀ j, 0 ≤ w j) (hw : HasSum w q)
    (hq : q < 1) (hB : ∀ i, ‖b i‖ ≤ B) (i : J) :
    Summable fun n => neumannIter a b n i := by
  have hq0 : 0 ≤ q := hw.nonneg hw0
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left B)
    (fun n => neumannIter_bound ha hw0 hw hB n i)

theorem neumannSol_bound (ha : ∀ i j, ‖a i j‖ ≤ w j) (hw0 : ∀ j, 0 ≤ w j) (hw : HasSum w q)
    (hq : q < 1) (hB : ∀ i, ‖b i‖ ≤ B) (i : J) :
    ‖neumannSol a b i‖ ≤ B / (1 - q) := by
  have hq0 : 0 ≤ q := hw.nonneg hw0
  have := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq).mul_left B)
    (fun n => neumannIter_bound ha hw0 hw hB n i)
  simpa [neumannSol, div_eq_mul_inv] using this

/-- The Neumann series solves `u = b + A u`. -/
theorem neumannSol_eq (ha : ∀ i j, ‖a i j‖ ≤ w j) (hw0 : ∀ j, 0 ≤ w j) (hw : HasSum w q)
    (hq : q < 1) (hB : ∀ i, ‖b i‖ ≤ B) (i : J) :
    neumannSol a b i = b i + ∑' j, a i j * neumannSol a b j := by
  have hq0 : 0 ≤ q := hw.nonneg hw0
  have hs := summable_neumannIter ha hw0 hw hq hB i
  rw [neumannSol, hs.tsum_eq_zero_add]
  congr 1
  simp only [neumannIter, neumannSol]
  have hprod : Summable (Function.uncurry fun (j : J) (n : ℕ) => a i j * neumannIter a b n j) := by
    refine Summable.of_norm_bounded (g := fun p : J × ℕ => w p.1 * (B * q ^ p.2))
      (Summable.mul_of_nonneg hw.summable ((summable_geometric_of_lt_one hq0 hq).mul_left B)
        (fun j => hw0 j) (fun n => le_trans (norm_nonneg _) (neumannIter_bound ha hw0 hw hB n i)))
      (fun p => ?_)
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul (ha i p.1) (neumannIter_bound ha hw0 hw hB p.2 p.1) (norm_nonneg _) (hw0 _)
  rw [hprod.tsum_comm]
  refine tsum_congr fun j => ?_
  exact tsum_mul_left

/-- Uniqueness: a bounded solution of `v = b + A v` is the Neumann solution. -/
theorem neumannSol_unique (ha : ∀ i j, ‖a i j‖ ≤ w j) (hw0 : ∀ j, 0 ≤ w j) (hw : HasSum w q)
    (hq : q < 1) (hB : ∀ i, ‖b i‖ ≤ B) {v : J → ℂ} {C : ℝ} (hC : ∀ j, ‖v j‖ ≤ C)
    (hv : ∀ i, v i = b i + ∑' j, a i j * v j) : v = neumannSol a b := by
  have hq0 : 0 ≤ q := hw.nonneg hw0
  set u := neumannSol a b
  have hu := neumannSol_bound ha hw0 hw hq hB
  have hsum : ∀ (d : J → ℂ) (D : ℝ), (∀ j, ‖d j‖ ≤ D) → ∀ i,
      Summable fun j => a i j * d j := fun d D hd i =>
    Summable.of_norm_bounded (hw.summable.mul_right D) fun j => by
      rw [norm_mul]; exact mul_le_mul (ha i j) (hd j) (norm_nonneg _) (hw0 j)
  -- the difference d = v - u satisfies d = A d
  set D := C + B / (1 - q)
  have hd : ∀ j, ‖v j - u j‖ ≤ D := fun j => (norm_sub_le _ _).trans (add_le_add (hC j) (hu j))
  have hdeq : ∀ i, v i - u i = ∑' j, a i j * (v j - u j) := by
    intro i
    rw [hv i, show u i = _ from neumannSol_eq ha hw0 hw hq hB i]
    simp only [mul_sub]
    rw [Summable.tsum_sub (hsum v C hC i) (hsum u _ hu i)]
    ring
  have key : ∀ n, ∀ j, ‖v j - u j‖ ≤ D * q ^ n := by
    intro n
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      intro i
      rw [hdeq i]
      have hD0 : 0 ≤ D * q ^ n := le_trans (norm_nonneg _) (ih i)
      refine (tsum_of_norm_bounded (g := fun j => w j * (D * q ^ n)) (hw.mul_right _)
        (fun j => ?_)).trans (le_of_eq (by ring))
      rw [norm_mul]
      exact mul_le_mul (ha i j) (ih j) (norm_nonneg _) (hw0 j)
  funext j
  have hlim : Tendsto (fun n => D * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul D
  have : ‖v j - u j‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => key n j)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end Neumann

section Helpers

/-- Sums over the two punctures and the Laurent orders. -/
theorem hasSum_boolProd {g : ℕ → ℝ} {s : ℝ} (hg : HasSum g s) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (fun p : Bool × ℕ => g p.2) (2 * s) := by
  have h := (hasSum_fintype (fun _ : Bool => (1 : ℝ))).mul hg
    (Summable.mul_of_nonneg (Summable.of_finite) hg.summable (fun _ => zero_le_one) hg0)
  simpa using h

/-- A geometric majorant on `Bool × ℕ`. -/
theorem hasSum_boolProd_geom {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    HasSum (fun p : Bool × ℕ => C * ρ ^ p.2) (2 * (C * (1 - ρ)⁻¹)) :=
  hasSum_boolProd ((hasSum_geometric_of_lt_one hρ0 hρ).mul_left C)
    (fun n => mul_nonneg hC (pow_nonneg hρ0 n))

/-- Squeeze for `τ`-dependent sums over `Bool × ℕ` with a geometric majorant
`C ε (ε Q)ⁿ`, `ε → 0`. -/
theorem tendsto_tsum_boolProd {α : Type*} {f : Filter α} {F : α → Bool × ℕ → ℂ} {ε : α → ℝ}
    (hε : Tendsto ε f (𝓝 0)) (hε0 : ∀ᶠ t in f, 0 ≤ ε t) {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (h : ∀ᶠ t in f, ∀ p, ‖F t p‖ ≤ C * ε t * (ε t * Q) ^ p.2) :
    Tendsto (fun t => ∑' p, F t p) f (𝓝 0) := by
  have hεQ : Tendsto (fun t => ε t * Q) f (𝓝 0) := by simpa using hε.mul_const Q
  have hsmall : ∀ᶠ t in f, ε t * Q < 1 / 2 := hεQ.eventually (gt_mem_nhds (by norm_num))
  have hb : Tendsto (fun t => 4 * C * ε t) f (𝓝 0) := by simpa using hε.const_mul (4 * C)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [h, hsmall, hε0] with t ht hs he
  have he' : 0 ≤ ε t * Q := mul_nonneg he hQ
  have hsum := hasSum_boolProd_geom (mul_nonneg hC he) he' (by linarith)
  refine (tsum_of_norm_bounded hsum ht).trans ?_
  have h1 : (1 - ε t * Q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have : C * ε t * (1 - ε t * Q)⁻¹ ≤ C * ε t * 2 :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hC he)
  linarith

/-- The primitive `∑ cₘ z^{m+1}/(m+1)` of the power series `∑ cₘ zᵐ`, vanishing at `0`. -/
def prim (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' m, c m * z ^ (m + 1) / (m + 1)

theorem norm_prim_term_le {c : ℕ → ℂ} {M K : ℝ} (hc : ∀ m, ‖c m‖ ≤ M * K ^ m) (z : ℂ) (m : ℕ) :
    ‖c m * z ^ (m + 1) / (m + 1)‖ ≤ M * ‖z‖ * (K * ‖z‖) ^ m := by
  have h1 : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
    have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
  rw [norm_div, norm_mul, norm_pow]
  have hz : 0 ≤ ‖z‖ ^ (m + 1) := by positivity
  calc ‖c m‖ * ‖z‖ ^ (m + 1) / ‖((m : ℂ) + 1)‖ ≤ ‖c m‖ * ‖z‖ ^ (m + 1) :=
        div_le_self (mul_nonneg (norm_nonneg _) hz) h1
    _ ≤ M * K ^ m * ‖z‖ ^ (m + 1) := mul_le_mul_of_nonneg_right (hc m) hz
    _ = M * ‖z‖ * (K * ‖z‖) ^ m := by ring

/-- Bound on the primitive inside the disc of convergence. -/
theorem norm_prim_le {c : ℕ → ℂ} {M K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ m, ‖c m‖ ≤ M * K ^ m) {z : ℂ} (hz : K * ‖z‖ < 1) :
    ‖prim c z‖ ≤ M * ‖z‖ * (1 - K * ‖z‖)⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hz).mul_left _)
    (norm_prim_term_le hc z)

/-- The primitive at the moving endpoint tends to `0`. -/
theorem tendsto_prim_zero {α : Type*} {f : Filter α} {c : ℕ → ℂ} {M K : ℝ} (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hc : ∀ m, ‖c m‖ ≤ M * K ^ m) {e : α → ℂ}
    (he : Tendsto (fun t => ‖e t‖) f (𝓝 0)) :
    Tendsto (fun t => prim c (e t)) f (𝓝 0) := by
  have hKe : Tendsto (fun t => K * ‖e t‖) f (𝓝 0) := by simpa using he.const_mul K
  have hsmall : ∀ᶠ t in f, K * ‖e t‖ < 1 / 2 := hKe.eventually (gt_mem_nhds (by norm_num))
  have hb : Tendsto (fun t => 2 * M * ‖e t‖) f (𝓝 0) := by simpa using he.const_mul (2 * M)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hsmall] with t ht
  refine (norm_prim_le hK hc (by linarith)).trans ?_
  have h1 : (1 - K * ‖e t‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hM (norm_nonneg (e t)))
  linarith

end Helpers

end ArithCoh.Jorgenson.FaySewing
