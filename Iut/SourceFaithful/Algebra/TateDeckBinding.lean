import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Order

/-!
# Part 1 (tate-deck-binding): kernels for the Tate isogeny diagram and its skeleton deck character

Diagram (multiplicative uniformizations, `q = p²`, `l = d·e`, `M = μ_d`):
* `a : E_p → E_q`, `u ↦ u²`;
* `b : E_q → E_q/M ≅ E_{q^d}`, `z ↦ z^d`;
* `c : E_{q^d} → E_q`, `t ↦ t^e` (`e = l/d`), so `c ∘ b = [l]`.

This file proves the lattice/group identities, the root-of-unity facts about `M`, the
skeleton slopes and winding degrees, and the full pullback of the universal skeleton cover of
`E_q` along the skeleton of `c` (all components, deck action, monodromy `l`, lift from `E_p`).
The algebraic-geometric identifications (Tate uniformization, `E_q/M ≅ E_{q^d}` over `K`,
special-fibre comparison) are derived in prose in `GateA_TateDeckBinding_Report.md`.
-/

noncomputable section

namespace GateAKernels.TateDeckBinding

/-! ## 1. Lattice compatibility of the three formulas (in `K̄^*`, any commutative group) -/

section Lattice

variable {G : Type*} [CommGroup G]

/-- `a` is well defined `G_m/p^ℤ → G_m/q^ℤ` with `q = p²`. -/
theorem a_lattice (p u : G) (n : ℤ) : (p ^ n * u) ^ 2 = (p ^ 2) ^ n * u ^ 2 := by
  rw [mul_pow, ← zpow_natCast (p ^ n), ← zpow_mul, ← zpow_natCast p 2, ← zpow_mul, mul_comm n]

/-- `b` is well defined `G_m/q^ℤ → G_m/(q^d)^ℤ`. -/
theorem b_lattice (q z : G) (d : ℕ) (n : ℤ) : (q ^ n * z) ^ d = (q ^ d) ^ n * z ^ d := by
  rw [mul_pow, ← zpow_natCast (q ^ n), ← zpow_mul, ← zpow_natCast q d, ← zpow_mul, mul_comm n]

/-- `c` is well defined `G_m/(q^d)^ℤ → G_m/q^ℤ`: the lattice element `(q^d)^n` goes to
`q^(l n)` with `l = d e`. -/
theorem c_lattice (q t : G) (d e : ℕ) (n : ℤ) :
    ((q ^ d) ^ n * t) ^ e = q ^ (((d * e : ℕ) : ℤ) * n) * t ^ e := by
  rw [mul_pow, ← zpow_natCast ((q ^ d) ^ n), ← zpow_natCast q d, ← zpow_mul, ← zpow_mul]
  congr 2
  push_cast; ring

/-- The composite `c ∘ b ∘ a` is `u ↦ u^(2l)`. -/
theorem composite_formula (u : G) (d e : ℕ) : ((u ^ 2) ^ d) ^ e = u ^ (2 * (d * e)) := by
  rw [← pow_mul, ← pow_mul]

/-- `c ∘ b = [l]`. -/
theorem cb_eq_mul_l (z : G) (d e : ℕ) : (z ^ d) ^ e = z ^ (d * e) := (pow_mul z d e).symm

/-- **Deck multiplier from the lattice formula**: the composite sends the `E_p` lattice
generator `p` to `p^(2l) = q^l`, i.e. one native lattice step is `l` original lattice steps. -/
theorem composite_lattice (p u : G) (l : ℕ) (n : ℤ) :
    (p ^ n * u) ^ (2 * l) = ((p ^ 2) ^ l) ^ n * u ^ (2 * l) := by
  rw [mul_pow, ← pow_mul, ← zpow_natCast (p ^ n), ← zpow_mul, ← zpow_natCast p (2 * l),
    ← zpow_mul]
  congr 2
  push_cast; ring

/-- Kernel of `b` modulo the target lattice: `z^d ∈ (q^d)^ℤ` iff `z q^{-n}` is a `d`-th root
of unity, i.e. `ker b = μ_d · q^ℤ / q^ℤ = M`. -/
theorem b_kernel (q z : G) (d : ℕ) (n : ℤ) :
    z ^ d = (q ^ d) ^ n ↔ (z * (q ^ n)⁻¹) ^ d = 1 := by
  rw [mul_pow, inv_pow, mul_inv_eq_one, ← zpow_natCast (q ^ n), ← zpow_natCast q d, ← zpow_mul,
    ← zpow_mul, mul_comm n]

end Lattice

/-- Kernel of `a`: `u² ∈ q^ℤ = (p²)^ℤ` iff `u = ± p^n`; so `ker a = {±1}` (unit-circle sheet only). -/
theorem a_kernel {F : Type*} [Field F] (p u : F) (n : ℤ) :
    u ^ 2 = (p ^ 2) ^ n ↔ u = p ^ n ∨ u = -p ^ n := by
  have : (p ^ 2) ^ n = (p ^ n) ^ 2 := by
    rw [← zpow_natCast p 2, ← zpow_mul, ← zpow_natCast (p ^ n), ← zpow_mul, mul_comm]
  rw [this]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-! ## 2. Root-of-unity classes and the marked unit `u_*` -/

section Normed

variable {F : Type*} [NormedField F]

theorem zpow_norm_eq_one {q : F} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {n : ℤ} (h : ‖q‖ ^ n = 1) :
    n = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have : 1 < ‖q‖ ^ n := one_lt_zpow_of_neg₀ hq0 hq1 hn
    linarith
  · have : ‖q‖ ^ n < 1 := zpow_lt_one₀ hq0 hq1 hn
    linarith

/-- A class of `E_q[l]` represented by `z` with `|z| = 1` is an honest `l`-th root of unity:
`z^l = q^n` forces `n = 0`. -/
theorem unit_class_is_root (q z : F) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz : ‖z‖ = 1) (l : ℕ)
    (n : ℤ) (h : z ^ l = q ^ n) : n = 0 ∧ z ^ l = 1 := by
  have h1 : ‖q‖ ^ n = 1 := by rw [← norm_zpow, ← h, norm_pow, hz, one_pow]
  have hn := zpow_norm_eq_one hq0 hq1 h1
  exact ⟨hn, by rw [h, hn, zpow_zero]⟩

/-- `μ_l ∩ q^ℤ = {1}`: distinct roots of unity give distinct classes in `E_q`. -/
theorem roots_inject (q z w : F) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (n : ℤ) (h : z = q ^ n * w) : n = 0 ∧ z = w := by
  have hq : q ≠ 0 := norm_pos_iff.mp hq0
  have h1 : ‖q‖ ^ n = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_zpow, hz, hw, mul_one] at this
    exact this.symm
  have hn := zpow_norm_eq_one hq0 hq1 h1
  exact ⟨hn, by rw [h, hn, zpow_zero, one_mul]⟩

/-- **Marked point condition**: for `|u_*| = 1`, `u_*^(2l) ∉ q^ℤ` iff `u_*^(2l) ≠ 1`. -/
theorem marked_condition (q u : F) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hu : ‖u‖ = 1) (l : ℕ) :
    (∃ n : ℤ, u ^ (2 * l) = q ^ n) ↔ u ^ (2 * l) = 1 := by
  constructor
  · rintro ⟨n, hn⟩; exact (unit_class_is_root q u hq0 hq1 hu _ n hn).2
  · intro h; exact ⟨0, by rw [h, zpow_zero]⟩

/-- All images `u_*^k` of the marked unit have skeleton coordinate `v = 0` (norm one). -/
theorem marked_images_norm (u : F) (hu : ‖u‖ = 1) (k : ℕ) : ‖u ^ k‖ = 1 := by
  rw [norm_pow, hu, one_pow]

end Normed

/-! ## 3. The rational subgroup `M`: cyclic, `M = μ_d`, `d ∣ l` (no assumption `d = l`) -/

theorem subgroup_eq_rootsOfUnity {F : Type*} [Field F] (M : Subgroup Fˣ) [Finite M] (l : ℕ)
    (hM : ∀ z ∈ M, z ^ l = 1) :
    Nat.card M ∣ l ∧ M = rootsOfUnity (Nat.card M) F := by
  haveI : NeZero (Nat.card M) := ⟨Nat.card_pos.ne'⟩
  haveI : IsCyclic M := subgroup_units_cyclic M
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := M)
  have hord : orderOf g = Nat.card M := orderOf_eq_card_of_forall_mem_zpowers hg
  refine ⟨?_, ?_⟩
  · rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    simpa using hM g g.2
  · have hle : M ≤ rootsOfUnity (Nat.card M) F := by
      intro z hz
      rw [mem_rootsOfUnity]
      have := pow_card_eq_one' (G := M) (x := ⟨z, hz⟩)
      exact congrArg Subtype.val this
    apply Subgroup.eq_of_le_of_card_ge hle
    exact card_rootsOfUnity F (Nat.card M)

/-! ## 4. Skeleton slopes, circumference ratios and winding degrees -/

section Skeleton

/-- Winding degree of the circle map `ℝ/(A ℤ) → ℝ/(B ℤ)` lifted by `s ↦ λ s`. -/
noncomputable def windingDeg (slope A B : ℝ) : ℝ := slope * A / B

/-- Lattice compatibility: the lift `s ↦ λ s` descends iff `λ A ∈ B ℤ`; then translation by
`k A` upstairs becomes translation by `k n B` downstairs, `n` the winding degree. -/
theorem descends_of_winding (slope A B : ℝ) (n : ℤ) (h : slope * A = n * B) (s : ℝ) (k : ℤ) :
    slope * (s + k * A) = slope * s + (n * k : ℤ) * B := by
  push_cast; linear_combination (k : ℝ) * h

variable (P : ℝ) (hP : 0 < P) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
include hP

/-- `a`: slope `2`, circumferences `v(p) = P → v(q) = 2P`, winding degree `1`. -/
theorem winding_a : windingDeg 2 P (2 * P) = 1 := by
  unfold windingDeg; field_simp

include hd in
/-- `b`: slope `d`, circumferences `2P → d·2P`, winding degree `1` (independent of `d`). -/
theorem winding_b : windingDeg d (2 * P) (d * (2 * P)) = 1 := by
  unfold windingDeg
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

include hd in
/-- `c`: slope `e = l/d`, circumferences `d·2P → 2P`, winding degree `l = d e`. -/
theorem winding_c : windingDeg e (d * (2 * P)) (2 * P) = (d * e : ℕ) := by
  unfold windingDeg; push_cast; field_simp

include hd in
/-- `b ∘ a`: slope `2d`, circumferences `P → d·2P`, winding degree `1`. -/
theorem winding_ba : windingDeg (2 * d) P (d * (2 * P)) = 1 := by
  unfold windingDeg
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- `c ∘ b ∘ a`: slope `2l`, circumferences `P → 2P`, winding degree `l`. -/
theorem winding_cba : windingDeg (2 * (d * e : ℕ)) P (2 * P) = (d * e : ℕ) := by
  unfold windingDeg; field_simp

omit hP in
/-- Reversing one orientation flips the sign of the winding degree. -/
theorem winding_neg (slope A B : ℝ) : windingDeg (-slope) A B = -windingDeg slope A B := by
  unfold windingDeg; ring

end Skeleton

/-! ## 5. The entire pullback of the universal cover `π : ℝ → ℝ/(Qℤ)` along the skeleton of `c`

`Q = v(q) > 0`.  The skeleton of `c` is the circle map `ℝ/(dQℤ) → ℝ/(Qℤ)` lifted by `s ↦ e s`.
The pullback of `π` along the composite `ℝ → ℝ/(dQℤ) → ℝ/(Qℤ)` is
`P̃ = {(s, x) | x ≡ e s mod Q}`; the pullback over the source circle itself is
`P̃ / ⟨srcDeck⟩`, `srcDeck (s, x) = (s + dQ, x)`.  The original deck generator is
`tau (s, x) = (s, x + Q)`. -/

section Pullback

variable (Q : ℝ) (d e : ℕ)

/-- The pullback space over the universal cover of the source circle. -/
def pullbackSet : Set (ℝ × ℝ) := {p | ∃ n : ℤ, p.2 = e * p.1 + n * Q}

/-- The sheet `n`: the graph `x = e s + n Q`. -/
def sheet (n : ℤ) : Set (ℝ × ℝ) := {p | p.2 = e * p.1 + n * Q}

/-- Original deck generator. -/
def tau (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + Q)

/-- Deck generator of the source circle `ℝ/(dQℤ)` (one turn of the `E_{q^d}` skeleton). -/
def srcDeck (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + d * Q, p.2)

theorem pullbackSet_eq_iUnion : pullbackSet Q e = ⋃ n : ℤ, sheet Q e n := by
  ext p; simp [pullbackSet, sheet]

theorem sheet_label_unique (hQ : Q ≠ 0) {n m : ℤ} {p : ℝ × ℝ} (hn : p ∈ sheet Q e n)
    (hm : p ∈ sheet Q e m) : n = m := by
  simp only [sheet, Set.mem_setOf_eq] at hn hm
  have : (n : ℝ) * Q = m * Q := by linarith
  exact_mod_cast mul_right_cancel₀ hQ this

theorem sheet_isConnected (n : ℤ) : IsConnected (sheet Q e n) := by
  have : sheet Q e n = Set.range (fun s : ℝ => (s, e * s + n * Q)) := by
    ext p
    simp only [sheet, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro h; exact ⟨p.1, Prod.ext rfl h.symm⟩
    · rintro ⟨s, rfl⟩; rfl
  rw [this]
  exact isConnected_range (by fun_prop)

/-- **Connected components of `P̃` are exactly the sheets.** -/
theorem connectedComponentIn_eq_sheet (hQ : 0 < Q) (n : ℤ) {p : ℝ × ℝ} (hp : p ∈ sheet Q e n) :
    connectedComponentIn (pullbackSet Q e) p = sheet Q e n := by
  have hsub : sheet Q e n ⊆ pullbackSet Q e := fun x hx => ⟨n, hx⟩
  apply le_antisymm
  · let g : ℝ × ℝ → ℝ := fun x => (x.2 - e * x.1) / Q
    have hg : Continuous g := by fun_prop
    have hgm : ∀ m : ℤ, ∀ x ∈ sheet Q e m, g x = m := by
      intro m x hx
      simp only [sheet, Set.mem_setOf_eq] at hx
      simp only [g, hx]; field_simp; ring
    let u := g ⁻¹' Set.Ioo ((n : ℝ) - 1 / 2) (n + 1 / 2)
    let v := g ⁻¹' {t : ℝ | 1 / 2 < |t - n|}
    have hu : IsOpen u := isOpen_Ioo.preimage hg
    have hv : IsOpen v := (isOpen_lt continuous_const (by fun_prop)).preimage hg
    have huv : Disjoint u v := by
      rw [Set.disjoint_left]
      intro x hxu hxv
      simp only [u, v, Set.mem_preimage, Set.mem_Ioo, Set.mem_setOf_eq] at hxu hxv
      rw [lt_abs] at hxv
      rcases hxv with h | h <;> linarith [hxu.1, hxu.2]
    have hcover : pullbackSet Q e ⊆ u ∪ v := by
      rintro x ⟨m, hm⟩
      have hgx := hgm m x hm
      by_cases hmn : m = n
      · left
        simp only [u, Set.mem_preimage, hgx, hmn, Set.mem_Ioo]
        constructor <;> linarith
      · right
        simp only [v, Set.mem_preimage, hgx, Set.mem_setOf_eq]
        have : (1 : ℝ) ≤ |(m : ℝ) - n| := by
          rw [← Int.cast_sub, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
        linarith
    have hcu : connectedComponentIn (pullbackSet Q e) p ⊆ u := by
      apply IsPreconnected.subset_left_of_subset_union hu hv huv
        ((connectedComponentIn_subset _ _).trans hcover)
      · refine ⟨p, mem_connectedComponentIn (hsub hp), ?_⟩
        simp only [u, Set.mem_preimage, hgm n p hp, Set.mem_Ioo]
        constructor <;> linarith
      · exact isPreconnected_connectedComponentIn
    intro x hx
    obtain ⟨m, hm⟩ := connectedComponentIn_subset _ _ hx
    have hxu := hcu hx
    simp only [u, Set.mem_preimage, hgm m x hm, Set.mem_Ioo] at hxu
    have : m = n := by
      have h1 : (m : ℝ) < n + 1 := by linarith [hxu.2]
      have h2 : (n : ℝ) < m + 1 := by linarith [hxu.1]
      have : m < n + 1 := by exact_mod_cast h1
      have : n < m + 1 := by exact_mod_cast h2
      omega
    rw [← this]; exact hm
  · exact (sheet_isConnected Q e n).isPreconnected.subset_connectedComponentIn hp hsub

/-- The original deck generator moves sheet `n` to sheet `n + 1`. -/
theorem tau_sheet {n : ℤ} {p : ℝ × ℝ} (hp : p ∈ sheet Q e n) : tau Q p ∈ sheet Q e (n + 1) := by
  simp only [sheet, tau, Set.mem_setOf_eq] at *
  rw [hp]; push_cast; ring

/-- `tau^k` adds `k Q` to the fibre coordinate. -/
theorem tau_iterate (k : ℕ) (p : ℝ × ℝ) : (tau Q)^[k] p = (p.1, p.2 + k * Q) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [tau, Prod.mk.injEq, true_and]
    push_cast; ring

/-- One turn of the source circle moves sheet `n` to sheet `n - l`, `l = d e`. -/
theorem srcDeck_sheet {n : ℤ} {p : ℝ × ℝ} (hp : p ∈ sheet Q e n) :
    srcDeck Q d p ∈ sheet Q e (n - (d * e : ℕ)) := by
  simp only [sheet, srcDeck, Set.mem_setOf_eq] at *
  rw [hp]; push_cast; ring

/-- Component label of the pullback over the source circle: sheet index modulo `l`. -/
def compLabel (n : ℤ) : ZMod (d * e) := n

theorem compLabel_srcDeck (n : ℤ) : compLabel d e (n - (d * e : ℕ)) = compLabel d e n := by
  simp only [compLabel, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]

theorem compLabel_tau (n : ℤ) : compLabel d e (n + 1) = compLabel d e n + 1 := by
  simp [compLabel]

/-- **Components = `ℤ/lℤ`**: two sheets lie in the same component of the pullback over the
source circle (i.e. differ by a power of `srcDeck`) iff their labels agree mod `l`. -/
theorem same_component_iff (n m : ℤ) :
    (∃ k : ℤ, m = n - k * (d * e : ℕ)) ↔ compLabel d e n = compLabel d e m := by
  simp only [compLabel]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨-k, by ring⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by linarith⟩

/-- **Stabilizer of a component in the original deck `ℤ` is `lℤ`**: `tau^k` preserves the
component of sheet `n` iff `l ∣ k`. -/
theorem tau_pow_stabilizes_iff (n k : ℤ) :
    compLabel d e (n + k) = compLabel d e n ↔ ((d * e : ℕ) : ℤ) ∣ k := by
  simp only [compLabel]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨-j, by linarith⟩
  · rintro ⟨j, hj⟩; exact ⟨-j, by linarith⟩

/-- The deck group acts transitively on the `l` components. -/
theorem tau_transitive (n m : ℤ) : compLabel d e (n + (m - n)) = compLabel d e m := by
  rw [add_sub_cancel]

/-- **Monodromy**: the lift of the source loop `s : 0 → dQ` starting at the marked lift
`(0, 0)` (sheet `0`) is `t ↦ (t dQ, t lQ)`; it ends at `srcDeck (tau^l (0,0))`, i.e. the
monodromy of the generator of `π₁(source circle)` is `tau^l`. -/
theorem monodromy_endpoint :
    (fun t : ℝ => (t * (d * Q), e * (t * (d * Q)))) 1 =
      srcDeck Q d ((tau Q)^[d * e] (0, 0)) ∧
    ∀ t : ℝ, (t * (d * Q), e * (t * (d * Q))) ∈ sheet Q e 0 := by
  refine ⟨?_, fun t => by simp [sheet]⟩
  rw [tau_iterate]
  simp only [srcDeck, one_mul, zero_add, Prod.mk.injEq]
  push_cast
  refine ⟨trivial, ?_⟩
  ring

/-- The fibre of `P̃` over the source base point `s = 0` is `{(0, nQ)}`, and `(0, nQ)` lies in
sheet `n`; the marked lift `n = 0` selects the component with label `0`. -/
theorem fibre_over_base (n : ℤ) : ((0 : ℝ), (n : ℝ) * Q) ∈ sheet Q e n := by
  simp [sheet]

end Pullback

/-! ## 6. The lift from the universal skeleton cover of `E_p` through `b ∘ a`

`v(p) = P`, `Q = 2P`.  The lift is `σ ↦ (2d σ, 2l σ)`. -/

section LiftFromEp

variable (P : ℝ) (d e : ℕ)

/-- The lift lands in sheet `0` (the marked component): `e · (2dσ) = 2lσ`. -/
theorem lift_mem_sheet0 (σ : ℝ) :
    ((2 * d * σ : ℝ), (2 * (d * e : ℕ) * σ : ℝ)) ∈ sheet (2 * P) e 0 := by
  simp only [sheet, Set.mem_setOf_eq]; push_cast; ring

/-- **One turn of the native source circle (`σ ↦ σ + v(p)`) is `srcDeck ∘ tau^l`**: one turn
of the `E_{q^d}` circle and original deck translation by `l` (by `l·v(q)`). -/
theorem lift_turn (σ : ℝ) :
    ((2 * d * (σ + P) : ℝ), (2 * (d * e : ℕ) * (σ + P) : ℝ)) =
      srcDeck (2 * P) d ((tau (2 * P))^[d * e] (2 * d * σ, 2 * (d * e : ℕ) * σ)) := by
  rw [tau_iterate]
  simp only [srcDeck, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- Normalized character on the selected component: the native generator maps to `l` times
the original generator (slope `2l` times circumference `P`, divided by `Q = 2P`). -/
theorem native_character :
    (2 * (d * e : ℕ) : ℝ) * P = (d * e : ℕ) * (2 * P) := by ring

end LiftFromEp

end GateAKernels.TateDeckBinding
