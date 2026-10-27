module

public import Mathlib
public import RequestProject.TateDeckBinding

/-!
# Gate A residual round 2, Part 1: original cover / graph comparison (checked kernels)

Kernel namespace `GateAKernels.Round2.Cover`.  The lattice and kernel formulas for `a, b, c`
(`a_lattice`, `b_lattice`, `c_lattice`, `composite_formula`, `a_kernel`, `b_kernel`,
`marked_condition`) are reused from `GateAKernels.TateDeckBinding` and not repeated.

## 1. The finite étale cover `B / R` (kernel of `b ∘ a`)
* `ba_formula` : `b ∘ a` is `u ↦ u^(2d)`; `ba_kernel` : `u^(2d) ∈ (q^d)^ℤ` iff `u p0^(-n)` is a
  `2d`-th root of unity (`q = p0²`), i.e. `ker(b∘a) = μ_(2d) · p0^ℤ / p0^ℤ`.
* `marked_fibre_sheet0` : for `‖u_*‖ = 1`, every point `ξ u_*` of the marked fibre (`ξ ∈ μ_(2d)`)
  has norm `1`, i.e. lies over the vertex `0` of sheet `0`.

## 2. Value-group condition and minimal base extension
* `vertex_integral_iff` : the refined vertices `j·e/n` (`e = v(p0)`) are all integral iff `n ∣ e`.
* `ramification_suffices` : after a base extension of ramification `n / gcd(n, e)` they are.
For `c` alone `n = ℓ/d`; for `b` and `b∘a` the tower needs `n = ℓ` and `n = 2ℓ`.

## 3. The ENTIRE pullback of the ORIGINAL chain cover along `c`
In refined indices all of `a, b, c` are the identity on vertex indices; periods are
`2ℓ` (source) and `2` (the original two-component model).  The pullback of the original
universal chain `ℤ → ℤ/2` along `ℤ/2ℓ → ℤ/2`:
* vertices `{(a, n) ∈ ℤ/2ℓ × ℤ | n ≡ a (mod 2)}` (`InPB`), edges `(a,n) — (a+1,n+1)`;
* `kappa` : the component invariant `n - a ∈ ℤ/2ℓ`, always even (`kappa_even`);
* `connected_iff` : two vertices are connected iff they have the same `kappa`;
* `deck_kappa` : the original deck generator `T : n ↦ n+2` (the `q`-shift) adds `2`;
* `deck_transitive`, `deck_stabilizer_iff` : `T` permutes the `ℓ` components transitively;
  `T^k` stabilizes a component iff `ℓ ∣ k`;
* `evenEquiv` : the components are in bijection with `ℤ/ℓ` (so there are exactly `ℓ`);
* `component_equiv_chain` : each component maps bijectively onto the original bi-infinite chain `ℤ`
  (no identification with a finite cyclic model);
* `sheet0` : the marked vertex `(0,0)` lies on the component `kappa = 0`.
-/

@[expose] public section

namespace GateAKernels.Round2.Cover

/-! ## 1. Kernel of `b ∘ a` -/

theorem ba_formula {G : Type*} [CommGroup G] (u : G) (d : ℕ) : (u ^ 2) ^ d = u ^ (2 * d) :=
  (pow_mul u 2 d).symm

/-- `ker(b∘a)`: `u^(2d) = (q^d)^n` with `q = p0²` iff `(u p0^(-n))^(2d) = 1`. -/
theorem ba_kernel {G : Type*} [CommGroup G] (p0 u : G) (d : ℕ) (n : ℤ) :
    u ^ (2 * d) = ((p0 ^ 2) ^ d) ^ n ↔ (u * (p0 ^ n)⁻¹) ^ (2 * d) = 1 := by
  rw [mul_pow, inv_pow, mul_inv_eq_one, ← pow_mul, ← zpow_natCast (p0 ^ n), ← zpow_natCast p0,
    ← zpow_mul, ← zpow_mul, mul_comm n]

/-- The marked fibre `μ_(2d) · u_*` lies over vertex `0` (norm one). -/
theorem marked_fibre_sheet0 {F : Type*} [NormedField F] (u ξ : F) (hu : ‖u‖ = 1) (d : ℕ)
    (hd : 0 < d) (hξ : ξ ^ (2 * d) = 1) : ‖ξ * u‖ = 1 := by
  have h : ‖ξ‖ ^ (2 * d) = 1 := by rw [← norm_pow, hξ, norm_one]
  have hξn : ‖ξ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (by omega)).mp h
  rw [norm_mul, hξn, hu, one_mul]

/-! ## 2. Value-group condition -/

/-- The refined vertex valuations `j·e/n` are all integers iff `n ∣ e`. -/
theorem vertex_integral_iff (n e : ℤ) : (∀ j : ℤ, n ∣ j * e) ↔ n ∣ e := by
  constructor
  · intro h; simpa using h 1
  · intro h j; exact Dvd.dvd.mul_left h j

/-- A base extension of ramification index `n / gcd(n,e)` makes them integral. -/
theorem ramification_suffices (n e : ℕ) : n ∣ e * (n / Nat.gcd n e) := by
  rcases Nat.eq_zero_or_pos (Nat.gcd n e) with h0 | hpos
  · rw [Nat.gcd_eq_zero_iff] at h0
    obtain ⟨rfl, rfl⟩ := h0
    simp
  · obtain ⟨k, hk⟩ := Nat.gcd_dvd_right n e
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left n e
    generalize Nat.gcd n e = g at hk hm hpos ⊢
    subst hk hm
    rw [Nat.mul_div_cancel_left _ hpos]
    exact ⟨k, by ring⟩

/-! ## 3. Pullback of the original chain cover along `c` -/

variable (ℓ : ℕ)

theorem two_dvd_two_mul : 2 ∣ 2 * ℓ := dvd_mul_right 2 ℓ

/-- The reduction `ℤ/2ℓ → ℤ/2` (the refined source graph onto the original two-component graph). -/
abbrev red : ZMod (2 * ℓ) →+* ZMod 2 := ZMod.castHom (two_dvd_two_mul ℓ) (ZMod 2)

/-- Vertices of the pullback: `(a, n)` with `c(a) = π(n)` in the original two-component graph. -/
def InPB (p : ZMod (2 * ℓ) × ℤ) : Prop := red ℓ p.1 = (p.2 : ZMod 2)

/-- Edges of the pullback: `(a, n) — (a+1, n+1)`. -/
def Adj (p q : ZMod (2 * ℓ) × ℤ) : Prop := q = (p.1 + 1, p.2 + 1)

/-- The component invariant `n - a ∈ ℤ/2ℓ`. -/
def kappa (p : ZMod (2 * ℓ) × ℤ) : ZMod (2 * ℓ) := (p.2 : ZMod (2 * ℓ)) - p.1

/-- The original deck transformation `T^k : n ↦ n + 2k` (the `q^k`-shift on the original chain). -/
def deck (k : ℤ) (p : ZMod (2 * ℓ) × ℤ) : ZMod (2 * ℓ) × ℤ := (p.1, p.2 + 2 * k)

/-- Possible component labels: the even classes (kernel of `ℤ/2ℓ → ℤ/2`). -/
def Evens : Type := {x : ZMod (2 * ℓ) // red ℓ x = 0}

variable {ℓ}

theorem kappa_adj {p q : ZMod (2 * ℓ) × ℤ} (h : Adj ℓ p q) : kappa ℓ q = kappa ℓ p := by
  rw [h]; simp only [kappa]; push_cast; ring

theorem inPB_adj {p q : ZMod (2 * ℓ) × ℤ} (h : Adj ℓ p q) (hp : InPB ℓ p) : InPB ℓ q := by
  rw [h]; unfold InPB at *; simp only [map_add, map_one, hp]; push_cast; ring

/-- `kappa` takes even values on the pullback. -/
theorem kappa_even {p : ZMod (2 * ℓ) × ℤ} (hp : InPB ℓ p) : red ℓ (kappa ℓ p) = 0 := by
  unfold kappa; unfold InPB at hp
  rw [map_sub, hp, map_intCast, sub_self]

theorem adj_path (p : ZMod (2 * ℓ) × ℤ) (k : ℤ) :
    Relation.EqvGen (Adj ℓ) p (p.1 + k, p.2 + k) := by
  induction k using Int.induction_on with
  | zero => simpa using Relation.EqvGen.refl p
  | succ k ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
    simp only [Adj]; push_cast; ext <;> simp [add_assoc]
  | pred k ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_))
    simp only [Adj]; push_cast; ext <;> simp <;> ring

/-- **Components**: two vertices are connected iff they have the same `kappa`. -/
theorem connected_iff (p q : ZMod (2 * ℓ) × ℤ) :
    Relation.EqvGen (Adj ℓ) p q ↔ kappa ℓ p = kappa ℓ q := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact (kappa_adj hxy).symm
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    have hq : q = (p.1 + ((q.2 - p.2 : ℤ) : ZMod (2 * ℓ)), p.2 + (q.2 - p.2)) := by
      unfold kappa at h
      ext
      · simp only; push_cast; linear_combination h
      · simp
    rw [hq]
    exact adj_path p (q.2 - p.2)

theorem inPB_deck {p : ZMod (2 * ℓ) × ℤ} (hp : InPB ℓ p) (k : ℤ) : InPB ℓ (deck ℓ k p) := by
  unfold InPB deck at *
  simp only [hp]; push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]; ring

theorem deck_kappa (p : ZMod (2 * ℓ) × ℤ) (k : ℤ) :
    kappa ℓ (deck ℓ k p) = kappa ℓ p + 2 * k := by
  simp only [kappa, deck]; push_cast; ring

/-- **Stabilizer**: `T^k` preserves a component iff `ℓ ∣ k` (the stabilizer is `q^(ℓℤ)`). -/
theorem deck_stabilizer_iff (p : ZMod (2 * ℓ) × ℤ) (k : ℤ) :
    Relation.EqvGen (Adj ℓ) p (deck ℓ k p) ↔ (ℓ : ℤ) ∣ k := by
  rw [connected_iff, deck_kappa, eq_comm, add_eq_left]
  rw [show (2 : ZMod (2 * ℓ)) * (k : ZMod (2 * ℓ)) = ((2 * k : ℤ) : ZMod (2 * ℓ)) by push_cast; ring,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact Int.mul_dvd_mul_iff_left (by norm_num)

theorem even_val [NeZero ℓ] {x : ZMod (2 * ℓ)} (hx : red ℓ x = 0) : 2 ∣ x.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hx
  exact (ZMod.natCast_eq_zero_iff _ _).mp hx

/-- **Transitivity**: the original deck group permutes the components transitively. -/
theorem deck_transitive [NeZero ℓ] {p q : ZMod (2 * ℓ) × ℤ} (hp : InPB ℓ p) (hq : InPB ℓ q) :
    ∃ k : ℤ, Relation.EqvGen (Adj ℓ) (deck ℓ k p) q := by
  have h : red ℓ (kappa ℓ q - kappa ℓ p) = 0 := by rw [map_sub, kappa_even hp, kappa_even hq,
    sub_self]
  obtain ⟨j, hj⟩ := even_val h
  refine ⟨j, ?_⟩
  rw [connected_iff, deck_kappa]
  have : ((kappa ℓ q - kappa ℓ p).val : ZMod (2 * ℓ)) = kappa ℓ q - kappa ℓ p :=
    ZMod.natCast_zmod_val _
  rw [hj] at this
  push_cast at this ⊢
  rw [this]; ring

/-- **Exactly `ℓ` components**: the even classes of `ℤ/2ℓ` are in bijection with `ℤ/ℓ`. -/
def evenEquiv [NeZero ℓ] : Evens ℓ ≃ ZMod ℓ where
  toFun x := ((x.1.val / 2 : ℕ) : ZMod ℓ)
  invFun j := ⟨((2 * j.val : ℕ) : ZMod (2 * ℓ)), by
    rw [map_natCast]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    simp only
    have h2 := even_val hx
    have hlt : x.val / 2 < ℓ := by
      have := ZMod.val_lt x; omega
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' h2, ZMod.natCast_zmod_val]
  right_inv j := by
    simp only
    have hlt : 2 * j.val < 2 * ℓ := by have := ZMod.val_lt j; omega
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (by norm_num),
      ZMod.natCast_zmod_val]

/-- **Each component is a bi-infinite chain**: it maps bijectively onto the original chain `ℤ`. -/
def component_equiv_chain (κ0 : Evens ℓ) :
    {p : ZMod (2 * ℓ) × ℤ // InPB ℓ p ∧ kappa ℓ p = κ0.1} ≃ ℤ where
  toFun p := p.1.2
  invFun n := ⟨((n : ZMod (2 * ℓ)) - κ0.1, n), by
    refine ⟨?_, ?_⟩
    · unfold InPB; simp only [map_sub, map_intCast, κ0.2, sub_zero]
    · simp [kappa]⟩
  left_inv p := by
    obtain ⟨⟨a, n⟩, hp, hk⟩ := p
    apply Subtype.ext
    simp only [kappa] at hk ⊢
    ext
    · simp only; rw [← hk]; ring
    · rfl
  right_inv n := rfl

/-- **Sheet 0**: the marked vertex `(0,0)` lies in the pullback on the component `kappa = 0`. -/
theorem sheet0 : InPB ℓ (0, 0) ∧ kappa ℓ (0, 0) = 0 := by
  simp [InPB, kappa]

end GateAKernels.Round2.Cover
