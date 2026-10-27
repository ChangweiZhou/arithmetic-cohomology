module

public import Mathlib

/-!
# Gate A, Q0: the finite-by-`ℤ` group kernel

Self-contained group theory used in the Q0 derivation (`GateA_Q0_FiniteInfiniteFactorization.md`).

Setting: a group `Γ` with a surjective character `χ : Γ →* Multiplicative ℤ` (the normalized graph
character), finite kernel `Q = χ.ker`, and an element `t` with `χ t = ofAdd 1` (a lift of the graph
generator). We prove:

* `exists_conj_period`: some `m > 0` has `t ^ m` commuting with every element of `Q`;
* `pow_central`: if `t ^ m` commutes with `Q` then it is central in `Γ`;
* `lattice_inf_ker`: `zpowers (t ^ m) ⊓ Q = ⊥`;
* `lattice_injective`: `k ↦ (t ^ m) ^ k` is injective (`Λ` is infinite cyclic);
* `lattice_index`: `(zpowers (t ^ m)).index = m * Nat.card Q`;
* `lattice_mono`: if `m ∣ m'` then `zpowers (t ^ m') ≤ zpowers (t ^ m)` (refinement along levels);



These are generic helpers only: they do not construct any cover, scheme, or `EtaleCode`.
-/

@[expose] public section

namespace GateAKernels.Q0

open Subgroup

variable {Γ : Type*} [Group Γ] (χ : Γ →* Multiplicative ℤ)

/-- Every element is a kernel element times a power of a lift `t` of the generator. -/
theorem mul_zpow_neg_mem_ker {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) (g : Γ) :
    g * t ^ (-(Multiplicative.toAdd (χ g))) ∈ χ.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_zpow, ht]
  apply Multiplicative.toAdd.injective
  simp

/-- `χ (t ^ k) = ofAdd k`. -/
theorem map_zpow_lift {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) (k : ℤ) :
    χ (t ^ k) = Multiplicative.ofAdd k := by
  rw [map_zpow, ht]
  apply Multiplicative.toAdd.injective
  simp

/-- Conjugation by `t` restricted to the (normal) kernel, as a permutation. -/
def conjPerm (t : Γ) : Equiv.Perm χ.ker where
  toFun q := ⟨t * q * t⁻¹, (MonoidHom.normal_ker χ).conj_mem _ q.2 t⟩
  invFun q := ⟨t⁻¹ * q * t, by
    simpa using (MonoidHom.normal_ker χ).conj_mem _ q.2 t⁻¹⟩
  left_inv q := by ext; simp [mul_assoc]
  right_inv q := by ext; simp [mul_assoc]

theorem conjPerm_pow_apply (t : Γ) (n : ℕ) (q : χ.ker) :
    (((conjPerm χ t) ^ n) q : Γ) = t ^ n * q * (t ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change t * (((conjPerm χ t) ^ n) q : Γ) * t⁻¹ = _
    rw [ih, pow_succ', mul_inv_rev]
    group

/-- **Existence of a conjugation period.** If the kernel is finite, some positive power of `t`
centralizes it. (Any multiple of the order of conjugation-by-`t` on `Q` works.) -/
theorem exists_conj_period [Finite χ.ker] (t : Γ) :
    ∃ m : ℕ, 0 < m ∧ ∀ q ∈ χ.ker, t ^ m * q = q * t ^ m := by
  refine ⟨orderOf (conjPerm χ t), (isOfFinOrder_of_finite _).orderOf_pos, fun q hq => ?_⟩
  have h := conjPerm_pow_apply χ t (orderOf (conjPerm χ t)) ⟨q, hq⟩
  rw [pow_orderOf_eq_one] at h
  simp only [Equiv.Perm.coe_one, id_eq] at h
  rw [eq_mul_inv_iff_mul_eq] at h
  exact h.symm

/-- Centralizing the kernel is preserved by passing to multiples. -/
theorem conj_period_mul {t : Γ} {m : ℕ} (hm : ∀ q ∈ χ.ker, t ^ m * q = q * t ^ m) (n : ℕ) :
    ∀ q ∈ χ.ker, t ^ (m * n) * q = q * t ^ (m * n) := by
  intro q hq
  rw [pow_mul]
  exact ((Commute.pow_left (show Commute (t ^ m) q from hm q hq) n))

/-- **Centrality.** If `t ^ m` centralizes the kernel, it is central in `Γ`. -/
theorem pow_central {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) {m : ℕ}
    (hm : ∀ q ∈ χ.ker, t ^ m * q = q * t ^ m) (g : Γ) : t ^ m * g = g * t ^ m := by
  set k := Multiplicative.toAdd (χ g)
  have hq := mul_zpow_neg_mem_ker χ ht g
  have hg : g = (g * t ^ (-k)) * t ^ k := by group
  have h1 : Commute (t ^ m) (g * t ^ (-k)) := hm _ hq
  have h2 : Commute (t ^ m) (t ^ k) := by
    rw [← zpow_natCast]; exact Commute.zpow_zpow_self t _ _
  have : Commute (t ^ m) g := by rw [hg]; exact h1.mul_right h2
  exact this

/-- The lattice `Λ = ⟨t ^ m⟩` meets the kernel trivially. -/
theorem lattice_inf_ker {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) {m : ℕ} (hm0 : 0 < m) :
    zpowers (t ^ m) ⊓ χ.ker = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨k, rfl⟩, hx⟩
  change χ ((t ^ m) ^ k) = 1 at hx
  change (t ^ m) ^ k ∈ (⊥ : Subgroup Γ)
  rw [← zpow_natCast, ← zpow_mul, map_zpow_lift χ ht] at hx
  have : k = 0 ∨ m = 0 := by simpa using congrArg Multiplicative.toAdd hx
  have hk : k = 0 := by
    rcases this with h | h
    · exact h
    · omega
  simp [hk]

/-- The lattice `Λ = ⟨t ^ m⟩` is infinite cyclic. -/
theorem lattice_injective {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) {m : ℕ} (hm0 : 0 < m) :
    Function.Injective (fun k : ℤ => (t ^ m) ^ k) := by
  intro a b hab
  have := congrArg (fun x => Multiplicative.toAdd (χ x)) hab
  simp only [← zpow_natCast, ← zpow_mul, map_zpow_lift χ ht, toAdd_ofAdd] at this
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  exact mul_left_cancel₀ hm this

/-- The subgroup `χ⁻¹(mℤ)` as a kernel of the reduction mod `m`. -/
def modChar (m : ℕ) : Γ →* Multiplicative (ZMod m) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp χ

theorem mem_ker_modChar {m : ℕ} (g : Γ) :
    g ∈ (modChar χ m).ker ↔ (m : ℤ) ∣ Multiplicative.toAdd (χ g) := by
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd ((Multiplicative.toAdd (χ g) : ℤ) : ZMod m) = 1 ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h => by simpa using congrArg Multiplicative.toAdd h,
    fun h => by rw [h]; rfl⟩

theorem sup_eq_ker_modChar {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) (m : ℕ) :
    zpowers (t ^ m) ⊔ χ.ker = (modChar χ m).ker := by
  apply le_antisymm
  · rw [sup_le_iff]
    constructor
    · rintro x ⟨k, rfl⟩
      rw [mem_ker_modChar]
      change (m : ℤ) ∣ Multiplicative.toAdd (χ ((t ^ m) ^ k))
      rw [← zpow_natCast, ← zpow_mul, map_zpow_lift χ ht]
      simp
    · intro x hx
      rw [mem_ker_modChar, MonoidHom.mem_ker.mp hx]
      simp
  · intro g hg
    rw [mem_ker_modChar] at hg
    obtain ⟨k, hk⟩ := hg
    have hgk : g = (t ^ m) ^ k * (((t ^ m) ^ k)⁻¹ * g) := by group
    rw [hgk]
    refine mul_mem (mem_sup_left ⟨k, rfl⟩) (mem_sup_right ?_)
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← zpow_natCast, ← zpow_mul,
      map_zpow_lift χ ht]
    apply Multiplicative.toAdd.injective
    simp [hk, mul_comm]

/-- **Index.** `[Γ : ⟨t ^ m⟩] = m * |Q|`, provided `t ^ m` centralizes the finite kernel `Q`. -/
theorem lattice_index [Finite χ.ker] {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ q ∈ χ.ker, t ^ m * q = q * t ^ m) :
    (zpowers (t ^ m)).index = m * Nat.card χ.ker := by
  haveI : NeZero m := ⟨hm0.ne'⟩
  haveI : (zpowers (t ^ m)).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, rfl⟩ := hx
    have hc : Commute (t ^ m) g := pow_central χ ht hm g
    have : g * (t ^ m) ^ k * g⁻¹ = (t ^ m) ^ k := by
      rw [(hc.zpow_left k).symm.eq]; group
    rw [this]; exact ⟨k, rfl⟩
  have hle : zpowers (t ^ m) ≤ zpowers (t ^ m) ⊔ χ.ker := le_sup_left
  rw [← relIndex_mul_index hle, relIndex_sup_left, ← inf_relIndex_right,
    lattice_inf_ker χ ht hm0, relIndex_bot_left, sup_eq_ker_modChar χ ht, index_ker]
  have hsurj : Function.Surjective (modChar χ m) := by
    intro y
    refine ⟨t ^ ((Multiplicative.toAdd y).val : ℤ), ?_⟩
    change Multiplicative.ofAdd (((Multiplicative.toAdd (χ _)) : ℤ) : ZMod m) = y
    rw [map_zpow_lift χ ht]
    simp
  rw [MonoidHom.range_eq_top.mpr hsurj]
  simp [Nat.card_eq_fintype_card, mul_comm]

/-- **Refinement.** Lattices for a multiple `m'` of `m` are contained in the one for `m`. -/
theorem lattice_mono (t : Γ) {m m' : ℕ} (h : m ∣ m') :
    zpowers (t ^ m') ≤ zpowers (t ^ m) := by
  obtain ⟨n, rfl⟩ := h
  rw [zpowers_le, pow_mul]
  exact pow_mem (mem_zpowers _) n


/-! ### The geometric theta-Heisenberg law (explicit model check)

In the Q0 derivation the geometric (constant-field-linear) part of `Gal(Z̈_N / X)` is written,
in additive logarithms of roots of unity (`ζ_{2N}^z`, theta-root scalar `ζ_{2N}^w`), as triples
`(k, z, w) ∈ ℤ × ZMod (2N) × ZMod (2N)` with the law below. We check associativity and the
conjugation formula, and that `t ^ m` centralizes the geometric kernel iff `N ∣ m`. -/

/-- The geometric composition law `(k₁,z₁,w₁)(k₂,z₂,w₂) = (k₁+k₂, z₁+z₂, w₁+w₂-2 z₁ k₂)`. -/
def geoMul (N : ℕ) (x y : ℤ × ZMod (2 * N) × ZMod (2 * N)) : ℤ × ZMod (2 * N) × ZMod (2 * N) :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 - 2 * x.2.1 * (y.1 : ZMod (2 * N)))

theorem geoMul_assoc (N : ℕ) (x y z : ℤ × ZMod (2 * N) × ZMod (2 * N)) :
    geoMul N (geoMul N x y) z = geoMul N x (geoMul N y z) := by
  simp only [geoMul, Prod.mk.injEq, Int.cast_add]
  refine ⟨by ring, by ring, by ring⟩

/-- `tᵐ · (0,z,w) = (0, z, w + 2 m z) · tᵐ`, where `tᵐ = (m, 0, w₀)`: the commutator of the
lifted graph translation with the geometric `μ_{2N}` lands in the theta `μ_N`. -/
theorem geo_conj (N : ℕ) (m : ℤ) (w₀ z w : ZMod (2 * N)) :
    geoMul N (m, 0, w₀) (0, z, w) = geoMul N (0, z, w + 2 * (m : ZMod (2 * N)) * z) (m, 0, w₀) := by
  simp only [geoMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- `2 m z = 0` for all `z ∈ ZMod (2N)` iff `N ∣ m`: conjugation by `tᵐ` is trivial on the
geometric kernel exactly when `N ∣ m`. -/
theorem heisenberg_period_iff (N : ℕ) [NeZero N] (m : ℤ) :
    (∀ z : ZMod (2 * N), 2 * (m : ZMod (2 * N)) * z = 0) ↔ (N : ℤ) ∣ m := by
  constructor
  · intro h
    have h1 := h 1
    rw [mul_one, show (2 : ZMod (2 * N)) * (m : ZMod (2 * N)) = ((2 * m : ℤ) : ZMod (2 * N)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    push_cast at h1
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h1
  · rintro ⟨c, rfl⟩ z
    have : (2 : ZMod (2 * N)) * ((N * c : ℤ) : ZMod (2 * N)) = 0 := by
      rw [show (2 : ZMod (2 * N)) * ((N * c : ℤ) : ZMod (2 * N)) = (((2 * N : ℕ) : ℤ) * c : ℤ) by
        push_cast; ring]
      push_cast
      rw [show (2 : ZMod (2 * N)) * (N : ZMod (2 * N)) = ((2 * N : ℕ) : ZMod (2 * N)) by
        push_cast; ring, ZMod.natCast_self, zero_mul]
    rw [this, zero_mul]

end GateAKernels.Q0
