module

public import Mathlib
public import RequestProject.GateAQ0FiniteByZ

/-!
# Gate A, Q0 correction: honest equivariant covers versus centrality

This file corrects the descent step "Γ acts on the `Λ`-cover `P`, and `Λ` is central, hence
`H = Γ/Λ` acts on `P`". Centrality only says that the `Γ`-action commutes with the deck action
of `Λ`. The `Γ`-action on `P` factors through `H` only if `Λ` acts trivially on `P`.

Contents.

* §1 `liftGroup`, `liftProj`, `honestEquivSection`: for a map `π : P → C`, a base action
  `ρC : H →* Perm C`, and any group `G` acting on `P` (permutations, homeomorphisms, graph
  automorphisms, …), the group of lifts `Lift ≤ G × H` is an extension of (its image in) `H`
  by the deck group `ker liftProj = {(g, 1) | π ∘ g = π}`. Honest `H`-actions on the same `P`
  through `G` lying over `ρC` correspond **bijectively** to group-theoretic sections of
  `liftProj`.
* §2 The toy counterexample `Γ = ℤ` on `P = ℝ`, `Λ = mℤ`, `C = ℝ/mℤ`, `H = ℤ/m`:
  every continuous lift of the rotation by `1` is `x ↦ x + 1 + k m`
  (`continuous_lift_eq_translate`), its `m`-th iterate is not the identity
  (`no_order_m_continuous_lift`), and hence there is no homomorphism
  `Multiplicative (ZMod m) →* Perm ℝ` by homeomorphisms lying over the rotation action
  (`no_honest_lift_toy`). The rotation action on `C` itself is honest (it is an action of
  `ZMod m`), and the translation by the central element `m` is not the identity on `P`.
  The vertex-only remark `vertex_reflection_m2` shows why edges/orientation must be kept in the
  graph analogue.
* §3 Finite-by-`ℤ` criterion: with `χ : Γ →* Multiplicative ℤ` and `Λ ⊓ ker χ = ⊥`, a finite
  subgroup `Hsub ≤ Γ/Λ` with a group section into `Γ` whose image in `A` (via `φ : Γ/Λ →* A`)
  is surjective exists **iff** `ker χ → A` is surjective (`honest_finite_Hsub_iff`; the
  sufficiency uses `ker χ` finite). In particular `Γ → Γ/Λ` has no section when `χ(Λ)` is a
  proper subgroup of `χ(Γ) = ℤ` (`no_section_of_quotient`).

* §4 `honest_repair`: orientation-preserving repair. If `πA : Γ⁺ →* A` is surjective, `χ⁺` has
  finite kernel and a deck lift `t` of the graph generator lies over `1 ∈ A`, then refining the
  lattice to a normal `⟨t ^ m⟩` gives a finite honest `Hsub` (the image of `ker χ⁺`) with
  `Hsub ↠ A`, on the same cover.
* §5 `honest_label_repair`, `honest_of_finite_complement`: the same with orientation-reversing
  elements allowed (`A` acting on the labels `ℤ` of the infinite chain by `x ↦ ±x + c`, deck
  elements by translations). The honest finite group is the label-0 stabilizer; a normal
  translation lattice `⟨t ^ M⟩` meeting it trivially is constructed (`exists_normal_lattice`).

These are group/topology kernels only; they construct no `EtaleCode`, `ModelCode`,
`CoveringCode` or `TempObj`.
-/

@[expose] public section

namespace GateAKernels.Q0.Honest

open Subgroup

/-! ## §1 The lift extension and the splitting criterion -/

section Lift

variable {G H P C : Type*} [Group G] [Group H]
variable (act : G →* Equiv.Perm P) (π : P → C) (ρC : H →* Equiv.Perm C)

/-- The group of lifts: pairs `(g, h)` such that `g` acts on `P` over the action of `h` on `C`. -/
def liftGroup : Subgroup (G × H) where
  carrier := {gh | ∀ x, π (act gh.1 x) = ρC gh.2 (π x)}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [Equiv.Perm.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha x
    simp only [Set.mem_setOf_eq] at ha ⊢
    have h := ha ((act a.1)⁻¹ x)
    simp only [Prod.fst_inv, Prod.snd_inv, map_inv]
    rw [show (act a.1) ((act a.1)⁻¹ x) = x by simp] at h
    rw [h]; simp

theorem mem_liftGroup {gh : G × H} :
    gh ∈ liftGroup act π ρC ↔ ∀ x, π (act gh.1 x) = ρC gh.2 (π x) := Iff.rfl

/-- Projection of the lift group to `H`. -/
def liftProj : liftGroup act π ρC →* H :=
  (MonoidHom.snd G H).comp (liftGroup act π ρC).subtype

/-- The kernel of `liftProj` is the deck group of `P → C` (inside `G`). -/
theorem mem_ker_liftProj (g : liftGroup act π ρC) :
    g ∈ (liftProj act π ρC).ker ↔
      (g : G × H).2 = 1 ∧ ∀ x, π (act (g : G × H).1 x) = π x := by
  constructor
  · intro hg
    have h2 : (g : G × H).2 = 1 := hg
    refine ⟨h2, fun x => ?_⟩
    rw [g.2 x, h2]; simp
  · rintro ⟨h2, -⟩; exact h2

/-- **Splitting criterion.** Honest `H`-actions on the same `P` (through `G`) lying over the
given base action correspond bijectively to group sections of the lift extension. -/
def honestEquivSection :
    {ρ : H →* G // ∀ h x, π (act (ρ h) x) = ρC h (π x)} ≃
      {s : H →* liftGroup act π ρC // (liftProj act π ρC).comp s = MonoidHom.id H} where
  toFun ρ :=
    ⟨{ toFun := fun h => ⟨(ρ.1 h, h), ρ.2 h⟩
       map_one' := by ext <;> simp
       map_mul' := by intro a b; ext <;> simp },
      by ext h; rfl⟩
  invFun s :=
    ⟨(MonoidHom.fst G H).comp ((liftGroup act π ρC).subtype.comp s.1), by
      intro h x
      have hs : ((s.1 h : G × H)).2 = h := DFunLike.congr_fun s.2 h
      have := (s.1 h).2 x
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst,
        Subgroup.coe_subtype]
      rw [this, hs]⟩
  left_inv ρ := by ext; rfl
  right_inv s := by
    obtain ⟨s, hs⟩ := s
    ext h
    · rfl
    · exact (DFunLike.congr_fun hs h).symm

end Lift

/-! ## §2 The toy counterexample `ℤ ↷ ℝ`, `Λ = mℤ`, `C = ℝ/mℤ` -/

section Toy

/-- A continuous real function all of whose values lie in `ℤ` (after scaling by `m ≠ 0`) is
constant: the discreteness/connectedness step. -/
theorem int_valued_continuous_const (g : ℝ → ℝ) (hg : Continuous g)
    (hint : ∀ x, ∃ k : ℤ, g x = k) (x y : ℝ) : g x = g y := by
  by_contra hne
  obtain ⟨a, ha⟩ := hint x
  obtain ⟨b, hb⟩ := hint y
  have hab : a ≠ b := by rintro rfl; exact hne (ha.trans hb.symm)
  -- intermediate value: the non-integer value between `a` and `b` is attained
  rcases lt_or_gt_of_ne hab with h | h
  · have hv : ((a : ℝ) + 1 / 2) ∈ Set.uIcc (g x) (g y) := by
      rw [ha, hb, Set.mem_uIcc]; left
      constructor
      · linarith
      · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
        linarith
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (hg.continuousOn) hv
    obtain ⟨c, hc⟩ := hint z
    rw [hc] at hz
    have h1 : (a : ℝ) < c := by linarith
    have h2 : (c : ℝ) < a + 1 := by linarith
    have h1' : a < c := by exact_mod_cast h1
    have h2' : c < a + 1 := by exact_mod_cast h2
    omega
  · have hv : ((b : ℝ) + 1 / 2) ∈ Set.uIcc (g x) (g y) := by
      rw [ha, hb, Set.mem_uIcc]; right
      constructor
      · linarith
      · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
        linarith
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (hg.continuousOn) hv
    obtain ⟨c, hc⟩ := hint z
    rw [hc] at hz
    have h1 : (b : ℝ) < c := by linarith
    have h2 : (c : ℝ) < b + 1 := by linarith
    have h1' : b < c := by exact_mod_cast h1
    have h2' : c < b + 1 := by exact_mod_cast h2
    omega

/-- Lying over the rotation by `1` of `C = ℝ/mℤ`, written out: `f x ≡ x + 1 (mod mℤ)`. -/
def LiesOverRotation (m : ℕ) (f : ℝ → ℝ) : Prop := ∀ x, ∃ k : ℤ, f x = x + 1 + k * m

/-- The condition `LiesOverRotation` is exactly equality in `AddCircle (m : ℝ) = ℝ/mℤ`. -/
theorem liesOverRotation_iff (m : ℕ) (f : ℝ → ℝ) :
    LiesOverRotation m f ↔
      ∀ x, ((f x : ℝ) : AddCircle (m : ℝ)) = ((x + 1 : ℝ) : AddCircle (m : ℝ)) := by
  refine forall_congr' fun x => ?_
  change _ ↔ (QuotientAddGroup.mk (f x) : ℝ ⧸ AddSubgroup.zmultiples (m : ℝ)) =
    QuotientAddGroup.mk (x + 1)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [hk]; simp [zsmul_eq_mul]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul] at hk
    push_cast
    linarith

/-- Every continuous lift of the rotation by `1` is a translation `x ↦ x + 1 + k m`. -/
theorem continuous_lift_eq_translate {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) (hf : Continuous f)
    (hlift : LiesOverRotation m f) : ∃ k : ℤ, ∀ x, f x = x + 1 + k * m := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set g : ℝ → ℝ := fun x => (f x - x - 1) / m with hgdef
  have hgc : Continuous g := by fun_prop
  have hint : ∀ x, ∃ k : ℤ, g x = k := by
    intro x
    obtain ⟨k, hk⟩ := hlift x
    exact ⟨k, by rw [hgdef]; simp only; rw [hk]; field_simp; ring⟩
  obtain ⟨k, hk⟩ := hint 0
  refine ⟨k, fun x => ?_⟩
  have hx : g x = k := (int_valued_continuous_const g hgc hint x 0).trans hk
  rw [hgdef] at hx
  simp only at hx
  field_simp at hx
  linarith

/-- Iterates of a translation. -/
theorem iterate_add_const (c : ℝ) (n : ℕ) (x : ℝ) : (fun y => y + c)^[n] x = x + n * c := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]; push_cast; ring

/-- **Toy obstruction.** For `m > 1` no continuous lift of the rotation by `1` of `ℝ/mℤ` to the
universal cover `ℝ` has `m`-th iterate equal to the identity. -/
theorem no_order_m_continuous_lift {m : ℕ} (hm : 1 < m) (f : ℝ → ℝ) (hf : Continuous f)
    (hlift : LiesOverRotation m f) : f^[m] ≠ id := by
  obtain ⟨k, hk⟩ := continuous_lift_eq_translate (by omega) f hf hlift
  have hfe : f = fun y => y + (1 + (k : ℝ) * m) := by funext y; rw [hk]; ring
  intro hid
  have h0 := congrFun hid 0
  rw [hfe, iterate_add_const] at h0
  simp only [id, zero_add] at h0
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℝ) + k * m = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hmR
    · exact h
  have h2 : (1 : ℤ) + k * m = 0 := by exact_mod_cast h1
  have h3 : (m : ℤ) ∣ 1 := ⟨-k, by linarith⟩
  have h4 : (m : ℤ) ≤ 1 := Int.le_of_dvd one_pos h3
  omega

/-- **Toy: no honest lift.** There is no homomorphism `Multiplicative (ZMod m) →* Perm ℝ`
acting by continuous maps whose generator lies over the rotation by `1` of `ℝ/mℤ`. (An honest
action of the finite quotient `H = ℤ/m` on the same `P = ℝ` over its rotation action on
`C = ℝ/mℤ` does not exist.) -/
theorem no_honest_lift_toy {m : ℕ} (hm : 1 < m) :
    ¬ ∃ ρ : Multiplicative (ZMod m) →* Equiv.Perm ℝ,
        (∀ h, Continuous (ρ h)) ∧ LiesOverRotation m (ρ (Multiplicative.ofAdd 1)) := by
  rintro ⟨ρ, hc, hlift⟩
  apply no_order_m_continuous_lift hm _ (hc _) hlift
  have hpow : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl
  have : (ρ (Multiplicative.ofAdd 1)) ^ m = 1 := by rw [← map_pow, hpow, map_one]
  rw [Equiv.Perm.iterate_eq_pow, this]; rfl

/-- The rotation action of `H = ℤ/m` on the quotient base is honest: rotation by `1` has order
dividing `m` on `ℝ/mℤ` (stated on `ZMod m` representatives of the action). -/
theorem rotation_honest_on_base (m : ℕ) (c : ZMod m) : (fun y : ZMod m => y + 1)^[m] c = c := by
  have : ∀ n : ℕ, (fun y : ZMod m => y + 1)^[n] c = c + n := by
    intro n; induction n generalizing c with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, ih]; push_cast; ring
  rw [this, ZMod.natCast_self, add_zero]

/-- The central deck element `m ∈ Λ = mℤ` acts nontrivially on `P = ℝ`. -/
theorem central_deck_nontrivial {m : ℕ} (hm : 0 < m) : (fun x : ℝ => x + m) ≠ id := by
  intro h
  have h0 := congrFun h 0
  simp only [id, zero_add] at h0
  have : (m : ℝ) ≠ 0 := by positivity
  exact this h0

/-- Vertex-only caveat (`m = 2`): on the vertex set `ℤ` of the line over a 2-cycle, the
reflection `x ↦ 1 - x` covers the vertex rotation and is an involution. It does **not** respect
the edge labelling `{x, x+1} ↦ x mod 2` compatibly with rotation of edges, which is why edges
(or orientation) must be part of the graph datum in the graph analogue of the obstruction. -/
theorem vertex_reflection_m2 :
    (∀ x : ℤ, ((1 - x : ℤ) : ZMod 2) = (x : ZMod 2) + 1) ∧ (∀ x : ℤ, 1 - (1 - x) = x) ∧
      ¬ (∀ x : ℤ, (((1 - (x + 1)) : ℤ) : ZMod 2) = (x : ZMod 2) + 1) := by
  refine ⟨fun x => ?_, fun x => by ring, fun h => ?_⟩
  · push_cast
    have : (2 : ZMod 2) = 0 := rfl
    linear_combination (-x : ZMod 2) * this
  · have := h 0
    simp at this

end Toy

/-! ## §3 Finite-by-`ℤ`: which finite subgroups of `Γ/Λ` act honestly -/

section FiniteByZ

variable {Γ A : Type*} [Group Γ] [Group A] (χ : Γ →* Multiplicative ℤ)

/-- Elements of finite order of a group with a character to `ℤ` lie in the kernel. -/
theorem map_eq_one_of_pow {g : Γ} {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) : χ g = 1 := by
  have h := congrArg χ hg
  rw [map_pow, map_one] at h
  have h' : (n : ℤ) * Multiplicative.toAdd (χ g) = 0 := by
    have := congrArg Multiplicative.toAdd h
    simpa [toAdd_pow] using this
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have : Multiplicative.toAdd (χ g) = 0 := (mul_eq_zero.mp h').resolve_left hnz
  exact Multiplicative.toAdd.injective (by simpa using this)

/-- The image of a group section of `Γ → Γ/Λ` defined on a finite subgroup lies in `ker χ`. -/
theorem section_range_le_ker (Λ : Subgroup Γ) [Λ.Normal] (Hsub : Subgroup (Γ ⧸ Λ))
    [Finite Hsub] (s : Hsub →* Γ) (h : Hsub) : s h ∈ χ.ker := by
  apply map_eq_one_of_pow χ (n := Nat.card Hsub) Nat.card_pos
  rw [← map_pow, pow_card_eq_one', map_one]

/-- **Criterion (a).** Let `Λ ⊓ ker χ = ⊥`, `ker χ` finite, and `φ : Γ/Λ →* A`. There is a
finite subgroup `Hsub ≤ Γ/Λ` acting honestly through `Γ` (a group section `s : Hsub →* Γ` of
the quotient map) with `Hsub → A` surjective **iff** the composite `ker χ → Γ/Λ → A` is
surjective. -/
theorem honest_finite_Hsub_iff (Λ : Subgroup Γ) [Λ.Normal] (hΛ : Λ ⊓ χ.ker = ⊥)
    [Finite χ.ker] (φ : Γ ⧸ Λ →* A) :
    (∃ Hsub : Subgroup (Γ ⧸ Λ), Finite Hsub ∧
        ∃ s : Hsub →* Γ, (∀ h, (QuotientGroup.mk (s h) : Γ ⧸ Λ) = h) ∧
          Function.Surjective (φ.comp Hsub.subtype)) ↔
      ∀ a : A, ∃ q ∈ χ.ker, φ (QuotientGroup.mk q) = a := by
  constructor
  · rintro ⟨Hsub, hfin, s, hs, hsurj⟩ a
    obtain ⟨h, rfl⟩ := hsurj a
    exact ⟨s h, section_range_le_ker χ Λ Hsub s h, by simp [hs]⟩
  · intro hsurj
    set f : χ.ker →* Γ ⧸ Λ := (QuotientGroup.mk' Λ).comp χ.ker.subtype with hf
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro q hq
      have hqΛ : (q : Γ) ∈ Λ := (QuotientGroup.eq_one_iff _).mp hq
      have : (q : Γ) ∈ Λ ⊓ χ.ker := ⟨hqΛ, q.2⟩
      rw [hΛ, Subgroup.mem_bot] at this
      exact Subtype.ext this
    let e := MonoidHom.ofInjective hinj
    refine ⟨f.range, ?_, χ.ker.subtype.comp e.symm.toMonoidHom, ?_, ?_⟩
    · exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective f)
    · intro h
      have : ((e (e.symm h)) : Γ ⧸ Λ) = f (e.symm h) := MonoidHom.ofInjective_apply hinj
      rw [MulEquiv.apply_symm_apply] at this
      exact this.symm
    · intro a
      obtain ⟨q, hq, rfl⟩ := hsurj a
      exact ⟨⟨f ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩⟩, rfl⟩

/-- **No honest action of the whole finite quotient.** If `χ` is surjective and `χ(Λ) ⊆ mℤ` with
`m > 1`, and `Γ/Λ` is finite, then the quotient map `Γ → Γ/Λ` has no group section. In the
geometric situation `Λ = ⟨t^{2N}⟩`, `χ(Λ) = 2Nℤ`, so `H_N = Γ_N/Λ_N` has no honest action on the
same infinite cover through its deck group `Γ_N` when `2N > 1`. -/
theorem no_section_of_quotient (Λ : Subgroup Γ) [Λ.Normal] [Finite (Γ ⧸ Λ)]
    (hχ : Function.Surjective χ) {m : ℤ} (hm : 1 < m)
    (hΛ : ∀ l ∈ Λ, m ∣ Multiplicative.toAdd (χ l)) :
    ¬ ∃ s : Γ ⧸ Λ →* Γ, ∀ h, (QuotientGroup.mk (s h) : Γ ⧸ Λ) = h := by
  rintro ⟨s, hs⟩
  obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd 1)
  have h1 : χ (s (QuotientGroup.mk g)) = 1 := by
    apply map_eq_one_of_pow χ (n := Nat.card (Γ ⧸ Λ)) Nat.card_pos
    rw [← map_pow, pow_card_eq_one', map_one]
  have hmem : (s (QuotientGroup.mk g))⁻¹ * g ∈ Λ :=
    QuotientGroup.eq.mp (hs (QuotientGroup.mk g))
  have hd := hΛ _ hmem
  rw [map_mul, map_inv, h1, hg] at hd
  simp at hd
  have := Int.le_of_dvd one_pos hd
  omega

end FiniteByZ

/-! ## §4 Repair by refining the finite level of the same cover

`Γ⁺` is the group of automorphisms of the same infinite cover `P` lying over the original
`A`-action (so `πA : Γ⁺ →* A`, with kernel the deck group `Γ` of `P` over `X`), and `χ⁺` is an
extension of the graph character to `Γ⁺`. These two data are exactly the original-data inputs
(M1) and (M2) of the accompanying note; they are hypotheses here, not constructed. -/

section Repair

variable {Γ A : Type*} [Group Γ] [Group A] (χ : Γ →* Multiplicative ℤ) (πA : Γ →* A)

/-- If some lift `t` of the graph generator lies over the identity of `A`, then the finite part
`ker χ` already surjects onto `A`. -/
theorem ker_surj_of_lift (hπ : Function.Surjective πA) {t : Γ}
    (ht : χ t = Multiplicative.ofAdd 1) (htA : πA t = 1) (a : A) :
    ∃ q ∈ χ.ker, πA q = a := by
  obtain ⟨g, rfl⟩ := hπ a
  exact ⟨g * t ^ (-(Multiplicative.toAdd (χ g))), mul_zpow_neg_mem_ker χ ht g, by simp [htA]⟩

/-- A power `t ^ m` centralizing `ker χ` generates a normal subgroup. -/
theorem lattice_normal {t : Γ} (ht : χ t = Multiplicative.ofAdd 1) {m : ℕ}
    (hm : ∀ q ∈ χ.ker, t ^ m * q = q * t ^ m) : (zpowers (t ^ m)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have hc := pow_central χ ht hm g
  obtain ⟨k, rfl⟩ := hx
  have : g * (t ^ m) ^ k * g⁻¹ = (t ^ m) ^ k := by
    have hc' : Commute g ((t ^ m) ^ k) := ((Commute.zpow_right (Commute.symm hc) k))
    rw [hc'.eq]; group
  simp only at this ⊢
  rw [this]
  exact ⟨k, rfl⟩

/-- **Repair theorem (refined finite level, same cover).** Suppose `πA : Γ⁺ →* A` is surjective,
`χ⁺` has finite kernel, and `t` is a lift of the graph generator lying over `1 ∈ A`. If
`⟨t ^ m⟩` (`m > 0`) is normal — e.g. when `t ^ m` centralizes `ker χ⁺`, by `lattice_normal`;
such `m` exists by `exists_conj_period` — then with
`Λ' = ⟨t ^ m⟩`: `πA` descends to `φ : Γ⁺/Λ' →* A`, and the finite subgroup
`Hsub = image of ker χ⁺` acts honestly (via a group section into `Γ⁺`) and surjects onto `A`. -/
theorem honest_repair (hπ : Function.Surjective πA) [Finite χ.ker] {t : Γ}
    (ht : χ t = Multiplicative.ofAdd 1) (htA : πA t = 1) {m : ℕ} (hm0 : 0 < m)
    [(zpowers (t ^ m)).Normal] :
    ∃ φ : Γ ⧸ zpowers (t ^ m) →* A, (∀ g, φ (QuotientGroup.mk g) = πA g) ∧
      ∃ Hsub : Subgroup (Γ ⧸ zpowers (t ^ m)), Finite Hsub ∧
        ∃ s : Hsub →* Γ, (∀ h, (QuotientGroup.mk (s h) : Γ ⧸ zpowers (t ^ m)) = h) ∧
          Function.Surjective (φ.comp Hsub.subtype) := by
  have hle : zpowers (t ^ m) ≤ πA.ker := by
    rw [zpowers_le, MonoidHom.mem_ker, map_pow, htA, one_pow]
  refine ⟨QuotientGroup.lift _ πA hle, fun g => rfl, ?_⟩
  refine (honest_finite_Hsub_iff χ _ (lattice_inf_ker χ ht hm0) _).mpr ?_
  intro a
  obtain ⟨q, hq, hqa⟩ := ker_surj_of_lift χ πA hπ ht htA a
  exact ⟨q, hq, hqa⟩

end Repair

/-! ## §5 Label-stabilizer repair (orientation-reversing elements of `A` allowed)

`G` plays the role of `Γ⁺` (automorphisms of the same cover `P` over the `A`-action on the base),
`lab : G →* Perm ℤ` its action on the normalized labels of the infinite chain. Elements may
reverse orientation (e.g. a `±1` symmetry of the base); deck elements over the base (`ker πA`)
act by translations. `t` is a deck lift of the graph generator. -/

section LabelRepair

variable {G A : Type*} [Group G] [Group A] (πA : G →* A) (lab : G →* Equiv.Perm ℤ)

theorem addRight_one_zpow_apply (j x : ℤ) : ((Equiv.addRight (1 : ℤ)) ^ j) x = x + j := by
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp; ring
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    simp only [Equiv.Perm.inv_def, Equiv.addRight_symm, Equiv.coe_addRight]; ring

/-- The stabilizer of the label `0`. -/
def stab0 : Subgroup G where
  carrier := {g | lab g 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha]

theorem mem_stab0 {g : G} : g ∈ stab0 lab ↔ lab g 0 = 0 := Iff.rfl

variable {t : G} (htl : lab t = Equiv.addRight 1)
include htl

theorem lab_zpow_t (j x : ℤ) : lab (t ^ j) x = x + j := by
  rw [map_zpow, htl, addRight_one_zpow_apply]

/-- **Every element of `A` lifts into the label-0 stabilizer** (using a deck lift `t` of the
graph generator lying over `1 ∈ A`). -/
theorem stab0_surj (hπ : Function.Surjective πA) (htA : πA t = 1) (a : A) :
    ∃ g ∈ stab0 lab, πA g = a := by
  obtain ⟨g, rfl⟩ := hπ a
  refine ⟨t ^ (-(lab g 0)) * g, ?_, by simp [htA]⟩
  rw [mem_stab0, map_mul, Equiv.Perm.mul_apply, lab_zpow_t lab htl]
  ring

/-- The label-0 stabilizer is finite when `A` and its deck part `stab0 ⊓ ker πA` are finite. -/
theorem finite_stab0 (hπ : Function.Surjective πA) (htA : πA t = 1) [Finite A]
    [Finite (stab0 lab ⊓ πA.ker : Subgroup G)] : Finite (stab0 lab) := by
  choose σ hσ hσA using stab0_surj πA lab htl hπ htA
  let F : stab0 lab → (stab0 lab ⊓ πA.ker : Subgroup G) × A := fun g =>
    (⟨(g : G) * (σ (πA g))⁻¹,
      ⟨(stab0 lab).mul_mem g.2 ((stab0 lab).inv_mem (hσ _)), by
        simp [hσA]⟩⟩, πA g)
  refine Finite.of_injective F ?_
  intro x y hxy
  simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  rw [h2] at h1
  exact Subtype.ext (mul_right_cancel h1)

/-- **A normal lattice of translations meeting the label stabilizer trivially.**
Hypotheses: every `lab g` is a line automorphism `x ↦ e x + c` with `e = ±1` (orientation
reversal allowed), deck elements (`ker πA`) act by translations, `t` is a deck lift of the
generator, and the deck stabilizer `stab0 ⊓ ker πA` is finite. Then some `M > 0` has
`⟨t ^ M⟩` normal in `G`, contained in `ker πA`, and meeting `stab0` trivially. -/
theorem exists_normal_lattice (htA : πA t = 1)
    (hiso : ∀ g, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ c : ℤ, ∀ x, lab g x = e * x + c)
    (hor : ∀ g ∈ πA.ker, ∀ x, lab g x = x + lab g 0)
    [Finite (stab0 lab ⊓ πA.ker : Subgroup G)] :
    ∃ M : ℕ, 0 < M ∧ (zpowers (t ^ M)).Normal ∧ zpowers (t ^ M) ≤ πA.ker ∧
      zpowers (t ^ M) ⊓ stab0 lab = ⊥ := by
  set Qs : Subgroup G := stab0 lab ⊓ πA.ker with hQs
  -- the graph character on the deck group
  let χΓ : πA.ker →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (lab (g : G) 0)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply]
        rw [hor a a.2 (lab b 0), ← ofAdd_add, add_comm] }
  have hχt : χΓ ⟨t, htA⟩ = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (lab t 0) = _
    rw [htl]; simp
  haveI : Finite χΓ.ker := by
    refine Finite.of_injective (fun q : χΓ.ker => (⟨((q : πA.ker) : G), ?_, (q : πA.ker).2⟩ : Qs)) ?_
    · have := q.2
      rw [MonoidHom.mem_ker] at this
      exact Multiplicative.ofAdd.injective this
    · intro a b hab
      simp only [Subtype.mk.injEq] at hab
      exact Subtype.ext (Subtype.ext hab)
  obtain ⟨p, hp0, hp⟩ := GateAKernels.Q0.exists_conj_period χΓ ⟨t, htA⟩
  -- `t ^ p` commutes with all of `Qs` (in `G`)
  have hcomm : ∀ q ∈ Qs, Commute (t ^ p) q := by
    intro q hq
    have hqk : (⟨q, hq.2⟩ : πA.ker) ∈ χΓ.ker := by
      rw [MonoidHom.mem_ker]; change Multiplicative.ofAdd (lab q 0) = 1; rw [hq.1]; rfl
    have := congrArg Subtype.val (hp _ hqk)
    simpa using this
  set n := Nat.card Qs with hn
  have hn0 : 0 < n := Nat.card_pos
  have hqn : ∀ q ∈ Qs, q ^ n = 1 := by
    intro q hq
    have := pow_card_eq_one' (G := Qs) (x := ⟨q, hq⟩)
    exact congrArg Subtype.val this
  refine ⟨p * n, Nat.mul_pos hp0 hn0, ?_, ?_, ?_⟩
  · -- normality
    have key : ∀ g : G, ∃ e : ℤ, g * t ^ (p * n) * g⁻¹ = (t ^ (p * n)) ^ e := by
      intro g
      obtain ⟨e, he, c, hc⟩ := hiso g
      set h := g * t ^ p * g⁻¹ with hh
      have hhk : h ∈ πA.ker := by simp [hh, MonoidHom.mem_ker, htA]
      -- `h` shifts the label `0` by `e * p`
      have hlab : lab h 0 = e * p := by
        obtain ⟨y, hy⟩ : ∃ y, lab g y = 0 := ⟨(lab g).symm 0, by simp⟩
        have hinv : (lab g)⁻¹ 0 = y := by rw [Equiv.Perm.inv_eq_iff_eq, hy]
        have hyc : e * y + c = 0 := by rw [← hc, hy]
        rw [hh, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv,
          ← zpow_natCast, lab_zpow_t lab htl, hc]
        linear_combination hyc
      set q := t ^ (-(e * p)) * h with hq
      have hqQ : q ∈ Qs := by
        refine ⟨?_, ?_⟩
        · change lab q 0 = 0
          rw [hq, map_mul, Equiv.Perm.mul_apply, lab_zpow_t lab htl, hlab]; ring
        · simp [hq, htA, (MonoidHom.mem_ker).mp hhk]
      have hhq : h = t ^ (e * p) * q := by rw [hq]; group
      have hc' : Commute (t ^ (e * p)) q := by
        have : t ^ (e * (p : ℤ)) = (t ^ p) ^ e := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
        rw [this]
        exact (hcomm q hqQ).zpow_left e
      refine ⟨e, ?_⟩
      have : g * t ^ (p * n) * g⁻¹ = h ^ n := by
        rw [hh, pow_mul, conj_pow]
      rw [this, hhq, hc'.mul_pow, hqn q hqQ, mul_one, ← zpow_natCast, ← zpow_mul,
        ← zpow_natCast, ← zpow_mul]
      push_cast; ring_nf
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨e, he⟩ := key g
    refine ⟨e * k, ?_⟩
    simp only
    rw [← conj_zpow, he, ← zpow_mul]
  · rw [zpowers_le, MonoidHom.mem_ker, map_pow, htA, one_pow]
  · rw [eq_bot_iff]
    rintro x ⟨⟨k, rfl⟩, hx⟩
    change lab ((t ^ (p * n)) ^ k) 0 = 0 at hx
    rw [← zpow_natCast, ← zpow_mul, lab_zpow_t lab htl, zero_add] at hx
    have hpn : ((p * n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hp0 hn0).ne'
    have hk : k = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · exact absurd h hpn
      · exact h
    simp [hk]

/-- **Packaged label-stabilizer repair.** Under the hypotheses of `exists_normal_lattice`,
together with surjectivity of `πA` and finiteness of `A`, there is `M > 0` such that
`Λ' = ⟨t ^ M⟩` is normal, lies over `1 ∈ A`, and the finite label-0 stabilizer `stab0` meets
`Λ'` trivially and surjects onto `A`. Feeding this to `honest_of_finite_complement` gives the
finite `Hsub ≤ G/Λ'` with an honest section and `Hsub ↠ A`. -/
theorem honest_label_repair (hπ : Function.Surjective πA) [Finite A] (htA : πA t = 1)
    (hiso : ∀ g, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ c : ℤ, ∀ x, lab g x = e * x + c)
    (hor : ∀ g ∈ πA.ker, ∀ x, lab g x = x + lab g 0)
    [Finite (stab0 lab ⊓ πA.ker : Subgroup G)] :
    ∃ M : ℕ, 0 < M ∧ (zpowers (t ^ M)).Normal ∧ zpowers (t ^ M) ≤ πA.ker ∧
      Finite (stab0 lab) ∧ stab0 lab ⊓ zpowers (t ^ M) = ⊥ ∧
      ∀ a : A, ∃ g ∈ stab0 lab, πA g = a := by
  obtain ⟨M, hM0, hN, hle, hbot⟩ := exists_normal_lattice πA lab htl htA hiso hor
  exact ⟨M, hM0, hN, hle, finite_stab0 πA lab htl hπ htA, by rw [inf_comm]; exact hbot,
    stab0_surj πA lab htl hπ htA⟩

end LabelRepair

/-- **Honest finite subgroup from a finite complement.** If `F ≤ G` is finite, surjects onto `A`,
and meets the normal subgroup `Λ ≤ ker πA` trivially, then `Hsub := F Λ / Λ` is a finite subgroup
of `G/Λ` with an honest group section into `G` and surjective map to `A`. -/
theorem honest_of_finite_complement {G A : Type*} [Group G] [Group A] (πA : G →* A)
    (Λ : Subgroup G) [Λ.Normal] (hΛA : Λ ≤ πA.ker) (F : Subgroup G) [Finite F]
    (hFΛ : F ⊓ Λ = ⊥) (hFA : ∀ a : A, ∃ g ∈ F, πA g = a) :
    ∃ φ : G ⧸ Λ →* A, (∀ g, φ (QuotientGroup.mk g) = πA g) ∧
      ∃ Hsub : Subgroup (G ⧸ Λ), Finite Hsub ∧
        ∃ s : Hsub →* G, (∀ h, (QuotientGroup.mk (s h) : G ⧸ Λ) = h) ∧
          Function.Surjective (φ.comp Hsub.subtype) := by
  refine ⟨QuotientGroup.lift _ πA hΛA, fun g => rfl, ?_⟩
  set f : F →* G ⧸ Λ := (QuotientGroup.mk' Λ).comp F.subtype with hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro q hq
    have hqΛ : (q : G) ∈ Λ := (QuotientGroup.eq_one_iff _).mp hq
    have : (q : G) ∈ F ⊓ Λ := ⟨q.2, hqΛ⟩
    rw [hFΛ, Subgroup.mem_bot] at this
    exact Subtype.ext this
  let e := MonoidHom.ofInjective hinj
  refine ⟨f.range, Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective f),
    F.subtype.comp e.symm.toMonoidHom, ?_, ?_⟩
  · intro h
    have : ((e (e.symm h)) : G ⧸ Λ) = f (e.symm h) := MonoidHom.ofInjective_apply hinj
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm
  · intro a
    obtain ⟨g, hg, rfl⟩ := hFA a
    exact ⟨⟨f ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩, rfl⟩

end GateAKernels.Q0.Honest
