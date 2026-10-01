module

public import RequestProject.Arith.CodifferentDuality
public import RequestProject.Arith.TorsionDuality
public import RequestProject.Lattice.FiniteDuality

/-!
# Mathematical acceptance tests for AC1–AC8

1. zero complex `[0 → 0]`;
2. `[ℤ → 0]`;
3. `[0 → ℤ]`;
4. multiplication by `n ≠ 0`, `[ℤ --n--> ℤ]`: `ℤ/n` sits in `H¹_cmp` and in `H¹(R•)`, with the
   explicit pairing `⟨[1], [id]⟩ = 1/n`;
5. zero map `[ℤ --0--> ℤ]`;
6. the rectangular matrix `ℤ → ℤ²`, `p ↦ (2p, 0)`, whose cokernel `ℤ/2 ⊕ ℤ` has both a torsion and a
   free part;
7. number rings: AC1 on `ℤ[i]`, and AC8 for multiplication by `a` on `𝓞_K`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh.Tests

/-! ### Generic helpers -/

lemma subsingleton_realif (M : Type*) [AddCommGroup M] [Subsingleton M] :
    Subsingleton (ℝ ⊗[ℤ] M) := by
  constructor
  intro x y
  have h : ∀ z : ℝ ⊗[ℤ] M, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h x, h y]

/-- `H²_cmp` vanishes when `P₁` is trivial. -/
lemma h2_trivial {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [Subsingleton P1]
    (d : P0 →ₗ[ℤ] P1) : Subsingleton (H2cmp d) := by
  haveI := subsingleton_realif P1
  exact Quotient.instSubsingletonQuotient _

/-- `H¹(R•)` vanishes when `P₀` is trivial. -/
lemma revH1_trivial {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [Subsingleton P0]
    (d : P0 →ₗ[ℤ] P1) : Subsingleton (zRevH1 d) := by
  haveI : Subsingleton (P0 →ₗ[ℤ] ℤ) := ⟨fun f g => by ext p; rw [Subsingleton.elim p 0]; simp⟩
  exact Quotient.instSubsingletonQuotient _

/-- When the target `P₁` is trivial, `d^∨ = 0`, so `H¹(R•) = P₀^∨`. -/
def revH1_equiv_dual_of_target_trivial {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1]
    [Subsingleton P1] (d : P0 →ₗ[ℤ] P1) : zRevH1 d ≃ₗ[ℤ] (P0 →ₗ[ℤ] ℤ) :=
  Submodule.quotEquivOfEqBot _ (by
    rw [eq_bot_iff]
    rintro _ ⟨φ, rfl⟩
    rw [Submodule.mem_bot]
    ext p
    simp [Subsingleton.elim (d p) 0])

/-- When `d = 0`, `H⁰(R•) = P₁^∨`. -/
def revH0_equiv_dual_of_zero (P0 P1 : Type*) [AddCommGroup P0] [AddCommGroup P1] :
    zRevH0 (0 : P0 →ₗ[ℤ] P1) ≃ₗ[ℤ] (P1 →ₗ[ℤ] ℤ) :=
  (LinearEquiv.ofEq _ ⊤ (by ext φ; simp)).trans Submodule.topEquiv

/-- When `d = 0` (from any source), `d^∨ = 0`, so `H¹(R•) = P₀^∨`. -/
def revH1_equiv_dual_of_zero (P0 P1 : Type*) [AddCommGroup P0] [AddCommGroup P1] :
    zRevH1 (0 : P0 →ₗ[ℤ] P1) ≃ₗ[ℤ] (P0 →ₗ[ℤ] ℤ) :=
  Submodule.quotEquivOfEqBot _ (by
    rw [eq_bot_iff]
    rintro _ ⟨φ, rfl⟩
    rw [Submodule.mem_bot]
    ext p
    simp)

/-- `ℤ^∨ ≃ ℤ`. -/
def dualInt : (ℤ →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ := LinearMap.ringLmapEquivSelf ℤ ℤ ℤ

/-! ### 1. Zero complex `[0 → 0]` -/

section Zero

abbrev dZero : PUnit.{1} →ₗ[ℤ] PUnit.{1} := 0

example : H0cmp dZero = ⊥ := compactCone_h0 dZero
example : Subsingleton (H2cmp dZero) := h2_trivial dZero
example : Subsingleton (zRevH1 dZero) := revH1_trivial dZero

/-- `H¹_cmp` of the zero complex is trivial. -/
example : Subsingleton (H1cmp dZero) := by
  haveI := subsingleton_realif PUnit.{1}
  haveI : Subsingleton (Z1cmp dZero) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Quotient.instSubsingletonQuotient _

/-- The three dualities instantiate. -/
example : Nonempty (ContChar (H1cmp dZero) ≃+ zRevH1 dZero) := ⟨h1_duality dZero⟩
example : Nonempty (ContChar (H2cmp dZero) ≃+ zRevH0 dZero) := ⟨h2_duality dZero⟩
example : Nonempty (ContChar (H0cmp dZero) ≃+ RevH2) := ⟨h0_duality dZero⟩

end Zero

/-! ### 2. `[ℤ → 0]` -/

section DegZero

abbrev dZ0 : ℤ →ₗ[ℤ] PUnit.{1} := 0

example : H0cmp dZ0 = ⊥ := compactCone_h0 dZ0
example : Subsingleton (H2cmp dZ0) := h2_trivial dZ0

/-- The character group of `H¹_cmp = ℝ/ℤ` is `ℤ`: `ContChar (H¹_cmp) ≃ H¹(R•) = ℤ^∨ ≃ ℤ`. -/
def dZ0_h1 : ContChar (H1cmp dZ0) ≃+ ℤ :=
  (h1_duality dZ0).trans ((revH1_equiv_dual_of_target_trivial dZ0).trans dualInt).toAddEquiv

/-- The torsion `T` of `coker (ℤ → 0)` is trivial and `H¹_cmp = A_ℝ/A`: `h1Incl` is bijective. -/
example : Function.Bijective (h1Incl dZ0) := by
  refine ⟨(compactCone_h1_exact dZ0).1, fun w => ?_⟩
  have hT : h1Proj dZ0 w = 0 := Subtype.ext (Subsingleton.elim _ _)
  exact ((compactCone_h1_exact dZ0).2.1 w).1 hT

end DegZero

/-! ### 3. `[0 → ℤ]` -/

section DegOne

abbrev d0Z : PUnit.{1} →ₗ[ℤ] ℤ := 0

/-- `H²_cmp = ℝ/ℤ` has character group `ℤ`: `ContChar (H²_cmp) ≃ H⁰(R•) = ℤ^∨ ≃ ℤ`. -/
def d0Z_h2 : ContChar (H2cmp d0Z) ≃+ ℤ :=
  (h2_duality d0Z).trans ((revH0_equiv_dual_of_zero PUnit ℤ).trans dualInt).toAddEquiv

example : Subsingleton (zRevH1 d0Z) := revH1_trivial d0Z

/-- `H¹_cmp` of `[0 → ℤ]` is trivial (`A = 0`, `T = 0`). -/
example : Subsingleton (H1cmp d0Z) := by
  constructor
  intro x y
  have hinj : Function.Injective (h1Proj d0Z) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.1 (compactCone_h1_exact d0Z).2.1, eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    haveI := subsingleton_realif (kerD d0Z)
    rw [Subsingleton.elim w 0, map_zero]; exact Submodule.zero_mem _
  apply hinj
  apply Subtype.ext
  have hT : ∀ t : torCoker d0Z, (t : ℤ ⧸ LinearMap.range d0Z) = 0 := by
    rintro ⟨t, ht⟩
    induction t using Submodule.Quotient.induction_on with
    | _ q =>
    obtain ⟨n, hn, hnq⟩ := (mem_torsion_int_iff _).1 ht
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnq
    obtain ⟨p, hp⟩ := hnq
    have : n * q = 0 := by rw [← smul_eq_mul, ← hp]; rfl
    have hq : q = 0 := (mul_eq_zero.1 this).resolve_left hn
    simp [hq]
  rw [hT, hT]

end DegOne

/-! ### 4. Multiplication by `n ≠ 0`: `[ℤ --n--> ℤ]` -/

section MulN

variable (n : ℤ)

/-- Multiplication by `n` on `ℤ`. -/
abbrev mulN : ℤ →ₗ[ℤ] ℤ := LinearMap.toSpanSingleton ℤ ℤ n

variable {n}

lemma mulN_apply (p : ℤ) : mulN n p = p * n := rfl

lemma mulN_injective (hn : n ≠ 0) : Function.Injective (mulN n) := by
  intro p q h
  simp only [mulN_apply] at h
  exact mul_right_cancel₀ hn h

lemma range_mulN : LinearMap.range (mulN n) = Ideal.span {n} :=
  (LinearMap.span_singleton_eq_range ℤ ℤ n).symm

lemma card_coker_mulN : Nat.card (ℤ ⧸ LinearMap.range (mulN n)) = n.natAbs := by
  rw [range_mulN, Nat.card_congr (Int.quotientSpanEquivZMod n).toEquiv, Nat.card_zmod]

/-- Every element of `coker (n ·) = ℤ/n` is torsion. -/
lemma torCoker_mulN (hn : n ≠ 0) : torCoker (mulN n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using Submodule.Quotient.induction_on with
  | _ q =>
  refine (mem_torsion_int_iff _).2 ⟨n, hn, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨q, by rw [mulN_apply, smul_eq_mul, mul_comm]⟩

lemma card_torCoker_mulN (hn : n ≠ 0) : Nat.card (torCoker (mulN n)) = n.natAbs := by
  rw [torCoker_mulN hn, Nat.card_congr Submodule.topEquiv.toEquiv, card_coker_mulN]

/-- **`ℤ/n` in degree one of the compact cone.** `#H¹_cmp([ℤ --n--> ℤ]) = |n|`. -/
theorem mulN_card_H1 (hn : n ≠ 0) : Nat.card (H1cmp (mulN n)) = n.natAbs := by
  rw [← card_torCoker_mulN hn]
  exact Nat.card_congr (LinearEquiv.ofBijective _
    (h1Proj_bijective_of_injective _ (mulN_injective hn))).toEquiv

lemma finite_torCoker_mulN (hn : n ≠ 0) : Finite (torCoker (mulN n)) :=
  Nat.finite_of_card_ne_zero (by rw [card_torCoker_mulN hn]; exact Int.natAbs_ne_zero.2 hn)

/-- **`ℤ/n` in degree one of the reversed complex.** `#H¹(R•) = #coker(n ·) = |n|`, via the
explicit AC4 isomorphism `H¹(R•) ≃ Hom(ℤ/n, ℝ/ℤ)`. -/
theorem mulN_card_revH1 (hn : n ≠ 0) : Nat.card (zRevH1 (mulN n)) = n.natAbs := by
  haveI := finite_torCoker_mulN hn
  rw [← Nat.card_congr (torsion_character_equiv _ (mulN_injective hn)).toEquiv, card_characters,
    card_torCoker_mulN hn]

/-- `H²_cmp([ℤ --n--> ℤ]) = 0`: the free quotient `F` of `ℤ/n` is trivial. -/
theorem mulN_H2_trivial (hn : n ≠ 0) : Subsingleton (H2cmp (mulN n)) := by
  haveI : Subsingleton (FreeCoker (mulN n)) := by
    rw [FreeCoker, torCoker_mulN hn]
    exact ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on
      induction y using Submodule.Quotient.induction_on
      exact (Submodule.Quotient.eq _).2 Submodule.mem_top⟩
  haveI := subsingleton_realif (FreeCoker (mulN n))
  haveI : Subsingleton (Torus (FreeCoker (mulN n))) := Quotient.instSubsingletonQuotient _
  exact (compactCone_h2 (mulN n)).toEquiv.subsingleton

/-- `H⁰(R•) = 0`, matching `H²_cmp = 0`. -/
theorem mulN_revH0_trivial (hn : n ≠ 0) : zRevH0 (mulN n) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [mem_zRevH0] at hφ
  rw [Submodule.mem_bot]
  ext1
  have h1 := LinearMap.congr_fun hφ 1
  simp only [LinearMap.comp_apply, mulN_apply, one_mul, LinearMap.zero_apply] at h1
  have h2 : φ n = n * φ 1 := by rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
  have h3 : φ 1 = 0 := (mul_eq_zero.1 (h2 ▸ h1)).resolve_left hn
  rw [h3]; rfl

/-- The class of `1` in `ℤ/n`, as an element of the torsion `T`. -/
def oneT (hn : n ≠ 0) : torCoker (mulN n) :=
  ⟨Submodule.Quotient.mk 1, (torCoker_mulN hn).symm ▸ Submodule.mem_top⟩

/-- **The explicit perfect pairing on `ℤ/n`.** `⟨[1], [id]⟩ = 1/n mod ℤ`. -/
theorem mulN_pairing (hn : n ≠ 0) :
    torsionPairing (mulN n) (mulN_injective hn) (oneT hn)
      (Submodule.Quotient.mk LinearMap.id) = (((1 : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
  have := torsionPairing_eq (mulN n) (mulN_injective hn) LinearMap.id 1 1 n hn
    (by rw [mulN_apply, smul_eq_mul, mul_one, one_mul]) (oneT hn).2
  simpa using this

/-- The generator `[id]` of `H¹(R•)` pairs to `1/n ≠ 0` with `[1]` whenever `|n| ≥ 2`: the
torsion is detected by the reversed complex. -/
example : torsionPairing (mulN 5) (mulN_injective (by norm_num)) (oneT (by norm_num))
    (Submodule.Quotient.mk LinearMap.id) ≠ 0 := by
  rw [mulN_pairing]
  intro h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1 : (5 * m : ℝ) = 1 := by rw [hm]; push_cast; norm_num
  have h2 : (5 * m : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- The middle-degree duality instantiates for `[ℤ --n--> ℤ]`. -/
example : ContChar (H1cmp (mulN n)) ≃+ zRevH1 (mulN n) := h1_duality _

end MulN

/-! ### 5. Zero map `[ℤ --0--> ℤ]` -/

section ZeroMap

abbrev dZZ : ℤ →ₗ[ℤ] ℤ := 0

/-- `ContChar (H¹_cmp) ≃ H¹(R•) = ℤ^∨ ≃ ℤ` (here `H¹_cmp = A_ℝ/A = ℝ/ℤ`). -/
def dZZ_h1 : ContChar (H1cmp dZZ) ≃+ ℤ :=
  (h1_duality dZZ).trans ((revH1_equiv_dual_of_zero ℤ ℤ).trans dualInt).toAddEquiv

/-- `ContChar (H²_cmp) ≃ H⁰(R•) = ℤ^∨ ≃ ℤ` (here `H²_cmp = F_ℝ/F = ℝ/ℤ`). -/
def dZZ_h2 : ContChar (H2cmp dZZ) ≃+ ℤ :=
  (h2_duality dZZ).trans ((revH0_equiv_dual_of_zero ℤ ℤ).trans dualInt).toAddEquiv

/-- `T = 0` for the zero map: `coker 0 = ℤ` is torsion-free. -/
example : torCoker dZZ = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  induction t using Submodule.Quotient.induction_on with
  | _ q =>
  obtain ⟨m, hm, hmq⟩ := (mem_torsion_int_iff _).1 ht
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmq
  obtain ⟨p, hp⟩ := hmq
  have : m * q = 0 := by rw [← smul_eq_mul, ← hp]; rfl
  have hq : q = 0 := (mul_eq_zero.1 this).resolve_left hm
  simp [hq]

end ZeroMap

/-! ### 6. A rectangular matrix with free and torsion cokernel -/

section Rect

/-- `ℤ → ℤ²`, `p ↦ (2p, 0)`; `coker = ℤ/2 ⊕ ℤ`. -/
abbrev dRect : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.toSpanSingleton ℤ (ℤ × ℤ) (2, 0)

lemma dRect_apply (p : ℤ) : dRect p = (2 * p, 0) := by
  simp [LinearMap.toSpanSingleton_apply, mul_comm]

lemma dRect_injective : Function.Injective dRect := by
  intro p q h
  rw [dRect_apply, dRect_apply, Prod.mk.injEq] at h
  omega

lemma mem_range_dRect (v : ℤ × ℤ) : v ∈ LinearMap.range dRect ↔ 2 ∣ v.1 ∧ v.2 = 0 := by
  constructor
  · rintro ⟨p, rfl⟩; rw [dRect_apply]; exact ⟨⟨p, rfl⟩, rfl⟩
  · rintro ⟨⟨p, hp⟩, h2⟩
    exact ⟨p, by rw [dRect_apply]; ext <;> simp [hp, h2]⟩

/-- The class of `(1, 0)` is a nonzero torsion element of the cokernel. -/
lemma e1_torsion : Submodule.Quotient.mk (p := LinearMap.range dRect) ((1, 0) : ℤ × ℤ) ∈
    torCoker dRect := by
  refine (mem_torsion_int_iff _).2 ⟨2, by norm_num, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_range_dRect]
  simp

lemma e1_ne_zero : Submodule.Quotient.mk (p := LinearMap.range dRect) ((1, 0) : ℤ × ℤ) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, mem_range_dRect]
  simp

/-- The class of `(0, 1)` is not torsion: the cokernel also has a free part. -/
lemma e2_not_torsion : Submodule.Quotient.mk (p := LinearMap.range dRect) ((0, 1) : ℤ × ℤ) ∉
    torCoker dRect := by
  intro h
  obtain ⟨m, hm, hmq⟩ := (mem_torsion_int_iff _).1 h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_range_dRect] at hmq
  simp at hmq
  exact hm hmq

/-- The free quotient `F` is nontrivial: `H²_cmp = F_ℝ/F ≠ 0` has the nonzero dual element
`snd ∈ H⁰(R•)`. -/
example : (LinearMap.snd ℤ ℤ ℤ) ∈ zRevH0 dRect ∧ LinearMap.snd ℤ ℤ ℤ ≠ 0 := by
  refine ⟨?_, fun h => by simpa using LinearMap.congr_fun h (0, 1)⟩
  rw [mem_zRevH0]; ext; simp

/-- The torsion part `ℤ/2` pairs perfectly with `H¹(R•)`: `⟨[(1,0)], [id]⟩ = 1/2`. -/
theorem rect_pairing :
    torsionPairing dRect dRect_injective ⟨_, e1_torsion⟩ (Submodule.Quotient.mk LinearMap.id) =
      (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have := torsionPairing_eq dRect dRect_injective LinearMap.id (1, 0) 1 2 (by norm_num)
    (by rw [dRect_apply]; simp) e1_torsion
  simpa using this

/-- The torsion element `[(1,0)]` survives in `H¹_cmp`: it is the image under `h1Proj` of a
nonzero class (so `H¹_cmp ≠ 0`, and `H¹_cmp ≃ T` since `d` is injective). -/
example : ∃ w : H1cmp dRect, w ≠ 0 ∧ (h1Proj dRect w : (ℤ × ℤ) ⧸ LinearMap.range dRect) =
    Submodule.Quotient.mk ((1, 0) : ℤ × ℤ) := by
  obtain ⟨w, hw⟩ := (compactCone_h1_exact dRect).2.2 ⟨_, e1_torsion⟩
  refine ⟨w, fun h => e1_ne_zero ?_, by rw [hw]⟩
  have := congrArg Subtype.val hw
  rw [h, map_zero] at this
  exact this.symm

example : Nonempty (ContChar (H1cmp dRect) ≃+ zRevH1 dRect) ∧
    Nonempty (ContChar (H2cmp dRect) ≃+ zRevH0 dRect) :=
  ⟨⟨h1_duality dRect⟩, ⟨h2_duality dRect⟩⟩

end Rect

/-! ### 7. Number rings and the codifferent -/

section NumberRing

/-- The real-part functional `ℤ[i] → ℤ`. -/
def reZ : GaussianInt →ₗ[ℤ] ℤ where
  toFun z := z.re
  map_add' z w := Zsqrtd.re_add z w
  map_smul' m z := by simp

/-- AC1 on `ℤ[i]`: the codifferent functional attached to `g = re` is `m ↦ (a ↦ re (a m))`. -/
example (m a : GaussianInt) :
    (codifferentDual_equiv_zDual GaussianInt GaussianInt).symm reZ m a = (a * m).re := rfl

/-- AC1 on `ℤ[i]`, inverse direction: evaluation at `1` recovers `re`. -/
example (m : GaussianInt) :
    codifferentDual_equiv_zDual GaussianInt GaussianInt
      ((codifferentDual_equiv_zDual GaussianInt GaussianInt).symm reZ) m = m.re := by
  simp [reZ]

/-- The codifferent functional of `re` is not `ℤ[i]`-linear-trivial: at `a = i`, `m = i` it takes
the value `re (i · i) = -1`. -/
example : (codifferentDual_equiv_zDual GaussianInt GaussianInt).symm reZ ⟨0, 1⟩ ⟨0, 1⟩ = -1 := by
  rfl

open NumberField in
/-- AC8 for multiplication by `a` on `𝓞_K` (a two-term complex of finite projective
`𝓞_K`-modules), with the codifferent-dual reversed complex. -/
example (K : Type*) [Field K] [NumberField K] (a : 𝓞 K) :
    letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (H0cmp ((LinearMap.mulLeft (𝓞 K) a).restrictScalars ℤ)) ≃+ RevH2) ∧
    Nonempty (ContChar (H1cmp ((LinearMap.mulLeft (𝓞 K) a).restrictScalars ℤ)) ≃+
      RevH1 (𝓞 K) (LinearMap.mulLeft (𝓞 K) a)) ∧
    Nonempty (ContChar (H2cmp ((LinearMap.mulLeft (𝓞 K) a).restrictScalars ℤ)) ≃+
      RevH0 (𝓞 K) (LinearMap.mulLeft (𝓞 K) a)) :=
  letI : TopologicalSpace (𝓞 K) := ⊥
  compactCone_pontryagin_duality (𝓞 K) (LinearMap.mulLeft (𝓞 K) a)

open NumberField in
/-- Finite projective `𝓞_K`-modules are finite free over `ℤ` (so AC8 applies to them). -/
example (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Module.Free ℤ (Fin n → 𝓞 K) ∧ Module.Finite ℤ (Fin n → 𝓞 K) :=
  free_int_of_projective (𝓞 K) (Fin n → 𝓞 K)

end NumberRing

end ArithCoh.Tests
