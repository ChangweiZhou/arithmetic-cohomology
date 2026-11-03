import RequestProject.Mumford.UniversalWeierstrass.Cech

/-!
# Čech cohomology of `𝒪(3N·O)` on the Weierstrass curve (input for VAR2, M5)

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §9 and the committed receipt.

On `D₊(Y)` the function `z` vanishes only at `O`, to order 3. So `L = 𝒪(3N·O)` is trivial on
`D₊(Z)` and is `z^{-N}·O(D₊Y)` on `D₊(Y)`; on the overlap `z^{-N} = y^N`. The Čech differential is

  `(f, g) ↦ f| − y^N · g|`.

* `cechTw_range_eq_top`: `H¹(E_W, 𝒪(3N·O)) = 0` for `N ≥ 1`.
* `h0TwBasis`: `H⁰(E_W, 𝒪(3N·O))` is free over `k` with basis `x^i y^m`, `m + i ≤ N`, `i < 3`.
  For `N ≥ 1` this is `3N` elements.

This file is only the cohomological input. VAR2 itself is not proved (§9).
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (N : ℕ)

lemma ovY_mul_ovBasis (a : ℤ) (i : Fin 3) :
    ovY W N * ovBasis W (a, i) = ovBasis W (N + a, i) := by
  rw [ovBasis_apply, ovBasis_apply, ovY_add, mul_assoc]

/-- Index of `y^N · (x'^i z^e)| = x^i y^{N-e-i}`. -/
def jYN (q : ℕ × Fin 3) : ℤ × Fin 3 := ((N : ℤ) - q.1 - (q.2 : ℕ), q.2)

lemma jYN_injective : Function.Injective (jYN N) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [jYN, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have : (a : ℤ) = b := by linarith
  rw [Nat.cast_inj.mp this]

/-- The twisted restriction from the chart at infinity. -/
def resYTw : YRing W →ₗ[k] OvRing W :=
  LinearMap.mulLeft k (ovY W N) ∘ₗ (resY W).toLinearMap

lemma resYTw_apply (g : YRing W) : resYTw W N g = ovY W N * resY W g := rfl

lemma resYTw_basis (q : ℕ × Fin 3) : resYTw W N (yBasis W q) = ovBasis W (jYN N q) := by
  rw [resYTw_apply, resY_basis, ovY_mul_ovBasis, jYN]
  congr 2; ring

lemma repr_resYTw (g : YRing W) :
    (ovBasis W).repr (resYTw W N g) = Finsupp.mapDomain (jYN N) ((yBasis W).repr g) :=
  repr_map_of_basis _ _ _ (resYTw W N) (resYTw_basis W N) g

lemma resYTw_injective : Function.Injective (resYTw W N) := by
  intro a b h
  have h' : ovY W (-N) * (ovY W N * resY W a) = ovY W (-N) * (ovY W N * resY W b) :=
    congrArg _ h
  simp only [← mul_assoc, ← ovY_add, neg_add_cancel, ovY_zero, one_mul] at h'
  exact resY_injective W h'

/-- The Čech differential of `𝒪(3N·O)`. -/
def cechTw : (ZRing W × YRing W) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ LinearMap.fst k _ _ - resYTw W N ∘ₗ LinearMap.snd k _ _

@[simp] lemma cechTw_apply (f : ZRing W) (g : YRing W) :
    cechTw W N (f, g) = resZ W f - resYTw W N g := rfl

/-- `H⁰(E_W, 𝒪(3N·O))`. -/
abbrev H0Tw := LinearMap.ker (cechTw W N)

/-- `H¹(E_W, 𝒪(3N·O))`. -/
abbrev H1Tw := OvRing W ⧸ LinearMap.range (cechTw W N)

/-- **`H¹(E_W, 𝒪(3N·O)) = 0` for `N ≥ 1`.** -/
theorem cechTw_range_eq_top (hN : 1 ≤ N) : LinearMap.range (cechTw W N) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← (ovBasis W).span_eq, Submodule.span_le]
  rintro _ ⟨⟨m, i⟩, rfl⟩
  by_cases hm : 0 ≤ m
  · refine ⟨(zBasis W (m.toNat, i), 0), ?_⟩
    rw [cechTw_apply, map_zero, sub_zero, resZ_basis, Int.toNat_of_nonneg hm]
  · have hi : (i : ℕ) < 3 := i.isLt
    refine ⟨(0, -yBasis W (((N : ℤ) - m - (i : ℕ)).toNat, i)), ?_⟩
    rw [cechTw_apply, map_zero, map_neg, resYTw_basis, zero_sub, neg_neg, jYN]
    congr 2
    rw [Int.toNat_of_nonneg (by omega)]; ring

theorem h1Tw_subsingleton (hN : 1 ≤ N) : Subsingleton (H1Tw W N) := by
  exact Submodule.Quotient.subsingleton_iff.mpr (cechTw_range_eq_top W N hN)

/-! ### `H⁰` -/

/-- The index set `{(m, i) : m + i ≤ N}` of the global sections `x^i y^m`. -/
abbrev TwIdx := {p : ℕ × Fin 3 // p.1 + (p.2 : ℕ) ≤ N}

/-- The partner index on `D₊(Y)`: `x^i y^m = y^N · x'^i z^{N-m-i}`. -/
def partner (p : TwIdx N) : ℕ × Fin 3 := (N - p.1.1 - (p.1.2 : ℕ), p.1.2)

lemma jYN_partner (p : TwIdx N) : jYN N (partner N p) = jZ p.1 := by
  obtain ⟨⟨m, i⟩, hp⟩ := p
  simp only [jYN, partner, jZ, Prod.mk.injEq, and_true]
  simp only at hp
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

lemma tw_mem (p : TwIdx N) : (zBasis W p.1, yBasis W (partner N p)) ∈ H0Tw W N := by
  rw [LinearMap.mem_ker, cechTw_apply, resYTw_basis, jYN_partner, sub_eq_zero]
  exact resZ_basis W p.1.1 p.1.2

/-- The global section `x^i y^m` of `𝒪(3N·O)`. -/
def twSec (p : TwIdx N) : H0Tw W N := ⟨_, tw_mem W N p⟩

/-- A cocycle's `D₊(Z)`-component is supported on `TwIdx`. -/
lemma repr_eq_zero_of_mem {f : ZRing W} {g : YRing W} (h : resZ W f = resYTw W N g)
    (p : ℕ × Fin 3) (hp : ¬ p.1 + (p.2 : ℕ) ≤ N) : (zBasis W).repr f p = 0 := by
  have hr := congrArg (ovBasis W).repr h
  rw [repr_resZ, repr_resYTw] at hr
  have := congrArg (fun c => c (jZ p)) hr
  simp only at this
  rw [Finsupp.mapDomain_apply jZ_injective] at this
  rw [this]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨⟨e, j⟩, hq⟩
  obtain ⟨m, i⟩ := p
  simp only [jYN, jZ, Prod.mk.injEq] at hq
  obtain ⟨h1, rfl⟩ := hq
  simp only at hp
  omega

lemma fst_injective_on : ∀ a b : H0Tw W N, (a : ZRing W × YRing W).1 = (b : ZRing W × YRing W).1 →
    a = b := by
  rintro ⟨⟨f, g⟩, hfg⟩ ⟨⟨f', g'⟩, hfg'⟩ h
  simp only at h
  subst h
  rw [LinearMap.mem_ker, cechTw_apply, sub_eq_zero] at hfg hfg'
  have : g = g' := resYTw_injective W N (hfg.symm.trans hfg')
  subst this; rfl

/-- The `D₊(Z)`-coordinates of a global section. -/
def h0TwCoord : H0Tw W N →ₗ[k] (TwIdx N →₀ k) :=
  Finsupp.lsubtypeDomain _ ∘ₗ (zBasis W).repr.toLinearMap ∘ₗ LinearMap.fst k _ _ ∘ₗ
    (H0Tw W N).subtype

lemma twSec_fst (p : TwIdx N) : ((twSec W N p : H0Tw W N) : ZRing W × YRing W).1 = zBasis W p.1 :=
  rfl

lemma twSec_lc_fst (c : TwIdx N →₀ k) :
    ((Finsupp.linearCombination k (twSec W N) c : H0Tw W N) : ZRing W × YRing W).1 =
      Finsupp.linearCombination k (zBasis W) (Finsupp.mapDomain Subtype.val c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Submodule.coe_add, Prod.fst_add, ha, hb, Finsupp.mapDomain_add, map_add]
  | single p c =>
    rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, Submodule.coe_smul, Prod.smul_fst, twSec_fst]

/-- **`H⁰(E_W, 𝒪(3N·O))` is free, with basis `x^i y^m`, `m + i ≤ N`.** -/
def h0TwBasis : Module.Basis (TwIdx N) k (H0Tw W N) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofLinear (h0TwCoord W N)
      (Finsupp.linearCombination k (twSec W N))
      (by
        refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
        ext q
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
          Finsupp.linearCombination_single, one_smul, h0TwCoord, Submodule.subtype_apply,
          LinearMap.fst_apply, LinearEquiv.coe_coe,
          twSec_fst, Module.Basis.repr_self, LinearMap.id_coe, id_eq]
        change (Finsupp.subtypeDomain _ (Finsupp.single (↑p) 1)) q = _
        rw [Finsupp.subtypeDomain_apply, Finsupp.single_apply, Finsupp.single_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl)
      (by
        refine LinearMap.ext fun a => fst_injective_on W N _ _ ?_
        obtain ⟨⟨f, g⟩, hfg⟩ := a
        have hm : resZ W f = resYTw W N g := by
          rw [LinearMap.mem_ker, cechTw_apply, sub_eq_zero] at hfg; exact hfg
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
        rw [twSec_lc_fst]
        apply (zBasis W).repr.injective
        rw [Module.Basis.repr_linearCombination]
        ext p
        by_cases hp : p.1 + (p.2 : ℕ) ≤ N
        · rw [show p = (⟨p, hp⟩ : TwIdx N).1 from rfl,
            Finsupp.mapDomain_apply Subtype.val_injective]
          rfl
        · rw [Finsupp.mapDomain_notin_range, repr_eq_zero_of_mem W N hm p hp]
          rintro ⟨q, rfl⟩; exact hp q.2))

/-- `TwIdx N ≃ Fin (N+1) ⊕ Fin N ⊕ Fin (N-1)` for `N ≥ 1`: the sections `y^m`, `x y^m`, `x² y^m`. -/
def twIdxEquiv (hN : 1 ≤ N) : TwIdx N ≃ Fin (N + 1) ⊕ Fin N ⊕ Fin (N - 1) where
  toFun p :=
    if h0 : (p.1.2 : ℕ) = 0 then Sum.inl ⟨p.1.1, by have := p.2; omega⟩
    else if h1 : (p.1.2 : ℕ) = 1 then Sum.inr (Sum.inl ⟨p.1.1, by have := p.2; omega⟩)
    else Sum.inr (Sum.inr ⟨p.1.1, by have := p.2; have := p.1.2.isLt; omega⟩)
  invFun
    | Sum.inl m => ⟨(m, 0), by have := m.isLt; simp <;> omega⟩
    | Sum.inr (Sum.inl m) => ⟨(m, 1), by have := m.isLt; simp <;> omega⟩
    | Sum.inr (Sum.inr m) => ⟨(m, 2), by have := m.isLt; simp <;> omega⟩
  left_inv := by
    rintro ⟨⟨m, i⟩, hp⟩
    have hi := i.isLt
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, dite_true]
      exact Subtype.ext (Prod.ext rfl (Fin.ext h0.symm))
    · by_cases h1 : (i : ℕ) = 1
      · simp only [h1, dite_true]
        exact Subtype.ext (Prod.ext rfl (Fin.ext h1.symm))
      · simp only [h0, h1, dite_false]
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp; omega)))
  right_inv := by
    rintro (m | m | m) <;> simp

/-- **`H⁰(E_W, 𝒪(3N·O))` has rank `3N`** for `N ≥ 1`. -/
theorem h0Tw_card (hN : 1 ≤ N) :
    Nat.card (TwIdx N) = 3 * N := by
  rw [Nat.card_congr (twIdxEquiv N hN)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- **The input for VAR2 with `L = 𝒪(3N·O)`.** `H¹ = 0`, and `H⁰` is free with an explicit basis
of `3N` sections. So `λ(L) = det H⁰` is a free line. -/
theorem universalWeierstrass_twist (hN : 1 ≤ N) :
    Subsingleton (H1Tw W N) ∧ Nat.card (TwIdx N) = 3 * N ∧
      ∀ p : TwIdx N, ((h0TwBasis W N p : H0Tw W N) : ZRing W × YRing W) =
        (zBasis W p.1, yBasis W (partner N p)) :=
  ⟨h1Tw_subsingleton W N hN, h0Tw_card N hN, fun p => by
    simp [h0TwBasis, twSec]⟩

end ArithCoh.UniversalWeierstrass
