import RequestProject.Mumford.UniversalWeierstrass.LambdaN

/-!
# `λ(𝒪(n·O)) ≅ λ(𝒪) ⊗ T^{⊗ n(n+1)/2}`, where `T = 𝒪(O)|_O`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

* `restrictIsoZero`: the determinant isomorphism of `0 → 𝒪 → 𝒪(O) → 𝒪(O)|_O → 0`,
  `λ(𝒪(O)) ≃ λ(𝒪) ⊗ 𝒪(O)|_O`. It is built from `H⁰(𝒪) ≅ H⁰(𝒪(O))` and from the connecting
  isomorphism `δ : 𝒪(O)|_O ≅ H¹(𝒪)`.
* `restrictStep n : λ(𝒪((n+1)·O)) ≃ λ(𝒪(n·O)) ⊗ 𝒪((n+1)·O)|_O` for every `n`.
* `mulIso n : T^{⊗(n+1)} ≃ 𝒪((n+1)·O)|_O`, the multiplication of local sections, where
  `T = 𝒪(O)|_O`. By `mulIso_tprod`, for **all** local sections `h₀, …, h_n` of `𝒪(O)` it sends
  `h₀|_O ⊗ ⋯ ⊗ h_n|_O ↦ (h₀ ⋯ h_n)|_O`, so it involves no choice.
* `lamNormal n : λ(𝒪(n·O)) ≃ λ(𝒪) ⊗ T^{⊗ tri n}` with `tri n = n(n+1)/2`. It composes the
  restriction isomorphisms and the inverses of the multiplication isomorphisms.
-/

open Polynomial Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis gen_change Split)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### `N = 0` -/

lemma h0Incl_zero_sec : h0Incl W 0 (h0Sec W 0 ⟨0, by simp [rk]⟩) = h0Sec W 1 ⟨0, by simp [rk]⟩ :=
  rfl

/-- `H⁰(𝒪) ≅ H⁰(𝒪(O))`: both are the constants. -/
def h0InclZeroEquiv : H0N W 0 ≃ₗ[k] H0N W 1 :=
  (h0Basis W 0).equiv (h0Basis W 1) (Equiv.refl _)

lemma h0InclZeroEquiv_eq : (h0InclZeroEquiv W : H0N W 0 →ₗ[k] H0N W 1) = h0Incl W 0 := by
  refine (h0Basis W 0).ext fun j => ?_
  rw [LinearEquiv.coe_coe, h0InclZeroEquiv, Basis.equiv_apply]
  simp only [Equiv.refl_apply, h0Basis_apply]
  have hj : (j : ℕ) < 1 := j.isLt
  have : j = ⟨0, by simp [rk]⟩ := Fin.ext (by simp only; omega)
  subst this
  rfl

/-- The coordinate basis `1` of `H⁰(𝒪)`. -/
def h0bZero : Basis (Fin (finrank k (H0N W 0))) k (H0N W 0) :=
  (h0Basis W 0).reindex (finCongr (finrank_H0N W 0).symm)

/-- The coordinate basis `[x²/y]` of `H¹(𝒪)`. -/
def h1bZero : Basis (Fin (finrank k (H1N W 0))) k (H1N W 0) :=
  (h1NBasis W).reindex ((Equiv.ofUnique Unit (Fin 1)).trans
    (finCongr (finrank_H1N_zero W).symm))

/-- The coordinate generator of `λ(𝒪)`. -/
def lamGen0 : lam W 0 := gen (h1bZero W) (h0bZero W)

/-- Multiplication by `−1`. -/
def negOneEquiv (M : Type*) [AddCommMonoid M] [Module k M] : M ≃ₗ[k] M where
  toFun x := (-1 : k) • x
  invFun x := (-1 : k) • x
  map_add' x y := smul_add _ _ _
  map_smul' c x := by rw [smul_comm]; rfl
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]

/-- **The determinant isomorphism of `0 → 𝒪 → 𝒪(O) → 𝒪(O)|_O → 0`.** The exact sequence is
`0 → H⁰(𝒪) ≅ H⁰(𝒪(O)) → 𝒪(O)|_O ≅ H¹(𝒪) → H¹(𝒪(O)) = 0`, with connecting map `δ`. In coordinates
`δ [x²/y] = −[x²/y]`, so the generator `det(1)` goes to `−det(1) ⊗ [x²/y]^∨ ⊗ [x²/y]`. -/
def restrictIsoZero : lam W (0 + 1) ≃ₗ[k] lam W 0 ⊗[k] QN W 0 :=
  ((genBasis (h1EmptyBasis W 0) (h0b W 0)).equiv
    ((genBasis (h1bZero W) (h0bZero W)).tensorProduct (qBasis W 0))
    (Equiv.prodPUnit (Fin 1)).symm).trans (negOneEquiv _)

lemma restrictIsoZero_lamGen :
    restrictIsoZero W (lamGen W 0) = (-1 : k) • (lamGen0 W ⊗ₜ qGen W 0) := by
  have := (genBasis (h1EmptyBasis W 0) (h0b W 0)).equiv_apply 0
    ((genBasis (h1bZero W) (h0bZero W)).tensorProduct (qBasis W 0))
    (Equiv.prodPUnit (Fin 1)).symm
  simp only [ArithCoh.Infrastructure.genBasis_apply, Equiv.prodPUnit_symm_apply,
    Basis.tensorProduct_apply, qBasis_apply] at this
  unfold lamGen
  rw [restrictIsoZero, LinearEquiv.trans_apply, this]
  rfl

/-! ### All restriction steps -/

/-- **The determinant isomorphism of the restriction sequence**
`0 → 𝒪(n·O) → 𝒪((n+1)·O) → 𝒪((n+1)·O)|_O → 0`, for every `n`. -/
def restrictStep : (n : ℕ) → lam W (n + 1) ≃ₗ[k] lam W n ⊗[k] QN W n
  | 0 => restrictIsoZero W
  | n + 1 => restrictIso W n

/-! ### `T = 𝒪(O)|_O` and the multiplication isomorphisms -/

/-- `T = 𝒪(O)|_O`. -/
abbrev TO := QN W 0

lemma prod_mem_Mtw (n : ℕ) (h : Fin (n + 1) → Mtw W 1) :
    (∏ i, (h i : OvRing W)) ∈ Mtw W (n + 1) ∧
      lc W (n + 1) (∏ i, (h i : OvRing W)) = ∏ i, lc W 1 (h i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    exact ⟨(h 0).2, by push_cast; rfl⟩
  | succ n ih =>
    have hp : ∏ i, (h i : OvRing W) =
        (∏ i : Fin (n + 1), (h i.castSucc : OvRing W)) * h (Fin.last _) :=
      Fin.prod_univ_castSucc _
    have hq : ∏ i, lc W 1 (h i) =
        (∏ i : Fin (n + 1), lc W 1 (h i.castSucc)) * lc W 1 (h (Fin.last _)) :=
      Fin.prod_univ_castSucc _
    rw [hp, hq]
    obtain ⟨h1, h2⟩ := ih (fun i => h (Fin.castSucc i))
    have hF : (∏ i : Fin (n + 1), (h (Fin.castSucc i) : OvRing W)) ∈ Fil W ((n + 1 : ℕ) : ℤ) :=
      (Mtw_eq_Fil (W := W) (n + 1)) ▸ h1
    have hG : (h (Fin.last (n + 1)) : OvRing W) ∈ Fil W ((1 : ℕ) : ℤ) :=
      (Mtw_eq_Fil (W := W) 1) ▸ (h (Fin.last (n + 1))).2
    have hm := mul_mem_Fil hF hG
    have hl := lc_mul hF hG
    refine ⟨?_, ?_⟩
    · rw [Mtw_eq_Fil]; push_cast at hm ⊢; convert hm using 2
    · push_cast at hl h2 ⊢
      rw [show (n : ℤ) + 1 + 1 = (n + 1) + 1 by ring, hl, h2]

/-- The basis `qGen 0^{⊗(n+1)}` of `T^{⊗(n+1)}`. -/
def tPowBasis (m : ℕ) : Basis (Fin m → Unit) k (⨂[k]^m (TO W)) :=
  Basis.piTensorProduct (fun _ => qBasis W 0)

lemma tPowBasis_apply (m : ℕ) (p : Fin m → Unit) :
    tPowBasis W m p = tprod k (fun _ => qGen W 0) := by
  rw [tPowBasis, Basis.piTensorProduct_apply]
  simp

/-- **Multiplication of local sections** `T^{⊗(n+1)} ≃ 𝒪((n+1)·O)|_O`. -/
def mulIso (n : ℕ) : ⨂[k]^(n + 1) (TO W) ≃ₗ[k] QN W n :=
  (tPowBasis W (n + 1)).equiv (qBasis W n) (Equiv.equivPUnit _)

lemma mulIso_gen (n : ℕ) : mulIso W n (tprod k (fun _ => qGen W 0)) = qGen W n := by
  rw [← tPowBasis_apply W (n + 1) (fun _ => ()), mulIso, Basis.equiv_apply, qBasis_apply]

/-- **`mulIso` is the product of local sections, with no choice**: for all local sections
`h₀, …, h_n` of `𝒪(O)` near `O`, `h₀|_O ⊗ ⋯ ⊗ h_n|_O ↦ (h₀ ⋯ h_n)|_O`. -/
theorem mulIso_tprod (n : ℕ) (h : Fin (n + 1) → Mtw W 1) :
    mulIso W n (tprod k (fun i => (Submodule.Quotient.mk (h i) : TO W))) =
      Submodule.Quotient.mk ⟨∏ i, (h i : OvRing W), (prod_mem_Mtw W n h).1⟩ := by
  have e : (fun i => (Submodule.Quotient.mk (h i) : TO W)) =
      fun i => lc W 1 (h i) • qGen W 0 := by
    funext i
    have := mk_eq_smul_qGen W 0 (h i)
    push_cast at this
    exact this
  rw [e, MultilinearMap.map_smul_univ, map_smul, mulIso_gen, mk_eq_smul_qGen]
  congr 1
  have := (prod_mem_Mtw W n h).2
  push_cast at this ⊢
  rw [this]

/-! ### The normal form of `λ` -/

/-- `tri n = 0 + 1 + ⋯ + n`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri, mul_add, ih]; ring

/-- `λ(𝒪) ≃ λ(𝒪) ⊗ T^{⊗0}`. -/
def lamNormalZero : lam W 0 ≃ₗ[k] lam W 0 ⊗[k] ⨂[k]^0 (TO W) :=
  (TensorProduct.rid k (lam W 0)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl k _) (PiTensorProduct.isEmptyEquiv (Fin 0)).symm)

/-- **`λ(𝒪(n·O)) ≃ λ(𝒪) ⊗ T^{⊗ n(n+1)/2}`**, composing the restriction isomorphisms with the
inverses of the multiplication isomorphisms. -/
def lamNormal : (n : ℕ) → lam W n ≃ₗ[k] lam W 0 ⊗[k] ⨂[k]^(tri n) (TO W)
  | 0 => lamNormalZero W
  | n + 1 =>
    (restrictStep W n).trans <|
      (TensorProduct.congr (lamNormal n) (mulIso W n).symm).trans <|
        (TensorProduct.assoc k _ _ _).trans <|
          TensorProduct.congr (LinearEquiv.refl k _) TensorPower.mulEquiv

end ArithCoh.UniversalWeierstrass
