import RequestProject.Mumford.UniversalWeierstrass.PairingN

/-!
# VAR2 for `L = 𝒪(n·O)`: `λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

Write `T = 𝒪(O)|_O`. Both sides are brought to the normal form `λ(𝒪)^{⊗2} ⊗ T^{⊗ n(n+1)}`.
* `lamNormal` (`LambdaVar.lean`) gives `λ(𝒪(n·O)) ≃ λ(𝒪) ⊗ T^{⊗ n(n+1)/2}`, using the restriction
  sequences and the multiplication isomorphisms.
* `normIso n : ⟨𝒪(n·O), M⟩ ≃ (M|_O)^{⊗n}`, the norm along `n·O` (`normIso_smul`).
* `fibreIso m : M|_O ≃ T^{⊗(m+2)}` for `M = 𝒪((m+1)·O) ⊗ ω⁻¹`. By `fibreIso_tmul`, it is
  `h|_O ⊗ ψ|_O ↦ ψ(θ)(O) · μ⁻¹(h|_O) ⊗ t₀`, where `t₀ = [x²/y]` is dual to `[x']` (see the
  adjunction in `Adjunction.lean`).
* `powPowEquiv : (T^{⊗b})^{⊗a} ≃ T^{⊗ab}`, canonical for a line `T` (`powPowEquiv_tprod`).
* `var2Iso m : λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩` for `L = 𝒪((m+1)·O)`.
* `var2Iso_gen`: in coordinates it sends `det^{⊗2} ↦ det₀^{⊗2} ⊗ N_{nO}(e_n ⊗ θ^∨)`.
-/

open Polynomial Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The norm along `n·O` -/

/-- **The norm along `n·O`**, `⟨𝒪(n·O), M⟩ ≃ (M|_O)^{⊗n}` (`n ≥ 1`). -/
def normIso {n : ℕ} (hn : 1 ≤ n) : pairingN W n ≃ₗ[k] ⨂[k]^n (fibreO W n) :=
  (pairingBasis W n).equiv (Basis.piTensorProduct fun _ => fibreBasis W hn)
    (Equiv.ofUnique _ _)

lemma normIso_gen {n : ℕ} (hn : 1 ≤ n) :
    normIso W hn (pairingGen W n) = PiTensorProduct.tprod k (fun _ => fibreGen W n) := by
  rw [← basisOfUnique_apply (pairingGen W n) (pairingN_generator W n) (),
    show basisOfUnique (pairingGen W n) (pairingN_generator W n) = pairingBasis W n from rfl,
    normIso, Basis.equiv_apply, Basis.piTensorProduct_apply]
  simp [fibreBasis, basisOfUnique_apply]

lemma one_tmul_smul_m0 (n : ℕ) (g : YRing W) :
    (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (g • m0 W n) = zeroSectionHom W g • fibreGen W n := by
  rw [TensorProduct.tmul_smul, fibreGen]
  have hg : (g • ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0 W n)) =
      (Ideal.Quotient.mk (IO W ^ 1) g) • ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0 W n) := rfl
  have hm : Ideal.Quotient.mk (IO W ^ 1) g =
      algebraMap k (YRing W ⧸ IO W ^ 1) (zeroSectionHom W g) := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, pow_one, IO, RingHom.mem_ker, map_sub,
      AlgHom.commutes]
    simp
  rw [hg, hm, algebraMap_smul]

/-- **The norm along `n·O` involves no choice**: for every local generator `g · (e_n ⊗ θ^∨)` of
`M` at `O`, `N_{nO}(m) ↦ (m|_O)^{⊗n}`. -/
theorem normIso_smul {n : ℕ} (hn : 1 ≤ n) (g : YRing W) :
    normIso W hn (pairingOf (nODiv W n) (g • m0 W n)) =
      PiTensorProduct.tprod k (fun _ => (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (g • m0 W n)) := by
  have hN : Algebra.norm k (Ideal.Quotient.mk (nODiv W n).J g) = zeroSectionHom W g ^ n :=
    norm_nODiv W n g
  rw [pairingOf_smul, hN,
    show pairingOf (nODiv W n) (m0 W n) = pairingGen W n from rfl, map_smul, normIso_gen,
    one_tmul_smul_m0, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### `M|_O ≅ T^{⊗(m+2)}` -/

lemma lc_zero_resY (g : YRing W) : lc W 0 (resY W g) = zeroSectionHom W g := by
  rw [lc_apply, show wtIdx 0 = ((0 : ℤ), (0 : Fin 3)) by
    have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h, repr_resY_zero,
    ← zeroSectionHom_eq_repr]

/-- `M|_O` in coordinates: `h|_O ⊗ ψ|_O = ψ(θ)(O) · lc(h) · (e ⊗ θ^∨)|_O`. -/
lemma fibre_tmul (m : ℕ) (h : MtwY W (m + 1)) (ψ : ωYinv W) :
    (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (h ⊗ₜ[YRing W] ψ) =
      (zeroSectionHom W (ωinvTriv W ψ) * lc W ((m + 1 : ℕ) : ℤ) h) • fibreGen W (m + 1) := by
  have hj : 1 ≤ m + 1 := by omega
  apply (restrictEquiv W (m + 1) 1).injective
  apply topCoordQ_injective W hj
  have hsm : ∀ (c : k) (x : fibreO W (m + 1)),
      restrictEquiv W (m + 1) 1 (c • x) = c • restrictEquiv W (m + 1) 1 x := fun c x => by
    rw [← algebraMap_smul (YRing W) c x, map_smul, algebraMap_smul]
  rw [hsm, LinearMap.map_smul_of_tower]
  rw [show (1 : YRing W ⧸ IO W ^ 1) = Ideal.Quotient.mk _ 1 from (map_one _).symm,
    fibreGen, show (1 : YRing W ⧸ IO W ^ 1) = Ideal.Quotient.mk _ 1 from (map_one _).symm,
    restrictEquiv_tmul, restrictEquiv_tmul, one_smul, one_smul, trivM_tmul, trivM_m0,
    topCoordQ_mk, topCoordQ_mk]
  funext i
  rw [Subsingleton.elim i 0]
  simp only [topCoord, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, smul_YOv, eN,
    Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.cast_zero, sub_zero, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one]
  rw [← lc_apply]
  have hF : (h : OvRing W) ∈ Fil W ((m + 1 : ℕ) : ℤ) := mem_MtwY.mp h.2
  have := lc_mul (resY_mem_Fil W (ωinvTriv W ψ)) hF
  rw [zero_add] at this
  rw [this, lc_zero_resY]

/-- **`M|_O ≃ T^{⊗(m+2)}`** for `M = 𝒪((m+1)·O) ⊗ ω⁻¹`. -/
def fibreIso (m : ℕ) : fibreO W (m + 1) ≃ₗ[k] ⨂[k]^(m + 1 + 1) (TO W) :=
  (fibreBasis W (by omega : 1 ≤ m + 1)).equiv (tPowBasis W (m + 1 + 1)) (Equiv.ofUnique _ _)

lemma fibreIso_gen (m : ℕ) : fibreIso W m (fibreGen W (m + 1)) = PiTensorProduct.tprod k (fun _ => qGen W 0) := by
  rw [← basisOfUnique_apply (fibreGen W (m + 1)) (fibreO_generator W (by omega)) (),
    show basisOfUnique (fibreGen W (m + 1)) (fibreO_generator W (by omega)) =
      fibreBasis W (by omega : 1 ≤ m + 1) from rfl, fibreIso, Basis.equiv_apply, tPowBasis_apply]

lemma fin_append_const {α : Type*} {a b : ℕ} (x : α) :
    Fin.append (fun _ : Fin a => x) (fun _ : Fin b => x) = fun _ => x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma mulEquiv_const (a b : ℕ) (t : TO W) :
    TensorPower.mulEquiv (PiTensorProduct.tprod k (fun _ : Fin a => t) ⊗ₜ[k]
      PiTensorProduct.tprod k (fun _ : Fin b => t)) = PiTensorProduct.tprod k (fun _ => t) := by
  rw [TensorPower.mulEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  rcases h : finSumFinEquiv.symm i <;> simp [h]

lemma mulIso_symm_gen (n : ℕ) :
    (mulIso W n).symm (qGen W n) = PiTensorProduct.tprod k (fun _ => qGen W 0) := by
  rw [LinearEquiv.symm_apply_eq, mulIso_gen]

/-- The generator `t₀ = [x²/y]` of `T`, dual to `[x']` (see `Adjunction.lean`). -/
abbrev t₀ : TO W := qGen W 0

/-- **`fibreIso` in intrinsic terms**: for every local section `h` of `𝒪((m+1)·O)` and every `ψ`
of `ω⁻¹`, `(h ⊗ ψ)|_O ↦ ψ(θ)(O) · μ⁻¹(h|_O) ⊗ t₀`. -/
theorem fibreIso_tmul (m : ℕ) (h : MtwY W (m + 1)) (ψ : ωYinv W) :
    fibreIso W m ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (h ⊗ₜ[YRing W] ψ)) =
      zeroSectionHom W (ωinvTriv W ψ) •
        TensorPower.mulEquiv ((mulIso W m).symm (Submodule.Quotient.mk ⟨(h : OvRing W), h.2⟩) ⊗ₜ
          PiTensorProduct.tprod k (fun _ : Fin 1 => t₀ W)) := by
  rw [fibre_tmul, map_smul, fibreIso_gen, mk_eq_smul_qGen, map_smul,
    mulIso_symm_gen, ← TensorProduct.smul_tmul', map_smul,
    smul_smul, mulEquiv_const]
  have : (lc W ((m + 1 : ℕ) : ℤ)) (h : OvRing W) = (lc W ((m : ℤ) + 1)) (h : OvRing W) := by
    push_cast; rfl
  rw [this]

/-! ### `(T^{⊗b})^{⊗a} ≃ T^{⊗ab}` -/

/-- **`(T^{⊗b})^{⊗a} ≃ T^{⊗ab}`** for the line `T`. -/
def powPowEquiv (a b : ℕ) : ⨂[k]^a (⨂[k]^b (TO W)) ≃ₗ[k] ⨂[k]^(a * b) (TO W) :=
  (Basis.piTensorProduct fun _ => tPowBasis W b).equiv (tPowBasis W (a * b)) (Equiv.ofUnique _ _)

lemma powPowEquiv_gen (a b : ℕ) :
    powPowEquiv W a b (PiTensorProduct.tprod k (fun _ => PiTensorProduct.tprod k (fun _ => qGen W 0))) =
      PiTensorProduct.tprod k (fun _ => qGen W 0) := by
  have e1 : PiTensorProduct.tprod k (fun _ : Fin a => PiTensorProduct.tprod k (fun _ : Fin b => qGen W 0)) =
      (Basis.piTensorProduct fun _ : Fin a => tPowBasis W b) (fun _ _ => ()) := by
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    rw [tPowBasis_apply]
  rw [e1, powPowEquiv, Basis.equiv_apply, tPowBasis_apply]

/-! ### The normal form of the pairing -/

lemma two_tri_succ (m : ℕ) : (m + 1) * (m + 1 + 1) = tri (m + 1) + tri (m + 1) := by
  have := two_mul_tri (m + 1); omega

/-- **`⟨𝒪(n·O), 𝒪(n·O) ⊗ ω⁻¹⟩ ≃ T^{⊗ n(n+1)}`** (`n = m + 1`). -/
def pairingNormal (m : ℕ) : pairingN W (m + 1) ≃ₗ[k] ⨂[k]^(tri (m + 1) + tri (m + 1)) (TO W) :=
  (normIso W (by omega : 1 ≤ m + 1)).trans <|
    (PiTensorProduct.congr fun _ => fibreIso W m).trans <|
      (powPowEquiv W (m + 1) (m + 1 + 1)).trans (TensorPower.cast k (TO W) (two_tri_succ m))

lemma pairingNormal_gen (m : ℕ) :
    pairingNormal W m (pairingGen W (m + 1)) = PiTensorProduct.tprod k (fun _ => qGen W 0) := by
  rw [pairingNormal, LinearEquiv.trans_apply, normIso_gen, LinearEquiv.trans_apply,
    PiTensorProduct.congr_tprod]
  simp only [fibreIso_gen]
  rw [LinearEquiv.trans_apply, powPowEquiv_gen, TensorPower.cast_tprod]
  rfl

/-! ### `λ` on coordinates -/

lemma lamNormal_succ (n : ℕ) : lamNormal W (n + 1) =
    (restrictStep W n).trans ((TensorProduct.congr (lamNormal W n) (mulIso W n).symm).trans
      ((TensorProduct.assoc k _ _ _).trans
        (TensorProduct.congr (LinearEquiv.refl k _) TensorPower.mulEquiv))) := rfl

lemma lamNormal_gen (n : ℕ) :
    lamNormal W (n + 1) (lamGen W n) =
      (-1 : k) • (lamGen0 W ⊗ₜ PiTensorProduct.tprod k (fun _ => qGen W 0)) := by
  induction n with
  | zero =>
    change TensorProduct.congr (LinearEquiv.refl k _) TensorPower.mulEquiv
      (TensorProduct.assoc k _ _ _ (TensorProduct.congr (lamNormal W 0) (mulIso W 0).symm
        (restrictStep W 0 (lamGen W 0)))) = _
    have h0 : lamNormal W 0 (lamGen0 W) =
        lamGen0 W ⊗ₜ PiTensorProduct.tprod k (fun _ : Fin (tri 0) => qGen W 0) := by
      change TensorProduct.congr (LinearEquiv.refl k _) (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
        ((TensorProduct.rid k (lam W 0)).symm (lamGen0 W)) = _
      rw [TensorProduct.rid_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        PiTensorProduct.isEmptyEquiv_symm_apply, one_smul]
      congr 1
      congr 1
      funext i
      exact (show Fin 0 from i).elim0
    rw [show restrictStep W 0 = restrictIsoZero W from rfl, restrictIsoZero_lamGen, map_smul,
      TensorProduct.congr_tmul, mulIso_symm_gen, h0, map_smul,
      TensorProduct.assoc_tmul, map_smul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      mulEquiv_const]
    rfl
  | succ n ih =>
    change TensorProduct.congr (LinearEquiv.refl k _) TensorPower.mulEquiv
      (TensorProduct.assoc k _ _ _ (TensorProduct.congr (lamNormal W (n + 1)) (mulIso W (n + 1)).symm
        (restrictStep W (n + 1) (lamGen W (n + 1))))) = _
    rw [show restrictStep W (n + 1) = restrictIso W n from rfl, restrictIso_lamGen,
      TensorProduct.congr_tmul, ih, mulIso_symm_gen, ← TensorProduct.smul_tmul', map_smul,
      TensorProduct.assoc_tmul, map_smul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, mulEquiv_const]
    rfl

/-! ### VAR2 -/

/-- **VAR2 for `L = 𝒪(n·O)`** (`n = m + 1`): `λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩`. -/
def var2Iso (m : ℕ) :
    lam W (m + 1) ⊗[k] lam W (m + 1) ≃ₗ[k] (lam W 0 ⊗[k] lam W 0) ⊗[k] pairingN W (m + 1) :=
  (TensorProduct.congr (lamNormal W (m + 1)) (lamNormal W (m + 1))).trans <|
    (TensorProduct.tensorTensorTensorComm k _ _ _ _).trans <|
      (TensorProduct.congr (LinearEquiv.refl k _) TensorPower.mulEquiv).trans <|
        TensorProduct.congr (LinearEquiv.refl k _) (pairingNormal W m).symm

/-- **VAR2 in coordinates**: `det^{⊗2} ↦ det₀^{⊗2} ⊗ N_{nO}(e_n ⊗ θ^∨)`. -/
theorem var2Iso_gen (m : ℕ) :
    var2Iso W m (lamGen W m ⊗ₜ lamGen W m) =
      (lamGen0 W ⊗ₜ lamGen0 W) ⊗ₜ pairingGen W (m + 1) := by
  simp only [var2Iso, LinearEquiv.trans_apply, TensorProduct.congr_tmul, lamNormal_gen,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
    TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.refl_apply, smul_smul]
  rw [TensorPower.mulEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod, show (fun i => Sum.elim (fun _ : Fin (tri (m + 1)) => qGen W 0)
      (fun _ : Fin (tri (m + 1)) => qGen W 0) (finSumFinEquiv.symm i)) = fun _ => qGen W 0 by
        funext i; rcases finSumFinEquiv.symm i <;> rfl,
    ← pairingNormal_gen W m, LinearEquiv.symm_apply_apply]
  norm_num

end ArithCoh.UniversalWeierstrass
