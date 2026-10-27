import RequestProject.Mumford.UniversalWeierstrass.RestrictNeg
import RequestProject.Mumford.UniversalWeierstrass.PairingG
import RequestProject.Mumford.UniversalWeierstrass.Var2
import RequestProject.Infrastructure.LineDual

/-!
# VAR2 for `L = 𝒪(−m·O)`, `m ≥ 1`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §33 and the committed receipt.

Write `S = 𝒪(−O)|_O` (the conormal line of `O`).
* `restrictNeg_lamNegGen`: on reference generators, the determinant isomorphism of
  `0 → 𝒪(−(m+1)·O) → 𝒪(−m·O) → 𝒪(−m·O)|_O → 0` is `det ↦ (−1)^{m+1} det ⊗ [e_{−m}]`
  (`h1NegBasis_det_h1Ad` computes the sign).
* `mulS j : S^{⊗j} ≃ 𝒪(−j·O)|_O`, the product of local sections (`mulS_tprod`).
* `lamNormalNeg m : λ(𝒪) ≃ λ(𝒪(−(m+1)·O)) ⊗ S^{⊗ m(m+1)/2}`, composing `restrictNegZero`,
  `restrictNeg` and `mulS`.
* `normIsoG`: `N_{jO}(M) ≃ (M|_O)^{⊗j}` for `M = 𝒪(w·O) ⊗ ω⁻¹`, any `w ∈ ℤ` (`normIsoG_smul`).
* `fibreIsoG : M|_O ≃ 𝒪((w+1)·O)|_O`, `(h ⊗ ψ)|_O ↦ ψ(θ)(O) · [h · t]`, `t` the weight-one
  monomial (`fibreIsoG_tmul`).
* `pairingNormalNeg m : N_{(m+1)O}(𝒪(−(m+1)·O) ⊗ ω⁻¹) ≃ S^{⊗ m(m+1)}`.
* `var2NegRaw m : λ(𝒪)^{⊗2} ≃ λ(L)^{⊗2} ⊗ N_{(m+1)O}(L ⊗ ω⁻¹)`, `L = 𝒪(−(m+1)·O)`.
* **`var2Neg m : λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩`**, where in the norm convention
  `⟨𝒪(−D), M⟩ = N_D(M|_D)^∨` (`pairNeg`). It is `var2NegRaw` transposed (`transposeLine`,
  `Infrastructure/LineDual.lean`). `var2Neg_gen`: `det^{⊗2} ↦ det₀^{⊗2} ⊗ N_{(m+1)O}(e ⊗ θ^∨)^∨`.
-/

open Polynomial Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis gen_change Split Basis_det_mul_det lineEquiv
  lineEquiv_apply linePowBasis linePowBasis_apply powPowLine powPowLine_tprod mulEquiv_tprod_const
  transposeLine transposeLine_apply)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The sign between the adapted and the reference basis -/

lemma negIdx_eq_iff (m : ℕ) (hm : 1 ≤ m) (i : Fin (m + 1)) :
    wtIdx (-(m : ℤ)) = wtIdx (negWt i) ↔ i = Fin.last m := by
  constructor
  · intro h
    have h' : wtIdx (negWt (Fin.last m)) = wtIdx (negWt i) := by
      rw [Fin.val_last, negWt_last m hm]; exact h
    exact (negIdx_inj h').symm
  · rintro rfl; rw [Fin.val_last, negWt_last m hm]

lemma negIdx_castSucc_iff (m : ℕ) (l : Fin m) (i : Fin (m + 1)) :
    wtIdx (negWt l) = wtIdx (negWt i) ↔ i = l.castSucc := by
  constructor
  · intro h
    have h' : wtIdx (negWt (l.castSucc : Fin (m + 1))) = wtIdx (negWt i) := by
      rw [Fin.val_castSucc]; exact h
    exact (negIdx_inj h').symm
  · rintro rfl; rw [Fin.val_castSucc]

/-- **The adapted basis has determinant `(−1)^{m+1}`** against the reference basis: it is
`(δ[e_{−m}], ℓ₀, …, ℓ_{m−1}) = (−[e_{−m}], [e_{w₀}], …)`, a cyclic shift with one sign. -/
theorem h1NegBasis_det_h1Ad (m : ℕ) (hm : 1 ≤ m) :
    (h1NegBasis W (by omega : 1 ≤ m + 1)).det (h1AdBasis W m hm) = (-1) ^ (m + 1) := by
  have h1 : 1 ≤ m + 1 := by omega
  set e := finCongr (finrank_H1Neg W h1)
  set v := h1AdBasis W m hm
  rw [Basis.det_apply, ← Matrix.det_reindex_self e]
  have hent : ∀ i j, Matrix.reindex e e ((h1NegBasis W h1).toMatrix v) i j =
      h1CoordQ W (m + 1) h1 (v (e.symm j)) i := by
    intro i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, h1NegBasis_repr,
      Equiv.apply_symm_apply]
  have hFQ := finrank_FQw W (-(m : ℤ))
  have hsplit := (splitNeg W m hm).finrank_eq (fqTop W (-(m : ℤ)))
  have h0 : ∀ i, h1CoordQ W (m + 1) h1 (v (e.symm 0)) i = if i = Fin.last m then -1 else 0 := by
    intro i
    have : Fin.cast hsplit (e.symm 0) = Fin.castAdd m ⟨0, by omega⟩ := Fin.ext (by simp [e])
    rw [show v (e.symm 0) = _ from Split.top_apply _ _ _, this, Fin.append_left,
      Function.comp_apply, fqTop_apply, fqGen, deltaNeg_mk, map_neg, h1CoordQ_mk, Pi.neg_apply,
      h1Coord_basis]
    by_cases hi : i = Fin.last m
    · rw [if_pos ((negIdx_eq_iff m hm i).mpr hi), if_pos hi]
    · rw [if_neg (fun h => hi ((negIdx_eq_iff m hm i).mp h)), if_neg hi, neg_zero]
  have hs : ∀ i (l : Fin m), h1CoordQ W (m + 1) h1 (v (e.symm l.succ)) i =
      if i = l.castSucc then 1 else 0 := by
    intro i l
    have : Fin.cast hsplit (e.symm l.succ) =
        Fin.natAdd (finrank k (FQ W (-(m : ℤ)))) l := Fin.ext (by simp [e, hFQ]; omega)
    rw [show v (e.symm l.succ) = _ from Split.top_apply _ _ _, this, Fin.append_right]
    show h1CoordQ W (m + 1) h1 (Submodule.Quotient.mk (ovBasis W (wtIdx (negWt l)))) i = _
    rw [h1CoordQ_mk, h1Coord_basis]
    by_cases hi : i = l.castSucc
    · rw [if_pos ((negIdx_castSucc_iff m l i).mpr hi), if_pos hi]
    · rw [if_neg (fun h => hi ((negIdx_castSucc_iff m l i).mp h)), if_neg hi]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc]
  simp only [hent, h0]
  rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (Fin.castSucc_lt_last i).ne]; ring),
    zero_add, if_true, Fin.succAbove_last]
  have hI : (Matrix.of fun (a b : Fin m) =>
      h1CoordQ W (m + 1) h1 (v (e.symm b.succ)) a.castSucc) = 1 := by
    ext a b
    rw [Matrix.of_apply, hs, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Fin.castSucc_injective _ h)), if_neg hab]
  have hsub : (Matrix.reindex e e ((h1NegBasis W h1).toMatrix v)).submatrix Fin.castSucc Fin.succ =
      1 := by
    rw [← hI]; ext a b; rw [Matrix.submatrix_apply, hent, Matrix.of_apply]
  rw [hsub, Matrix.det_one, Fin.val_last]
  ring

/-- **The restriction step on reference generators**:
`det(𝒪(−m·O)) ↦ (−1)^{m+1} det(𝒪(−(m+1)·O)) ⊗ [e_{−m}]`. -/
theorem restrictNeg_lamNegGen (m : ℕ) (hm : 1 ≤ m) :
    restrictNeg W m hm (lamNegGen W hm) =
      ((-1 : k) ^ (m + 1)) • (lamNegGen W (by omega : 1 ≤ m + 1) ⊗ₜ fqGen W (-(m : ℤ))) := by
  have h1 : 1 ≤ m + 1 := by omega
  have hd := Basis_det_mul_det (h1NegBasis W h1) (h1AdBasis W m hm)
  rw [h1NegBasis_det_h1Ad] at hd
  have hd' : (h1AdBasis W m hm).det (h1NegBasis W h1) = (-1) ^ (m + 1) := by
    have hsq : ((-1 : k) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (-1 : k) ^ (m + 1) * hd - (h1AdBasis W m hm).det (h1NegBasis W h1) * hsq
  rw [lamNegGen, restrictNeg_ref, gen_change (h1NegBasis W h1) (h1AdBasis W m hm)
    (h0NegBasis W h1) (h0NegBasis W h1), Basis.det_self, one_mul, hd', TensorProduct.smul_tmul']
  rfl

/-! ### `S^{⊗j} ≃ 𝒪(−j·O)|_O` -/

/-- `S = 𝒪(−O)|_O`, the conormal line of `O`. -/
abbrev SO := FQ W (-1)

lemma one_mem_Fil_zero : (1 : OvRing W) ∈ Fil W 0 ∧ lc W 0 1 = 1 := by
  have h1 : (1 : OvRing W) = ovBasis W (wtIdx 0) := by
    rw [show wtIdx 0 = ((0 : ℤ), (0 : Fin 3)) by
      have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h, ovBasis_apply, ovY_zero]
    simp
  rw [h1]
  refine ⟨wtIdx_mem_Fil W 0, ?_⟩
  have := lc_basis (W := W) (wtIdx 0)
  rwa [wt_wtIdx] at this

lemma prod_mem_Fil_neg (j : ℕ) (h : Fin j → Fil W (-1)) :
    (∏ i, (h i : OvRing W)) ∈ Fil W (-(j : ℤ)) ∧
      lc W (-(j : ℤ)) (∏ i, (h i : OvRing W)) = ∏ i, lc W (-1) (h i) := by
  induction j with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero, neg_zero]
    exact one_mem_Fil_zero W
  | succ j ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    obtain ⟨h1, h2⟩ := ih (fun i => h (Fin.castSucc i))
    have hG : (h (Fin.last j) : OvRing W) ∈ Fil W (-1) := (h (Fin.last j)).2
    have hm := mul_mem_Fil h1 hG
    have hl := lc_mul h1 hG
    rw [show -(j : ℤ) + -1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring] at hm hl
    exact ⟨hm, by rw [hl, h2]⟩

/-- **Multiplication of local sections** `S^{⊗j} ≃ 𝒪(−j·O)|_O`. -/
def mulS (j : ℕ) : ⨂[k]^j (SO W) ≃ₗ[k] FQ W (-(j : ℤ)) :=
  lineEquiv (linePowBasis (fqBasis W (-1)) j) (fqBasis W (-(j : ℤ)))

lemma mulS_gen (j : ℕ) : mulS W j (PiTensorProduct.tprod k fun _ => fqGen W (-1)) = fqGen W (-(j : ℤ)) := by
  rw [← fqBasis_apply W (-1) default, ← linePowBasis_apply (fqBasis W (-1)) j default, mulS,
    lineEquiv_apply, fqBasis_apply]

lemma mulS_symm_gen (j : ℕ) : (mulS W j).symm (fqGen W (-(j : ℤ))) = PiTensorProduct.tprod k fun _ => fqGen W (-1) := by
  rw [LinearEquiv.symm_apply_eq, mulS_gen]

/-- **`mulS` is the product of local sections, with no choice**: for local sections `h₁, …, h_j`
of `𝒪(−O)` near `O`, `h₁|_O ⊗ ⋯ ⊗ h_j|_O ↦ (h₁ ⋯ h_j)|_O`. -/
theorem mulS_tprod (j : ℕ) (h : Fin j → Fil W (-1)) :
    mulS W j (PiTensorProduct.tprod k fun i => (Submodule.Quotient.mk (h i) : SO W)) =
      Submodule.Quotient.mk ⟨∏ i, (h i : OvRing W), (prod_mem_Fil_neg W j h).1⟩ := by
  have e : (fun i => (Submodule.Quotient.mk (h i) : SO W)) = fun i => lc W (-1) (h i) • fqGen W (-1) :=
    funext fun i => mk_eq_smul_fqGen W (-1) (h i)
  rw [e, MultilinearMap.map_smul_univ, map_smul, mulS_gen, mk_eq_smul_fqGen, (prod_mem_Fil_neg W j h).2]

/-! ### The normal form of `λ` -/

/-- `𝒪|_O ≃ S^{⊗0}`. -/
def fq0Equiv : FQ W 0 ≃ₗ[k] ⨂[k]^0 (SO W) :=
  lineEquiv (fqBasis W 0) (linePowBasis (fqBasis W (-1)) 0)

lemma fq0Equiv_gen : fq0Equiv W (fqGen W 0) = PiTensorProduct.tprod k fun _ => fqGen W (-1) := by
  rw [← fqBasis_apply W 0 default, fq0Equiv, lineEquiv_apply, linePowBasis_apply, fqBasis_apply]

/-- **`λ(𝒪) ≃ λ(𝒪(−(m+1)·O)) ⊗ S^{⊗ m(m+1)/2}`**, composing the restriction isomorphisms with the
inverses of the multiplication isomorphisms. -/
def lamNormalNeg : (m : ℕ) → lam W 0 ≃ₗ[k] lamNeg W (m + 1) ⊗[k] ⨂[k]^(tri m) (SO W)
  | 0 => (restrictNegZero W).trans (TensorProduct.congr (LinearEquiv.refl k _) (fq0Equiv W))
  | m + 1 =>
    (lamNormalNeg m).trans <|
      (TensorProduct.congr (restrictNeg W (m + 1) (by omega)) (LinearEquiv.refl k _)).trans <|
        (TensorProduct.assoc k _ _ _).trans <|
          TensorProduct.congr (LinearEquiv.refl k _) <|
            (TensorProduct.comm k _ _).trans <|
              (TensorProduct.congr (LinearEquiv.refl k _) (mulS W (m + 1)).symm).trans
                TensorPower.mulEquiv

/-- The accumulated sign. -/
def negSign : ℕ → k
  | 0 => 1
  | m + 1 => negSign m * (-1) ^ (m + 1 + 1)

lemma negSign_mul_self (m : ℕ) : negSign (k := k) m * negSign m = 1 := by
  induction m with
  | zero => simp [negSign]
  | succ m ih =>
    simp only [negSign]
    have : ((-1 : k) ^ (m + 1 + 1)) * (-1) ^ (m + 1 + 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1 : k) ^ (m + 1 + 1)) ^ 2 * ih + this

/-- **`lamNormalNeg` on generators**: `det₀ ↦ ± det(𝒪(−(m+1)·O)) ⊗ s₀^{⊗}`, `s₀ = [e_{−1}]`. -/
theorem lamNormalNeg_gen (m : ℕ) :
    lamNormalNeg W m (lamGen0 W) =
      negSign (k := k) m • (lamNegGen W (by omega : 1 ≤ m + 1) ⊗ₜ PiTensorProduct.tprod k fun _ => fqGen W (-1)) := by
  induction m with
  | zero =>
    change TensorProduct.congr (LinearEquiv.refl k _) (fq0Equiv W) (restrictNegZero W (lamGen0 W)) = _
    rw [restrictNegZero_ref, TensorProduct.congr_tmul, LinearEquiv.refl_apply, fq0Equiv_gen,
      negSign, one_smul]
    rfl
  | succ m ih =>
    change TensorProduct.congr (LinearEquiv.refl k _) ((TensorProduct.comm k _ _).trans
      ((TensorProduct.congr (LinearEquiv.refl k _) (mulS W (m + 1)).symm).trans
        TensorPower.mulEquiv)) (TensorProduct.assoc k _ _ _
          (TensorProduct.congr (restrictNeg W (m + 1) (by omega)) (LinearEquiv.refl k _)
            (lamNormalNeg W m (lamGen0 W)))) = _
    rw [ih, map_smul, TensorProduct.congr_tmul, restrictNeg_lamNegGen, LinearEquiv.refl_apply,
      ← TensorProduct.smul_tmul']
    simp only [map_smul, TensorProduct.assoc_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.trans_apply, TensorProduct.comm_tmul, mulS_symm_gen, mulEquiv_tprod_const,
      smul_smul, negSign]
    rfl

/-! ### `M|_O` for `M = 𝒪(w·O) ⊗ ω⁻¹` -/

/-- `M|_O`. -/
abbrev fibreG (w : ℤ) := (YRing W ⧸ IO W ^ 1) ⊗[YRing W] MG W w

/-- The local generator restricted to `O`. -/
def fibreGenG (w : ℤ) : fibreG W w := (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0G W w

theorem fibreG_generator (w : ℤ) (f : fibreG W w) : ∃! c : k, f = c • fibreGenG W w := by
  have hb := restrictG_generator W w 1
  obtain ⟨b, rfl⟩ := hb.2 f
  have hb1 : b = (onoBasis W 1).repr b 0 • (1 : YRing W ⧸ IO W ^ 1) := by
    conv_lhs => rw [← (onoBasis W 1).sum_repr b]
    rw [Fin.sum_univ_one, onoBasis_apply, Fin.val_zero, onoFun_zero, map_one]
  refine ⟨(onoBasis W 1).repr b 0, ?_, fun c hc => ?_⟩
  · simp only [mulBy_apply, fibreGenG]
    conv_lhs => rw [hb1]
    rw [smul_assoc, one_smul]
  · have hbc : b = c • (1 : YRing W ⧸ IO W ^ 1) := by
      apply hb.1
      have hc' : b • ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0G W w) = c • fibreGenG W w := hc
      simp only [mulBy_apply]
      rw [hc', smul_assoc, one_smul]
      rfl
    rw [hbc, map_smul]
    have : (onoBasis W 1).repr (1 : YRing W ⧸ IO W ^ 1) 0 = 1 := by
      rw [← map_one (Ideal.Quotient.mk (IO W ^ 1)), onoBasis_repr, map_one,
        show wtIdx (-(((0 : Fin 1) : ℕ) : ℤ)) = ((0 : ℤ), (0 : Fin 3)) by
          have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h]
      have : (1 : OvRing W) = ovBasis W (0, 0) := by rw [ovBasis_apply, ovY_zero]; simp
      rw [this, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp [this]

/-- The basis of `M|_O`. -/
def fibreBasisG (w : ℤ) : Basis Unit k (fibreG W w) :=
  basisOfUnique (fibreGenG W w) (fibreG_generator W w)

lemma fibreBasisG_apply (w : ℤ) (u : Unit) : fibreBasisG W w u = fibreGenG W w :=
  basisOfUnique_apply _ _ u

/-- `M|_O` in coordinates: `h|_O ⊗ ψ|_O = ψ(θ)(O) · lc_w(h) · (e_w ⊗ θ^∨)|_O`. -/
lemma fibre_tmulG (w : ℤ) (h : FilY W w) (ψ : ωYinv W) :
    (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (h ⊗ₜ[YRing W] ψ) =
      (zeroSectionHom W (ωinvTriv W ψ) * lc W w h) • fibreGenG W w := by
  apply (restrictEquivG W w 1).injective
  apply topCoordQG_injective W w 1
  have hsm : ∀ (c : k) (x : fibreG W w),
      restrictEquivG W w 1 (c • x) = c • restrictEquivG W w 1 x := fun c x => by
    rw [← algebraMap_smul (YRing W) c x, map_smul, algebraMap_smul]
  rw [hsm, LinearMap.map_smul_of_tower]
  rw [show (1 : YRing W ⧸ IO W ^ 1) = Ideal.Quotient.mk _ 1 from (map_one _).symm,
    fibreGenG, show (1 : YRing W ⧸ IO W ^ 1) = Ideal.Quotient.mk _ 1 from (map_one _).symm,
    restrictEquivG_tmul, restrictEquivG_tmul, one_smul, one_smul, trivMG_tmul, trivMG_m0G,
    topCoordQG_mk, topCoordQG_mk]
  funext i
  rw [Subsingleton.elim i 0]
  simp only [topCoordG, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, smul_YOv, eG,
    Pi.smul_apply, smul_eq_mul, Fin.val_zero, Nat.cast_zero, sub_zero, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one]
  rw [← lc_apply]
  have hF : (h : OvRing W) ∈ Fil W w := mem_FilY.mp h.2
  have := lc_mul (resY_mem_Fil W (ωinvTriv W ψ)) hF
  rw [zero_add] at this
  rw [this, lc_zero_resY]

/-- The weight-one monomial `t = x²/y`, a local generator of `𝒪(O)` at `O`. -/
abbrev tOne : OvRing W := ovBasis W (wtIdx 1)

lemma mul_tOne_mem {w : ℤ} {h : OvRing W} (hh : h ∈ Fil W w) : h * tOne W ∈ Fil W (w + 1) ∧
    lc W (w + 1) (h * tOne W) = lc W w h := by
  have ht := wtIdx_mem_Fil W 1
  refine ⟨mul_mem_Fil hh ht, ?_⟩
  rw [lc_mul hh ht]
  have := lc_basis (W := W) (wtIdx 1)
  rw [wt_wtIdx] at this
  rw [this, mul_one]

/-- **`M|_O ≃ 𝒪((w+1)·O)|_O`** for `M = 𝒪(w·O) ⊗ ω⁻¹` (`w' = w + 1`). -/
def fibreIsoG (w w' : ℤ) (_hw : w' = w + 1) : fibreG W w ≃ₗ[k] FQ W w' :=
  lineEquiv (fibreBasisG W w) (fqBasis W w')

lemma fibreIsoG_gen (w w' : ℤ) (hw : w' = w + 1) : fibreIsoG W w w' hw (fibreGenG W w) = fqGen W w' := by
  rw [← fibreBasisG_apply W w (), fibreIsoG, lineEquiv_apply, fqBasis_apply]

/-- **`fibreIsoG` in intrinsic terms**: for every local section `h` of `𝒪(w·O)` and every `ψ` of
`ω⁻¹`, `(h ⊗ ψ)|_O ↦ ψ(θ)(O) · (h · t)|_O`, where `t = x²/y` is dual to `x'` (the adjunction
`ω|_O ≅ 𝒪(−O)|_O`, `Adjunction.lean`). -/
theorem fibreIsoG_tmul (w : ℤ) (h : FilY W w) (ψ : ωYinv W) :
    fibreIsoG W w (w + 1) rfl ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (h ⊗ₜ[YRing W] ψ)) =
      zeroSectionHom W (ωinvTriv W ψ) •
        Submodule.Quotient.mk ⟨(h : OvRing W) * tOne W, (mul_tOne_mem W (mem_FilY.mp h.2)).1⟩ := by
  rw [fibre_tmulG, map_smul, fibreIsoG_gen, mk_eq_smul_fqGen, (mul_tOne_mem W (mem_FilY.mp h.2)).2,
    smul_smul]

/-! ### The norm along `j·O` -/

/-- **The norm along `j·O`**, `N_{jO}(M) ≃ (M|_O)^{⊗j}`. -/
def normIsoG (w : ℤ) (j : ℕ) : pairingG W w j ≃ₗ[k] ⨂[k]^j (fibreG W w) :=
  lineEquiv (pairingBasisG W w j) (linePowBasis (fibreBasisG W w) j)

lemma normIsoG_gen (w : ℤ) (j : ℕ) :
    normIsoG W w j (pairingGenG W w j) = PiTensorProduct.tprod k (fun _ => fibreGenG W w) := by
  rw [← pairingBasisG_apply W w j (), normIsoG, lineEquiv_apply, linePowBasis_apply,
    fibreBasisG_apply]

lemma one_tmul_smul_m0G (w : ℤ) (g : YRing W) :
    (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (g • m0G W w) = zeroSectionHom W g • fibreGenG W w := by
  rw [TensorProduct.tmul_smul, fibreGenG]
  have hg : (g • ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0G W w)) =
      (Ideal.Quotient.mk (IO W ^ 1) g) • ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0G W w) := rfl
  have hm : Ideal.Quotient.mk (IO W ^ 1) g =
      algebraMap k (YRing W ⧸ IO W ^ 1) (zeroSectionHom W g) := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, pow_one, IO, RingHom.mem_ker, map_sub,
      AlgHom.commutes]
    simp
  rw [hg, hm, algebraMap_smul]

/-- **The norm along `j·O` involves no choice**: for every local generator `g · (e_w ⊗ θ^∨)` of
`M` at `O`, `N_{jO}(m) ↦ (m|_O)^{⊗j}`. -/
theorem normIsoG_smul (w : ℤ) (j : ℕ) (g : YRing W) :
    normIsoG W w j (pairingOf (nODiv W j) (g • m0G W w)) =
      PiTensorProduct.tprod k (fun _ => (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] (g • m0G W w)) := by
  have hN : Algebra.norm k (Ideal.Quotient.mk (nODiv W j).J g) = zeroSectionHom W g ^ j :=
    norm_nODiv W j g
  rw [pairingOf_smul, hN,
    show pairingOf (nODiv W j) (m0G W w) = pairingGenG W w j from rfl, map_smul, normIsoG_gen,
    one_tmul_smul_m0G, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### The normal form of the pairing -/

lemma two_tri' (m : ℕ) : (m + 1) * m = tri m + tri m := by
  have := two_mul_tri m; rw [mul_comm]; omega

lemma neg_succ_add_one (m : ℕ) : -(m : ℤ) = -((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring

/-- **`N_{(m+1)O}(𝒪(−(m+1)·O) ⊗ ω⁻¹) ≃ S^{⊗ m(m+1)}`.** -/
def pairingNormalNeg (m : ℕ) :
    pairingG W (-((m + 1 : ℕ) : ℤ)) (m + 1) ≃ₗ[k] ⨂[k]^(tri m + tri m) (SO W) :=
  (normIsoG W _ (m + 1)).trans <|
    (PiTensorProduct.congr fun _ =>
      (fibreIsoG W _ (-(m : ℤ)) (neg_succ_add_one m)).trans (mulS W m).symm).trans <|
      (powPowLine (fqBasis W (-1)) (m + 1) m).trans
        (TensorPower.cast k (SO W) (two_tri' m))

lemma pairingNormalNeg_gen (m : ℕ) :
    pairingNormalNeg W m (pairingGenG W _ (m + 1)) =
      PiTensorProduct.tprod k (fun _ => fqGen W (-1)) := by
  rw [pairingNormalNeg, LinearEquiv.trans_apply, normIsoG_gen, LinearEquiv.trans_apply,
    PiTensorProduct.congr_tprod]
  simp only [LinearEquiv.trans_apply, fibreIsoG_gen, mulS_symm_gen]
  rw [← fqBasis_apply W (-1) default, powPowLine_tprod, TensorPower.cast_tprod]
  rfl

/-! ### VAR2 -/

/-- `λ(𝒪)^{⊗2} ≃ λ(L)^{⊗2} ⊗ N_{(m+1)O}(L ⊗ ω⁻¹)` for `L = 𝒪(−(m+1)·O)`. -/
def var2NegRaw (m : ℕ) :
    lam W 0 ⊗[k] lam W 0 ≃ₗ[k]
      (lamNeg W (m + 1) ⊗[k] lamNeg W (m + 1)) ⊗[k] pairingG W (-((m + 1 : ℕ) : ℤ)) (m + 1) :=
  (TensorProduct.congr (lamNormalNeg W m) (lamNormalNeg W m)).trans <|
    (TensorProduct.tensorTensorTensorComm k _ _ _ _).trans <|
      (TensorProduct.congr (LinearEquiv.refl k _) TensorPower.mulEquiv).trans <|
        TensorProduct.congr (LinearEquiv.refl k _) (pairingNormalNeg W m).symm

theorem var2NegRaw_gen (m : ℕ) :
    var2NegRaw W m (lamGen0 W ⊗ₜ lamGen0 W) =
      (lamNegGen W (by omega : 1 ≤ m + 1) ⊗ₜ lamNegGen W (by omega : 1 ≤ m + 1)) ⊗ₜ
        pairingGenG W _ (m + 1) := by
  simp only [var2NegRaw, LinearEquiv.trans_apply, TensorProduct.congr_tmul, lamNormalNeg_gen,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.refl_apply, smul_smul,
    mulEquiv_tprod_const]
  rw [← pairingNormalNeg_gen W m, LinearEquiv.symm_apply_apply, negSign_mul_self, one_smul]

/-- **`⟨𝒪(−(m+1)·O), M⟩` in the norm convention**: `N_{(m+1)O}(M|_{(m+1)O})^∨` for
`M = 𝒪(−(m+1)·O) ⊗ ω⁻¹`. -/
abbrev pairNeg (m : ℕ) := Module.Dual k (pairingG W (-((m + 1 : ℕ) : ℤ)) (m + 1))

/-- Its generator `N_{(m+1)O}(e_{−(m+1)} ⊗ θ^∨)^∨`. -/
def pairNegBasis (m : ℕ) : Basis Unit k (pairNeg W m) :=
  (pairingBasisG W (-((m + 1 : ℕ) : ℤ)) (m + 1)).dualBasis

/-- **VAR2 for `L = 𝒪(−(m+1)·O)`**: `λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩`. -/
def var2Neg (m : ℕ) :
    lamNeg W (m + 1) ⊗[k] lamNeg W (m + 1) ≃ₗ[k] (lam W 0 ⊗[k] lam W 0) ⊗[k] pairNeg W m :=
  transposeLine (pairingBasisG W _ (m + 1)) (var2NegRaw W m)

/-- **VAR2 in coordinates**: `det^{⊗2} ↦ det₀^{⊗2} ⊗ N_{(m+1)O}(e ⊗ θ^∨)^∨`. -/
theorem var2Neg_gen (m : ℕ) :
    var2Neg W m (lamNegGen W (by omega : 1 ≤ m + 1) ⊗ₜ lamNegGen W (by omega : 1 ≤ m + 1)) =
      (lamGen0 W ⊗ₜ lamGen0 W) ⊗ₜ pairNegBasis W m () := by
  rw [var2Neg, transposeLine_apply (pairingBasisG W _ (m + 1)) (pairingBasisG W _ (m + 1))
    (var2NegRaw W m) _ _ (by rw [var2NegRaw_gen, pairingBasisG_apply]), pairNegBasis,
    Basis.coe_dualBasis]

end ArithCoh.UniversalWeierstrass
