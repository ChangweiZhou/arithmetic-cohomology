import RequestProject.Infrastructure.LineDual

/-!
# One step of VAR2 along a restriction sequence

General infrastructure over a commutative ring `k`.

**VAR2** for a line `Λ = λ(L)` is an isomorphism `Λ ⊗ Λ ≃ (Λ₀ ⊗ Λ₀) ⊗ P`, where `Λ₀ = λ(𝒪)` and
`P = ⟨L, L ⊗ ω⁻¹⟩`. Let `0 → L(−S) → L → L|_S → 0` be a restriction sequence along a section `S`,
and put `F = L|_S`. Its two inputs are:
* `r : Λ ≃ Λ' ⊗ F`, the determinant of the sequence, with `Λ' = λ(L(−S))`;
* `q : P ≃ P' ⊗ (F ⊗ F)`, the pairing step, with `P' = ⟨L(−S), L(−S) ⊗ ω⁻¹⟩`.

From them:
* `var2Up r q` turns VAR2 for `L(−S)` into VAR2 for `L` (`var2Up_apply`);
* `var2Down r q bF` turns VAR2 for `L` into VAR2 for `L(−S)` (`var2Down_apply`). It cancels the
  line `F ⊗ F` (`cancelLine`, `cancelLine_apply`).

Both track generators. A sign `c` with `c² = 1` in `r` drops out.
-/

noncomputable section

open Module TensorProduct

set_option maxRecDepth 20000

namespace ArithCoh.Infrastructure

variable {k : Type*} [CommRing k]

section Cancel

variable {ι X Y G : Type*} [Unique ι] [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
  [AddCommMonoid G] [Module k G]

/-- **Cancelling a line**: `X ⊗ G ≃ Y ⊗ G` gives `X ≃ Y`. -/
def cancelLine (bG : Basis ι k G) (e : X ⊗[k] G ≃ₗ[k] Y ⊗[k] G) : X ≃ₗ[k] Y :=
  (TensorProduct.rid k X).symm.trans <|
    (TensorProduct.congr (LinearEquiv.refl k X) (coevLine bG)).trans <|
      (TensorProduct.assoc k X G (Module.Dual k G)).symm.trans <|
        (TensorProduct.congr e (LinearEquiv.refl k _)).trans <|
          (TensorProduct.assoc k Y G (Module.Dual k G)).trans <|
            (TensorProduct.congr (LinearEquiv.refl k Y) (coevLine bG).symm).trans
              (TensorProduct.rid k Y)

theorem cancelLine_apply (bG : Basis ι k G) (e : X ⊗[k] G ≃ₗ[k] Y ⊗[k] G) (x : X) (y : Y)
    (h : e (x ⊗ₜ bG default) = y ⊗ₜ bG default) : cancelLine bG e x = y := by
  simp only [cancelLine, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, coevLine_one, TensorProduct.assoc_symm_tmul,
    h, TensorProduct.assoc_tmul]
  rw [← coevLine_one, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul]

end Cancel

section Step

variable {Λ Λ' Λ₀ P P' F : Type*} [AddCommMonoid Λ] [Module k Λ] [AddCommMonoid Λ'] [Module k Λ']
  [AddCommMonoid Λ₀] [Module k Λ₀] [AddCommMonoid P] [Module k P] [AddCommMonoid P'] [Module k P']
  [AddCommMonoid F] [Module k F]

/-- **VAR2 up a restriction step**: VAR2 for `L(−S)` gives VAR2 for `L`. -/
def var2Up (r : Λ ≃ₗ[k] Λ' ⊗[k] F) (q : P ≃ₗ[k] P' ⊗[k] (F ⊗[k] F))
    (v' : Λ' ⊗[k] Λ' ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P') : Λ ⊗[k] Λ ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P :=
  (TensorProduct.congr r r).trans <|
    (TensorProduct.tensorTensorTensorComm k Λ' F Λ' F).trans <|
      (TensorProduct.congr v' (LinearEquiv.refl k _)).trans <|
        (TensorProduct.assoc k _ _ _).trans <|
          TensorProduct.congr (LinearEquiv.refl k _) q.symm

theorem var2Up_apply (r : Λ ≃ₗ[k] Λ' ⊗[k] F) (q : P ≃ₗ[k] P' ⊗[k] (F ⊗[k] F))
    (v' : Λ' ⊗[k] Λ' ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P') (l : Λ) (l' : Λ') (f : F) (c : k) (p : P)
    (p' : P') (μ : Λ₀ ⊗[k] Λ₀) (hr : r l = c • (l' ⊗ₜ f)) (hq : q p = p' ⊗ₜ (f ⊗ₜ f))
    (hv : v' (l' ⊗ₜ l') = μ ⊗ₜ p') :
    var2Up r q v' (l ⊗ₜ l) = (c * c) • (μ ⊗ₜ p) := by
  rw [var2Up, LinearEquiv.trans_apply, TensorProduct.congr_tmul, hr, TensorProduct.smul_tmul_smul,
    LinearEquiv.trans_apply, map_smul, TensorProduct.tensorTensorTensorComm_tmul,
    LinearEquiv.trans_apply, map_smul, TensorProduct.congr_tmul, hv, LinearEquiv.refl_apply,
    LinearEquiv.trans_apply, map_smul, TensorProduct.assoc_tmul, map_smul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, ← hq, LinearEquiv.symm_apply_apply]

variable {ι : Type*} [Unique ι]

/-- **VAR2 down a restriction step**: VAR2 for `L` gives VAR2 for `L(−S)`. -/
def var2Down (r : Λ ≃ₗ[k] Λ' ⊗[k] F) (q : P ≃ₗ[k] P' ⊗[k] (F ⊗[k] F))
    (v : Λ ⊗[k] Λ ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P) (bF : Basis ι k F) :
    Λ' ⊗[k] Λ' ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P' :=
  cancelLine (bF.tensorProduct bF) <|
    (TensorProduct.tensorTensorTensorComm k Λ' Λ' F F).trans <|
      (TensorProduct.congr r.symm r.symm).trans <|
        v.trans <|
          (TensorProduct.congr (LinearEquiv.refl k _) q).trans
            (TensorProduct.assoc k _ _ _).symm

theorem var2Down_apply (r : Λ ≃ₗ[k] Λ' ⊗[k] F) (q : P ≃ₗ[k] P' ⊗[k] (F ⊗[k] F))
    (v : Λ ⊗[k] Λ ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P) (bF : Basis ι k F) (l : Λ) (l' : Λ') (c : k)
    (hc : c * c = 1) (p : P) (p' : P') (μ : Λ₀ ⊗[k] Λ₀)
    (hr : r l = c • (l' ⊗ₜ bF default)) (hq : q p = p' ⊗ₜ (bF default ⊗ₜ bF default))
    (hv : v (l ⊗ₜ l) = μ ⊗ₜ p) :
    var2Down r q v bF (l' ⊗ₜ l') = μ ⊗ₜ p' := by
  apply cancelLine_apply
  have hr' : r.symm (l' ⊗ₜ bF default) = c • l := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hr, smul_smul, hc, one_smul]
  rw [Basis.tensorProduct_apply, show ((default : ι × ι).1) = default from rfl,
    show ((default : ι × ι).2) = default from rfl, LinearEquiv.trans_apply, TensorProduct.tensorTensorTensorComm_tmul,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, hr', TensorProduct.smul_tmul_smul, hc, one_smul,
    LinearEquiv.trans_apply, hv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, hq, TensorProduct.assoc_symm_tmul]

/-- `var2Down_apply` with the pairing-step generator given as any `g = f ⊗ f`. -/
theorem var2Down_apply' (r : Λ ≃ₗ[k] Λ' ⊗[k] F) (q : P ≃ₗ[k] P' ⊗[k] (F ⊗[k] F))
    (v : Λ ⊗[k] Λ ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P) (bF : Basis ι k F) (l : Λ) (l' : Λ') (c : k)
    (hc : c * c = 1) (p : P) (p' : P') (μ : Λ₀ ⊗[k] Λ₀) (g : F ⊗[k] F)
    (hr : r l = c • (l' ⊗ₜ bF default)) (hq : q p = p' ⊗ₜ g)
    (hg : g = bF default ⊗ₜ bF default) (hv : v (l ⊗ₜ l) = μ ⊗ₜ p) :
    var2Down r q v bF (l' ⊗ₜ l') = μ ⊗ₜ p' :=
  var2Down_apply r q v bF l l' c hc p p' μ hr (hg ▸ hq) hv

/-- `var2Up_apply` when the sign squares to one. -/
theorem var2Up_apply_one (r : Λ ≃ₗ[k] Λ' ⊗[k] F) (q : P ≃ₗ[k] P' ⊗[k] (F ⊗[k] F))
    (v' : Λ' ⊗[k] Λ' ≃ₗ[k] (Λ₀ ⊗[k] Λ₀) ⊗[k] P') (l : Λ) (l' : Λ') (f : F) (c : k) (hc : c * c = 1)
    (p : P) (p' : P') (μ : Λ₀ ⊗[k] Λ₀) (hr : r l = c • (l' ⊗ₜ f)) (hq : q p = p' ⊗ₜ (f ⊗ₜ f))
    (hv : v' (l' ⊗ₜ l') = μ ⊗ₜ p') :
    var2Up r q v' (l ⊗ₜ l) = μ ⊗ₜ p := by
  rw [var2Up_apply r q v' l l' f c p p' μ hr hq hv, hc, one_smul]

end Step

/-! ### Regrouping powers of a line -/

section Regroup

variable {X P P' Q Q₁ Q₂ : Type*} [AddCommMonoid X] [Module k X] [AddCommMonoid P] [Module k P]
  [AddCommMonoid P'] [Module k P'] [AddCommMonoid Q] [Module k Q] [AddCommMonoid Q₁] [Module k Q₁]
  [AddCommMonoid Q₂] [Module k Q₂]

/-- `X^{⊗(b₁+b₂)} ≃ Q₁ ⊗ Q₂` from `X^{⊗b₁} ≃ Q₁` and `X^{⊗b₂} ≃ Q₂`. -/
def splitPow {b₁ b₂ : ℕ} (e₁ : ⨂[k]^b₁ X ≃ₗ[k] Q₁) (e₂ : ⨂[k]^b₂ X ≃ₗ[k] Q₂) :
    ⨂[k]^(b₁ + b₂) X ≃ₗ[k] Q₁ ⊗[k] Q₂ :=
  TensorPower.mulEquiv.symm.trans (TensorProduct.congr e₁ e₂)

lemma splitPow_apply {b₁ b₂ : ℕ} (e₁ : ⨂[k]^b₁ X ≃ₗ[k] Q₁) (e₂ : ⨂[k]^b₂ X ≃ₗ[k] Q₂) (t : X) :
    splitPow e₁ e₂ (PiTensorProduct.tprod k fun _ => t) =
      e₁ (PiTensorProduct.tprod k fun _ => t) ⊗ₜ e₂ (PiTensorProduct.tprod k fun _ => t) := by
  rw [splitPow, LinearEquiv.trans_apply,
    show (TensorPower.mulEquiv.symm (PiTensorProduct.tprod k fun _ : Fin (b₁ + b₂) => t) :
        ⨂[k]^b₁ X ⊗[k] ⨂[k]^b₂ X) =
      (PiTensorProduct.tprod k fun _ => t) ⊗ₜ (PiTensorProduct.tprod k fun _ => t) from
      (LinearEquiv.symm_apply_eq _).mpr (mulEquiv_tprod_const b₁ b₂ t).symm,
    TensorProduct.congr_tmul]

/-- **Regrouping**: `P ≃ X^{⊗c}`, `c = a + b`, `P' ≃ X^{⊗a}`, `X^{⊗b} ≃ Q` give `P ≃ P' ⊗ Q`. -/
def regroupLine {a b c : ℕ} (pc : P ≃ₗ[k] ⨂[k]^c X) (h : c = a + b) (pa : P' ≃ₗ[k] ⨂[k]^a X)
    (pb : ⨂[k]^b X ≃ₗ[k] Q) : P ≃ₗ[k] P' ⊗[k] Q :=
  pc.trans <| (TensorPower.cast k X h).trans <| splitPow pa.symm pb

lemma regroupLine_apply {a b c : ℕ} (pc : P ≃ₗ[k] ⨂[k]^c X) (h : c = a + b)
    (pa : P' ≃ₗ[k] ⨂[k]^a X) (pb : ⨂[k]^b X ≃ₗ[k] Q) (t : X) (p : P) (p' : P') (q : Q)
    (hc : pc p = PiTensorProduct.tprod k fun _ => t) (ha : pa p' = PiTensorProduct.tprod k fun _ => t)
    (hb : pb (PiTensorProduct.tprod k fun _ => t) = q) :
    regroupLine pc h pa pb p = p' ⊗ₜ q := by
  rw [regroupLine, LinearEquiv.trans_apply, hc, LinearEquiv.trans_apply, TensorPower.cast_tprod]
  rw [show ((fun _ => t) ∘ Fin.cast h.symm : Fin (a + b) → X) = fun _ => t from rfl, splitPow_apply,
    ← ha, LinearEquiv.symm_apply_apply, hb]

end Regroup

/-! ### `drrAssemble` in terms of named generators -/

section Assemble

variable {ι ι₀ ιP ιΩ L L₀ P D Ω : Type*} [Unique ι] [Unique ι₀] [Unique ιP] [Unique ιΩ]
  [AddCommMonoid L] [Module k L] [AddCommMonoid L₀] [Module k L₀] [AddCommMonoid P] [Module k P]
  [AddCommMonoid D] [Module k D] [AddCommMonoid Ω] [Module k Ω]

/-- `drrAssemble_apply` with the generators named: `bL ↦ l`, `b₀ ↦ l₀`, `bP ↦ p`, `bΩ ↦ ω`. -/
theorem drrAssemble_apply' (bL : Basis ι k L) (b₀ : Basis ι₀ k L₀) (bP : Basis ιP k P)
    (bΩ : Basis ιΩ k Ω) (v₂ : L ⊗[k] L ≃ₗ[k] (L₀ ⊗[k] L₀) ⊗[k] P) (μ : ⨂[k]^12 L₀ ≃ₗ[k] D)
    (l : L) (l₀ : L₀) (p : P) (ω : Ω) (hl : bL default = l) (hl₀ : b₀ default = l₀)
    (hp : bP default = p) (hω : bΩ default = ω) (δ : k) (d : D)
    (hv : v₂ (l ⊗ₜ l) = (l₀ ⊗ₜ l₀) ⊗ₜ p)
    (hμ : μ (δ • PiTensorProduct.tprod k fun _ => l₀) = d) :
    drrAssemble bL b₀ bP bΩ v₂ μ (δ • PiTensorProduct.tprod k fun _ => l) =
      (d ⊗ₜ ω) ⊗ₜ PiTensorProduct.tprod k fun _ => p := by
  subst hl hl₀ hp hω
  exact drrAssemble_apply bL b₀ bP bΩ v₂ μ δ d hv hμ

end Assemble

end ArithCoh.Infrastructure
