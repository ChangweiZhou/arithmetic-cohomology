import RequestProject.Infrastructure.RankOneDet
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Regrouping tensor powers of lines, and the shape of a Deligne–Riemann–Roch isomorphism

General infrastructure over a commutative ring `k`. A *line* is a free module of rank one with a
basis indexed by a one-point type.

* `pow2Equiv`: `X^{⊗2a} ≃ (X ⊗ X)^{⊗a}`; `powTmulEquiv`: `(X ⊗ Y)^{⊗a} ≃ X^{⊗a} ⊗ Y^{⊗a}`.
  Both send pure tensors of generators to pure tensors of generators.
* `drrAssemble`: from
  - a "VAR2" isomorphism `v₂ : Λ ⊗ Λ ≃ (Λ₀ ⊗ Λ₀) ⊗ P`, and
  - a "Mumford" isomorphism `μ : Λ₀^{⊗12} ≃ D`,

  it builds `Λ^{⊗12} ≃ (D ⊗ Ω) ⊗ P^{⊗6}`, where `Ω` is a line with a given generator.
  `drrAssemble_apply` tracks the generators. `drrAssembleZero` is the variant with no `v₂`.
  This only bookkeeps tensor powers. The mathematical input is `v₂` and `μ`.
-/

noncomputable section

open Module TensorProduct PiTensorProduct

set_option maxRecDepth 20000

namespace ArithCoh.Infrastructure

/-! ### Regrouping tensor powers of lines -/

section Regroup

variable {k : Type*} [CommRing k]

variable {ι κ X Y : Type*} [Unique ι] [Unique κ] [AddCommMonoid X] [Module k X]
  [AddCommMonoid Y] [Module k Y]

/-- `X^{⊗n} ≃ (X ⊗ X)^{⊗a}` for a line `X` and `n = 2a`. -/
def pow2Equiv (n a : ℕ) (_h : n = 2 * a) (b : Basis ι k X) : ⨂[k]^n X ≃ₗ[k] ⨂[k]^a (X ⊗[k] X) :=
  lineEquiv (Basis.piTensorProduct fun _ => b) (Basis.piTensorProduct fun _ => b.tensorProduct b)

lemma pow2Equiv_tprod (n a : ℕ) (h : n = 2 * a) (b : Basis ι k X) (i : ι) :
    pow2Equiv n a h b (PiTensorProduct.tprod k fun _ => b i) =
      PiTensorProduct.tprod k fun _ => b i ⊗ₜ b i := by
  have h1 : (PiTensorProduct.tprod k fun _ : Fin n => b i) =
      (Basis.piTensorProduct fun _ : Fin n => b) (fun _ => i) := by
    rw [Basis.piTensorProduct_apply]
  have h2 : (PiTensorProduct.tprod k fun _ : Fin a => b i ⊗ₜ[k] b i) =
      (Basis.piTensorProduct fun _ : Fin a => b.tensorProduct b) default := by
    rw [Basis.piTensorProduct_apply]
    congr 1; funext j
    rw [Basis.tensorProduct_apply, Subsingleton.elim i (default : ι)]
    rfl
  rw [h1, h2, pow2Equiv, lineEquiv_apply]

/-- `(X ⊗ Y)^{⊗a} ≃ X^{⊗a} ⊗ Y^{⊗a}` for lines. -/
def powTmulEquiv (a : ℕ) (bX : Basis ι k X) (bY : Basis κ k Y) :
    ⨂[k]^a (X ⊗[k] Y) ≃ₗ[k] (⨂[k]^a X) ⊗[k] ⨂[k]^a Y :=
  lineEquiv (Basis.piTensorProduct fun _ => bX.tensorProduct bY)
    ((Basis.piTensorProduct fun _ => bX).tensorProduct (Basis.piTensorProduct fun _ => bY))

lemma powTmulEquiv_tprod (a : ℕ) (bX : Basis ι k X) (bY : Basis κ k Y) (i : ι) (j : κ) :
    powTmulEquiv a bX bY (PiTensorProduct.tprod k fun _ => bX i ⊗ₜ bY j) =
      (PiTensorProduct.tprod k fun _ => bX i) ⊗ₜ (PiTensorProduct.tprod k fun _ => bY j) := by
  have h1 : (PiTensorProduct.tprod k fun _ : Fin a => bX i ⊗ₜ[k] bY j) =
      (Basis.piTensorProduct fun _ : Fin a => bX.tensorProduct bY) (fun _ => (i, j)) := by
    rw [Basis.piTensorProduct_apply]
    congr 1; funext l
    rw [Basis.tensorProduct_apply]
  have h2 : (PiTensorProduct.tprod k fun _ : Fin a => bX i) ⊗ₜ[k]
      (PiTensorProduct.tprod k fun _ : Fin a => bY j) =
      ((Basis.piTensorProduct fun _ : Fin a => bX).tensorProduct
        (Basis.piTensorProduct fun _ : Fin a => bY)) default := by
    rw [Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
    congr 1 <;> (congr 1; funext l) <;> congr 1 <;> exact Subsingleton.elim _ _
  rw [h1, h2, powTmulEquiv, lineEquiv_apply]

end Regroup


section Assemble

variable {k : Type*} [CommRing k]
variable {ι ι₀ ιP ιΩ L L₀ P D Ω : Type*} [Unique ι] [Unique ι₀] [Unique ιP] [Unique ιΩ]
  [AddCommMonoid L] [Module k L] [AddCommMonoid L₀] [Module k L₀] [AddCommMonoid P] [Module k P]
  [AddCommMonoid D] [Module k D] [AddCommMonoid Ω] [Module k Ω]
  (bL : Basis ι k L) (b₀ : Basis ι₀ k L₀) (bP : Basis ιP k P) (bΩ : Basis ιΩ k Ω)

/-- Insert the line `Ω` (with its generator) next to `D`. -/
def insertLine (bΩ : Basis ιΩ k Ω) (Q : Type*) [AddCommMonoid Q] [Module k Q] :
    D ⊗[k] Q ≃ₗ[k] (D ⊗[k] Ω) ⊗[k] Q :=
  TensorProduct.congr ((TensorProduct.rid k D).symm.trans
    (TensorProduct.congr (LinearEquiv.refl k D) (lineEquiv (Basis.singleton Unit k) bΩ)))
    (LinearEquiv.refl k Q)

lemma insertLine_tmul (Q : Type*) [AddCommMonoid Q] [Module k Q] (d : D) (q : Q) :
    insertLine bΩ Q (d ⊗ₜ q) = (d ⊗ₜ bΩ default) ⊗ₜ q := by
  simp only [insertLine, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
    TensorProduct.rid_symm_apply, LinearEquiv.refl_apply]
  have : (1 : k) = Basis.singleton Unit k () := by rw [Basis.singleton_apply]
  rw [this, lineEquiv_apply]

/-- **The shape of DRR**: `Λ^{⊗12} ≃ (D ⊗ Ω) ⊗ P^{⊗6}` from `v₂` and `μ`. -/
def drrAssemble (v₂ : L ⊗[k] L ≃ₗ[k] (L₀ ⊗[k] L₀) ⊗[k] P) (μ : ⨂[k]^12 L₀ ≃ₗ[k] D) :
    ⨂[k]^12 L ≃ₗ[k] (D ⊗[k] Ω) ⊗[k] ⨂[k]^6 P :=
  (pow2Equiv 12 6 rfl bL).trans <|
    (PiTensorProduct.congr fun _ => v₂).trans <|
      (powTmulEquiv 6 (b₀.tensorProduct b₀) bP).trans <|
        (TensorProduct.congr ((pow2Equiv 12 6 rfl b₀).symm.trans μ) (LinearEquiv.refl k _)).trans
          (insertLine bΩ _)

theorem drrAssemble_apply (v₂ : L ⊗[k] L ≃ₗ[k] (L₀ ⊗[k] L₀) ⊗[k] P) (μ : ⨂[k]^12 L₀ ≃ₗ[k] D)
    (δ : k) (d : D)
    (hv : v₂ (bL default ⊗ₜ bL default) = (b₀ default ⊗ₜ b₀ default) ⊗ₜ bP default)
    (hμ : μ (δ • PiTensorProduct.tprod k fun _ => b₀ default) = d) :
    drrAssemble bL b₀ bP bΩ v₂ μ (δ • PiTensorProduct.tprod k fun _ => bL default) =
      (d ⊗ₜ bΩ default) ⊗ₜ PiTensorProduct.tprod k fun _ => bP default := by
  have e1 := pow2Equiv_tprod 12 6 rfl bL default
  have e2 := powTmulEquiv_tprod 6 (b₀.tensorProduct b₀) bP default default
  rw [Basis.tensorProduct_apply] at e2
  have e3 := pow2Equiv_tprod 12 6 rfl b₀ default
  rw [drrAssemble, LinearEquiv.map_smul, LinearEquiv.trans_apply, e1, LinearEquiv.trans_apply,
    PiTensorProduct.congr_tprod]
  simp only [show (default : ι₀ × ι₀) = (default, default) from rfl] at e2
  rw [show (fun _ : Fin 6 => v₂ (bL default ⊗ₜ bL default)) =
    fun _ => (b₀ default ⊗ₜ b₀ default) ⊗ₜ bP default from funext fun _ => hv,
    LinearEquiv.trans_apply, e2, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    ← LinearEquiv.map_smul, TensorProduct.smul_tmul', ← LinearEquiv.map_smul,
    LinearEquiv.trans_apply, ← e3, ← LinearEquiv.map_smul, LinearEquiv.symm_apply_apply, hμ,
    LinearEquiv.refl_apply,
    insertLine_tmul]

/-- The variant without `v₂`: `Λ₀^{⊗12} ≃ (D ⊗ Ω) ⊗ P^{⊗6}` for a line `P`. -/
def drrAssembleZero (μ : ⨂[k]^12 L₀ ≃ₗ[k] D) : ⨂[k]^12 L₀ ≃ₗ[k] (D ⊗[k] Ω) ⊗[k] ⨂[k]^6 P :=
  μ.trans <| (TensorProduct.rid k D).symm.trans <|
    (TensorProduct.congr (LinearEquiv.refl k D)
      (lineEquiv (Basis.singleton Unit k) (Basis.piTensorProduct fun _ : Fin 6 => bP))).trans
      (insertLine bΩ _)

theorem drrAssembleZero_apply (μ : ⨂[k]^12 L₀ ≃ₗ[k] D) (x : ⨂[k]^12 L₀) (d : D) (hμ : μ x = d) :
    drrAssembleZero bP bΩ μ x =
      (d ⊗ₜ bΩ default) ⊗ₜ PiTensorProduct.tprod k fun _ => bP default := by
  rw [drrAssembleZero, LinearEquiv.trans_apply, hμ, LinearEquiv.trans_apply,
    TensorProduct.rid_symm_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, insertLine_tmul]
  congr 1
  have : (1 : k) = Basis.singleton Unit k () := by rw [Basis.singleton_apply]
  rw [this, lineEquiv_apply, Basis.piTensorProduct_apply]
  rfl

end Assemble

end ArithCoh.Infrastructure
