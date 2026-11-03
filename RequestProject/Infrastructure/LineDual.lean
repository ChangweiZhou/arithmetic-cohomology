import RequestProject.Infrastructure.LinePowers
import Mathlib.LinearAlgebra.Contraction

/-!
# Duals of lines, transposing a line across an isomorphism, and powers of a line

General infrastructure over a commutative ring `k`. A *line* is a free module of rank one with a
basis indexed by a one-point type.

* `coevLine b : k ≃ P ⊗ P^∨`, `1 ↦ p ⊗ p^∨`. `coevLine_indep`: it does not depend on the basis.
* `transposeLine bP e : B ≃ A ⊗ P^∨` from `e : A ≃ B ⊗ P`, and `transposeLine_apply`: if
  `e a = y ⊗ p` for any generator `p` of `P`, then `y ↦ a ⊗ p^∨`.
* `powPowLine b a c : (X^{⊗c})^{⊗a} ≃ X^{⊗ac}` and `powPowLine_tprod`; `mulEquiv_tprod_const`.
-/

noncomputable section

open Module TensorProduct PiTensorProduct

namespace ArithCoh.Infrastructure

variable {k : Type*} [CommRing k]

section Dual

variable {ι P : Type*} [Unique ι] [AddCommMonoid P] [Module k P]

/-- **The coevaluation of a line**, `k ≃ P ⊗ P^∨`. -/
def coevLine (b : Basis ι k P) : k ≃ₗ[k] P ⊗[k] Module.Dual k P :=
  lineEquiv (Basis.singleton Unit k) (b.tensorProduct b.dualBasis)

lemma coevLine_one (b : Basis ι k P) : coevLine b 1 = b default ⊗ₜ b.coord default := by
  have : (1 : k) = Basis.singleton Unit k () := by rw [Basis.singleton_apply]
  rw [this, coevLine, lineEquiv_apply, Basis.tensorProduct_apply, Basis.coe_dualBasis]
  rfl

/-- Elements of `P ⊗ P^∨` are determined by their contraction. -/
lemma eq_of_contractRight (b : Basis ι k P) {x y : P ⊗[k] Module.Dual k P}
    (h : contractRight k P x = contractRight k P y) : x = y := by
  set bb := b.tensorProduct b.dualBasis
  have hx : ∀ z, z = bb.repr z default • bb default := fun z => by
    conv_lhs => rw [← bb.sum_repr z]
    rw [Fintype.sum_unique]
  have hc : ∀ z, contractRight k P z = bb.repr z default := fun z => by
    conv_lhs => rw [hx z]
    rw [map_smul, Basis.tensorProduct_apply, contractRight_apply, Basis.dualBasis_apply_self,
      Subsingleton.elim (default : ι × ι).1 (default : ι × ι).2,
      if_pos rfl, smul_eq_mul, mul_one]
  rw [hx x, hx y, ← hc, ← hc, h]

/-- **`coevLine` does not depend on the basis.** -/
theorem coevLine_indep (b b' : Basis ι k P) : coevLine b = coevLine b' := by
  refine LinearEquiv.toLinearMap_injective (LinearMap.ext_ring ?_)
  change coevLine b 1 = coevLine b' 1
  rw [coevLine_one, coevLine_one]
  apply eq_of_contractRight b
  rw [contractRight_apply, contractRight_apply, Basis.coord_apply, Basis.coord_apply,
    Basis.repr_self, Basis.repr_self]

variable {A B : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]

/-- **Transposing a line**: from `e : A ≃ B ⊗ P`, `B ≃ A ⊗ P^∨`. -/
def transposeLine (bP : Basis ι k P) (e : A ≃ₗ[k] B ⊗[k] P) : B ≃ₗ[k] A ⊗[k] Module.Dual k P :=
  (TensorProduct.rid k B).symm.trans <|
    (TensorProduct.congr (LinearEquiv.refl k B) (coevLine bP)).trans <|
      (TensorProduct.assoc k B P (Module.Dual k P)).symm.trans <|
        TensorProduct.congr e.symm (LinearEquiv.refl k _)

/-- **`transposeLine` in terms of any generator**: if `e a = y ⊗ p` with `p` a generator, then
`y ↦ a ⊗ p^∨`. -/
theorem transposeLine_apply (bP bP' : Basis ι k P) (e : A ≃ₗ[k] B ⊗[k] P) (a : A) (y : B)
    (h : e a = y ⊗ₜ bP' default) :
    transposeLine bP e y = a ⊗ₜ bP'.coord default := by
  rw [transposeLine, coevLine_indep bP bP']
  simp only [LinearEquiv.trans_apply, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, coevLine_one, TensorProduct.assoc_symm_tmul]
  rw [← h, LinearEquiv.symm_apply_apply]

end Dual

section Powers

variable {ι X : Type*} [Unique ι] [AddCommMonoid X] [Module k X]

/-- **`(X^{⊗c})^{⊗a} ≃ X^{⊗ac}`** for a line `X`. -/
def powPowLine (b : Basis ι k X) (a c : ℕ) : ⨂[k]^a (⨂[k]^c X) ≃ₗ[k] ⨂[k]^(a * c) X :=
  lineEquiv (Basis.piTensorProduct fun _ => Basis.piTensorProduct fun _ => b)
    (Basis.piTensorProduct fun _ => b)

lemma powPowLine_tprod (b : Basis ι k X) (a c : ℕ) :
    powPowLine b a c (tprod k fun _ => tprod k fun _ => b default) = tprod k fun _ => b default := by
  have e1 : (tprod k fun _ : Fin a => tprod k fun _ : Fin c => b default) =
      (Basis.piTensorProduct fun _ : Fin a => Basis.piTensorProduct fun _ : Fin c => b) default := by
    rw [Basis.piTensorProduct_apply]
    congr 1; funext i
    rw [Basis.piTensorProduct_apply]
    rfl
  have e2 : (tprod k fun _ : Fin (a * c) => b default) =
      (Basis.piTensorProduct fun _ : Fin (a * c) => b) default := by
    rw [Basis.piTensorProduct_apply]; rfl
  rw [e1, e2, powPowLine, lineEquiv_apply]

omit [Unique ι] in
/-- `X^{⊗a} ⊗ X^{⊗c} ≃ X^{⊗(a+c)}` on constant pure tensors. -/
lemma mulEquiv_tprod_const (a c : ℕ) (t : X) :
    TensorPower.mulEquiv (PiTensorProduct.tprod k (fun _ : Fin a => t) ⊗ₜ[k]
      PiTensorProduct.tprod k (fun _ : Fin c => t)) = PiTensorProduct.tprod k (fun _ => t) := by
  rw [TensorPower.mulEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  rcases h : finSumFinEquiv.symm i <;> simp

/-- The basis `b^{⊗n}` of `X^{⊗n}`. -/
def linePowBasis (b : Basis ι k X) (n : ℕ) : Basis (Fin n → ι) k (⨂[k]^n X) :=
  Basis.piTensorProduct fun _ => b

lemma linePowBasis_apply (b : Basis ι k X) (n : ℕ) (p : Fin n → ι) :
    linePowBasis b n p = tprod k fun _ => b default := by
  rw [linePowBasis, Basis.piTensorProduct_apply]
  congr 1; funext i; rw [Subsingleton.elim (p i) default]

end Powers

end ArithCoh.Infrastructure
