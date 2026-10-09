module

public import RequestProject.Mumford.InvolutionSplit
public import RequestProject.SerreLambda.DualConormalFrame
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Actual tensor swaps and mixed equivariant determinant cancellation

The odd-odd Koszul action is the negative tensor flip. On a mixed pair the
action swaps the two tensor products using the actual tensor symmetry. Its
plus and minus kernels are the graph and the negative graph of that symmetry.
The induced top-exterior comparison gives an actual determinant-ratio
trivialization, independent of the basis used to prove it is an equivalence.

This supplies linear pieces for equivariant Künneth. It does not identify the
tensor complex with geometric cohomology or prove a fixed-point formula.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.EquivariantTensor

open InvolutionSplit

variable {R : Type*} [CommRing R]
  {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The actual even-even tensor flip. -/
def tensorSwap : M ⊗[R] M →ₗ[R] M ⊗[R] M :=
  (TensorProduct.comm R M M).toLinearMap

/-- The actual odd-odd Koszul action includes a minus sign. -/
def oddTensorSwap : M ⊗[R] M →ₗ[R] M ⊗[R] M := -tensorSwap

@[simp] theorem tensorSwap_tmul (x y : M) :
    tensorSwap (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := rfl

@[simp] theorem oddTensorSwap_tmul (x y : M) :
    oddTensorSwap (x ⊗ₜ[R] y) = -(y ⊗ₜ[R] x) := rfl

theorem tensorSwap_involutive : Function.Involutive (tensorSwap (R := R) (M := M)) := by
  intro x
  exact (TensorProduct.comm R M M).symm_apply_apply x

theorem oddTensorSwap_involutive :
    Function.Involutive (oddTensorSwap (R := R) (M := M)) := by
  intro x
  simp only [oddTensorSwap, LinearMap.neg_apply, map_neg, neg_neg]
  exact tensorSwap_involutive x

/-- The odd Koszul sign exchanges the symmetric and antisymmetric kernels. -/
theorem oddTensorSwap_plus :
    plusSubmodule (oddTensorSwap (R := R) (M := M)) = minusSubmodule tensorSwap := by
  ext x
  simp only [mem_plusSubmodule, mem_minusSubmodule, oddTensorSwap,
    LinearMap.neg_apply, neg_eq_iff_eq_neg]

theorem oddTensorSwap_minus :
    minusSubmodule (oddTensorSwap (R := R) (M := M)) = plusSubmodule tensorSwap := by
  ext x
  simp only [mem_plusSubmodule, mem_minusSubmodule, oddTensorSwap,
    LinearMap.neg_apply, neg_inj]

/-- A pair swap uses the given actual identification between the summands. -/
def pairSwap (e : M ≃ₗ[R] N) : M × N →ₗ[R] M × N where
  toFun x := (e.symm x.2, e x.1)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

@[simp] theorem pairSwap_apply (e : M ≃ₗ[R] N) (x : M) (y : N) :
    pairSwap e (x, y) = (e.symm y, e x) := rfl

theorem pairSwap_involutive (e : M ≃ₗ[R] N) : Function.Involutive (pairSwap e) := by
  rintro ⟨x, y⟩
  simp only [pairSwap_apply, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- The invariant part is the actual graph `x ↦ (x,e x)`. -/
def pairPlusEquiv (e : M ≃ₗ[R] N) : M ≃ₗ[R] plusSubmodule (pairSwap e) where
  toFun x := ⟨(x, e x), by simp [mem_plusSubmodule]⟩
  invFun x := x.1.1
  left_inv x := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change e x.1.1 = x.1.2
      exact congrArg Prod.snd ((mem_plusSubmodule _ _).mp x.property)
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext rfl (map_add _ _ _)
  map_smul' r x := by
    apply Subtype.ext
    exact Prod.ext rfl (map_smul _ _ _)

/-- The anti-invariant part is the actual negative graph `x ↦ (x,-e x)`. -/
def pairMinusEquiv (e : M ≃ₗ[R] N) : M ≃ₗ[R] minusSubmodule (pairSwap e) where
  toFun x := ⟨(x, -e x), by
    rw [mem_minusSubmodule]
    change (e.symm (-e x), e x) = (-x, -(-e x))
    simp⟩
  invFun x := x.1.1
  left_inv x := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h : e x.1.1 = -x.1.2 :=
        congrArg Prod.snd ((mem_minusSubmodule _ _).mp x.property)
      change -e x.1.1 = x.1.2
      rw [h, neg_neg]
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change -e (x + y) = -e x + -e y
      rw [map_add, neg_add]
  map_smul' r x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change -e (r • x) = r • (-e x)
      rw [map_smul, smul_neg]

@[simp] theorem pairPlusEquiv_coe (e : M ≃ₗ[R] N) (x : M) :
    (pairPlusEquiv e x : M × N) = (x, e x) := rfl

@[simp] theorem pairMinusEquiv_coe (e : M ≃ₗ[R] N) (x : M) :
    (pairMinusEquiv e x : M × N) = (x, -e x) := rfl

/-- Degree one of the curve tensor square has this actual swap action. -/
def mixedTensorSwap : (M ⊗[R] N) × (N ⊗[R] M) →ₗ[R]
    (M ⊗[R] N) × (N ⊗[R] M) := pairSwap (TensorProduct.comm R M N)

theorem mixedTensorSwap_involutive :
    Function.Involutive (mixedTensorSwap (R := R) (M := M) (N := N)) :=
  pairSwap_involutive _

/-- Explicit plus/minus splitting for the odd-odd term. -/
def oddTensorDecomposition [Invertible (2 : R)] :
    M ⊗[R] M ≃ₗ[R] plusSubmodule (oddTensorSwap (R := R) (M := M)) ×
      minusSubmodule (oddTensorSwap (R := R) (M := M)) :=
  decomposition oddTensorSwap oddTensorSwap_involutive

/-- Explicit plus/minus splitting for the mixed degree-one term. -/
def mixedTensorDecomposition [Invertible (2 : R)] :
    ((M ⊗[R] N) × (N ⊗[R] M)) ≃ₗ[R]
      plusSubmodule (mixedTensorSwap (R := R) (M := M) (N := N)) ×
      minusSubmodule (mixedTensorSwap (R := R) (M := M) (N := N)) :=
  decomposition (mixedTensorSwap (R := R) (M := M) (N := N))
    (mixedTensorSwap_involutive (R := R) (M := M) (N := N))

section Determinant

open ArithCoh.RelativeCanonical ArithCoh.SerreLambda

/-- An actual linear equivalence induces the actual equivalence on exterior powers. -/
def topExteriorEquiv (n : ℕ) (e : M ≃ₗ[R] N) : (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) where
  __ := exteriorPower.map n e.toLinearMap
  invFun := exteriorPower.map n e.symm.toLinearMap
  left_inv x := by
    change (exteriorPower.map n e.symm.toLinearMap ∘ₗ exteriorPower.map n e.toLinearMap) x = x
    rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id]
    rfl
  right_inv x := by
    change (exteriorPower.map n e.toLinearMap ∘ₗ exteriorPower.map n e.symm.toLinearMap) x = x
    rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id]
    rfl

@[simp] theorem topExteriorEquiv_apply (n : ℕ) (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    topExteriorEquiv n e x = exteriorPower.map n e.toLinearMap x := rfl

/-- The genuine exterior comparison preserves coordinates in the transported frame. -/
theorem determinantFrame_topExteriorEquiv {n : ℕ} (b : Module.Basis (Fin n) R M)
    (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    determinantFrame (b.map e) (topExteriorEquiv n e x) = determinantFrame b x := by
  have h : (determinantFrame (b.map e)).toLinearMap ∘ₗ
      (topExteriorEquiv n e).toLinearMap = (determinantFrame b).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change determinantFrame (b.map e) (exteriorPower.map n e.toLinearMap
      (exteriorPower.ιMulti R n v)) = determinantFrame b (exteriorPower.ιMulti R n v)
    rw [exteriorPower.map_apply_ιMulti, determinantFrame_ιMulti, determinantFrame_ιMulti,
      Module.Basis.det_map]
    simp only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun h x

/-- Evaluation through the actual exterior comparison trivializes its determinant ratio. -/
def determinantRatioEquiv {n : ℕ} (b : Module.Basis (Fin n) R M) (e : M ≃ₗ[R] N) :
    (⋀[R]^n M) ⊗[R] Module.Dual R (⋀[R]^n N) ≃ₗ[R] R :=
  (TensorProduct.congr (determinantFrame b) (dualDeterminantFrame (b.map e))).trans
    (TensorProduct.lid R R)

/-- The forward map is intrinsic evaluation, not a chosen scalar. -/
@[simp] theorem determinantRatioEquiv_tmul {n : ℕ} (b : Module.Basis (Fin n) R M)
    (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) (φ : Module.Dual R (⋀[R]^n N)) :
    determinantRatioEquiv b e (x ⊗ₜ[R] φ) = φ (topExteriorEquiv n e x) := by
  simp only [determinantRatioEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]
  rw [determinantFrame_evaluation (b.map e), determinantFrame_topExteriorEquiv, mul_comm]

/-- The local frame is used only to prove bijectivity of the intrinsic evaluation map. -/
theorem determinantRatioEquiv_basis_independent {n : ℕ}
    (b c : Module.Basis (Fin n) R M) (e : M ≃ₗ[R] N) :
    determinantRatioEquiv b e = determinantRatioEquiv c e := by
  apply LinearEquiv.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [(determinantRatioEquiv b e).map_zero, (determinantRatioEquiv c e).map_zero]
  | tmul x φ => rw [determinantRatioEquiv_tmul, determinantRatioEquiv_tmul]
  | add x y hx hy => rw [(determinantRatioEquiv b e).map_add,
      (determinantRatioEquiv c e).map_add, hx, hy]

/-- The mixed swapped-pair determinant ratio is canonically trivialized by
identifying both actual eigenspaces with the same first summand. -/
def pairDeterminantTrivialization {n : ℕ} (e : M ≃ₗ[R] N)
    (b : Module.Basis (Fin n) R M) :
    (⋀[R]^n (plusSubmodule (pairSwap e))) ⊗[R]
      Module.Dual R (⋀[R]^n (minusSubmodule (pairSwap e))) ≃ₗ[R] R :=
  determinantRatioEquiv (b.map (pairPlusEquiv e))
    ((pairPlusEquiv e).symm.trans (pairMinusEquiv e))

theorem pairDeterminantTrivialization_basis_independent {n : ℕ} (e : M ≃ₗ[R] N)
    (b c : Module.Basis (Fin n) R M) :
    pairDeterminantTrivialization e b = pairDeterminantTrivialization e c :=
  determinantRatioEquiv_basis_independent _ _ _

/-- The actual mixed tensor basis retains the product of the two ranks. -/
def mixedTensorBasis {r s : ℕ} (b : Module.Basis (Fin r) R M)
    (c : Module.Basis (Fin s) R N) : Module.Basis (Fin (r * s)) R (M ⊗[R] N) :=
  (b.tensorProduct c).reindex finProdFinEquiv

/-- Actual cancellation of the mixed degree-one determinant ratio. -/
def mixedTensorDeterminantTrivialization {r s : ℕ}
    (b : Module.Basis (Fin r) R M) (c : Module.Basis (Fin s) R N) :
    (⋀[R]^(r * s) (plusSubmodule (mixedTensorSwap (R := R) (M := M) (N := N)))) ⊗[R]
      Module.Dual R (⋀[R]^(r * s)
        (minusSubmodule (mixedTensorSwap (R := R) (M := M) (N := N)))) ≃ₗ[R] R :=
  pairDeterminantTrivialization (TensorProduct.comm R M N) (mixedTensorBasis b c)

theorem mixedTensorDeterminantTrivialization_basis_independent {r s : ℕ}
    (b b' : Module.Basis (Fin r) R M) (c c' : Module.Basis (Fin s) R N) :
    mixedTensorDeterminantTrivialization b c = mixedTensorDeterminantTrivialization b' c' :=
  pairDeterminantTrivialization_basis_independent _ _ _

end Determinant

end ArithCoh.Mumford.EquivariantTensor
