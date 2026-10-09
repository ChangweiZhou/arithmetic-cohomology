module

public import RequestProject.Mumford.EquivariantTensor
public import Mathlib.Data.Sym.Sym2.Order
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Actual bases of the tensor-flip eigenspaces

Ordered-pair tensor coordinates identify the plus kernel with upper-triangular
coordinates and the minus kernel with strictly upper-triangular coordinates.
Diagonal plus vectors are unscaled tensors; off-diagonal plus vectors are sums.
The minus vectors are differences. Invertibility of two removes the skew
diagonal coefficients. Neither ranks nor determinant identities are inputs.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.TensorEigenspaceBasis

open InvolutionSplit EquivariantTensor

variable {ι R M : Type*} [LinearOrder ι] [Fintype ι]
  [CommRing R] [AddCommGroup M] [Module R M]

abbrev PlusIndex (ι : Type*) [LinearOrder ι] := {p : ι × ι // p.1 ≤ p.2}
abbrev MinusIndex (ι : Type*) [LinearOrder ι] := {p : ι × ι // p.1 < p.2}

/-- The actual tensor basis coordinates, before imposing an eigenspace relation. -/
def tensorCoordinates (b : Module.Basis ι R M) : M ⊗[R] M ≃ₗ[R] (ι × ι → R) :=
  (b.tensorProduct b).equivFun

omit [LinearOrder ι] in
theorem tensorCoordinates_swap (b : Module.Basis ι R M) (x : M ⊗[R] M) (i j : ι) :
    tensorCoordinates b (tensorSwap x) (i, j) = tensorCoordinates b x (j, i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul x y =>
    simp only [tensorSwap_tmul, tensorCoordinates, Module.Basis.equivFun_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    exact mul_comm _ _
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

@[simp] theorem tensorCoordinates_basisTensor (b : Module.Basis ι R M) (i j : ι)
    (p : ι × ι) : tensorCoordinates b (b i ⊗ₜ[R] b j) p = if (i, j) = p then 1 else 0 := by
  rw [← Module.Basis.tensorProduct_apply, tensorCoordinates, Module.Basis.equivFun_self]

omit [LinearOrder ι] in
theorem tensorCoordinates_plus (b : Module.Basis ι R M)
    (x : plusSubmodule (tensorSwap (R := R) (M := M))) (i j : ι) :
    tensorCoordinates b x (j, i) = tensorCoordinates b x (i, j) := by
  have h := congrArg (fun t => tensorCoordinates b t (i, j))
    ((mem_plusSubmodule _ _).mp x.property)
  change tensorCoordinates b (tensorSwap (x : M ⊗[R] M)) (i, j) =
    tensorCoordinates b x (i, j) at h
  rw [tensorCoordinates_swap] at h
  exact h

omit [LinearOrder ι] in
theorem tensorCoordinates_minus (b : Module.Basis ι R M)
    (x : minusSubmodule (tensorSwap (R := R) (M := M))) (i j : ι) :
    tensorCoordinates b x (j, i) = -tensorCoordinates b x (i, j) := by
  have h := congrArg (fun t => tensorCoordinates b t (i, j))
    ((mem_minusSubmodule _ _).mp x.property)
  change tensorCoordinates b (tensorSwap (x : M ⊗[R] M)) (i, j) =
    tensorCoordinates b (-(x : M ⊗[R] M)) (i, j) at h
  simp only [tensorCoordinates_swap, map_neg, Pi.neg_apply] at h
  exact h

/-- Symmetric reconstruction mirrors an upper coordinate without doubling its diagonal. -/
def plusExpand : (PlusIndex ι → R) →ₗ[R] (ι × ι → R) where
  toFun c p := if h : p.1 ≤ p.2 then c ⟨p, h⟩ else c ⟨p.swap, (lt_of_not_ge h).le⟩
  map_add' c d := by funext p; dsimp; split_ifs <;> rfl
  map_smul' r c := by funext p; dsimp; split_ifs <;> rfl

omit [Fintype ι] in
theorem plusExpand_swap (c : PlusIndex ι → R) (i j : ι) :
    plusExpand c (j, i) = plusExpand c (i, j) := by
  rcases le_total i j with hij | hji
  · by_cases hji : j ≤ i
    · have he : i = j := le_antisymm hij hji
      subst j
      rfl
    · simp [plusExpand, hij, hji]
  · by_cases hij : i ≤ j
    · have he : i = j := le_antisymm hij hji
      subst j
      rfl
    · simp [plusExpand, hij, hji]

/-- Upper-coordinate extraction and symmetric reconstruction are inverse actual maps. -/
def plusCoordinateEquiv (b : Module.Basis ι R M) :
    plusSubmodule (tensorSwap (R := R) (M := M)) ≃ₗ[R] (PlusIndex ι → R) where
  toFun x p := tensorCoordinates b x p.1
  invFun c := ⟨(tensorCoordinates b).symm (plusExpand c), by
    rw [mem_plusSubmodule]
    apply (tensorCoordinates b).injective
    funext p
    rcases p with ⟨i, j⟩
    simp only [tensorCoordinates_swap, LinearEquiv.apply_symm_apply]
    exact plusExpand_swap c i j⟩
  left_inv x := by
    apply Subtype.ext
    apply (tensorCoordinates b).injective
    rw [LinearEquiv.apply_symm_apply]
    funext p
    rcases p with ⟨i, j⟩
    by_cases hij : i ≤ j
    · simp [plusExpand, hij]
    · simp only [plusExpand, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hij]
      exact tensorCoordinates_plus b x i j
  right_inv c := by
    funext p
    change tensorCoordinates b ((tensorCoordinates b).symm (plusExpand c)) p.1 = c p
    rw [LinearEquiv.apply_symm_apply]
    simp [plusExpand, p.property]
  map_add' x y := by
    funext p
    exact congrFun ((tensorCoordinates b).map_add (x : M ⊗[R] M) y) p.1
  map_smul' r x := by
    funext p
    exact congrFun ((tensorCoordinates b).map_smul r (x : M ⊗[R] M)) p.1

/-- The resulting plus basis is constructed from an actual coordinate equivalence. -/
def plusBasis (b : Module.Basis ι R M) :
    Module.Basis (PlusIndex ι) R (plusSubmodule (tensorSwap (R := R) (M := M))) :=
  Module.Basis.ofEquivFun (plusCoordinateEquiv b)

@[simp] theorem plusCoordinateEquiv_basis (b : Module.Basis ι R M) (p : PlusIndex ι) :
    plusCoordinateEquiv b (plusBasis b p) = Pi.single p 1 := by
  simp [plusBasis, Module.Basis.coe_ofEquivFun]

/-- The diagonal plus basis vector is the tensor itself, without a factor of two. -/
@[simp] theorem plusBasis_diagonal (b : Module.Basis ι R M) (i : ι) :
    (plusBasis b ⟨(i, i), le_rfl⟩ : M ⊗[R] M) = b i ⊗ₜ[R] b i := by
  let v : plusSubmodule (tensorSwap (R := R) (M := M)) :=
    ⟨b i ⊗ₜ[R] b i, by simp only [mem_plusSubmodule, tensorSwap_tmul]⟩
  have hv : plusBasis b ⟨(i, i), le_rfl⟩ = v := by
    apply (plusCoordinateEquiv b).injective
    rw [plusCoordinateEquiv_basis]
    funext q
    change (Pi.single ⟨(i, i), le_rfl⟩ (1 : R) : PlusIndex ι → R) q =
      tensorCoordinates b (b i ⊗ₜ[R] b i) q.1
    rw [tensorCoordinates_basisTensor]
    by_cases hq : q = ⟨(i, i), le_rfl⟩
    · subst q
      simp
    · have ht : (i, i) ≠ q.1 := by
        intro ht
        apply hq
        exact Subtype.ext ht.symm
      simp [Pi.single_apply, hq, Ne.symm hq, ht]
  exact congrArg Subtype.val hv

/-- Off the diagonal, the plus basis vector is the unscaled symmetric sum. -/
theorem plusBasis_offDiagonal (b : Module.Basis ι R M) {i j : ι} (hij : i < j) :
    (plusBasis b ⟨(i, j), hij.le⟩ : M ⊗[R] M) =
      b i ⊗ₜ[R] b j + b j ⊗ₜ[R] b i := by
  let v : plusSubmodule (tensorSwap (R := R) (M := M)) :=
    ⟨b i ⊗ₜ[R] b j + b j ⊗ₜ[R] b i, by
      simp only [mem_plusSubmodule, map_add, tensorSwap_tmul, add_comm]⟩
  have hv : plusBasis b ⟨(i, j), hij.le⟩ = v := by
    apply (plusCoordinateEquiv b).injective
    rw [plusCoordinateEquiv_basis]
    funext q
    change (Pi.single ⟨(i, j), hij.le⟩ (1 : R) : PlusIndex ι → R) q =
      tensorCoordinates b (b i ⊗ₜ[R] b j + b j ⊗ₜ[R] b i) q.1
    have hs : (j, i) ≠ q.1 := by
      intro hs
      have ho := q.property
      rw [← hs] at ho
      exact (not_le_of_gt hij) ho
    simp only [map_add, Pi.add_apply, tensorCoordinates_basisTensor, if_neg hs, add_zero]
    by_cases hq : q = ⟨(i, j), hij.le⟩
    · subst q
      simp
    · have ht : (i, j) ≠ q.1 := by
        intro ht
        apply hq
        exact Subtype.ext ht.symm
      simp [Pi.single_apply, hq, Ne.symm hq, ht]
  exact congrArg Subtype.val hv

section Minus

variable [Invertible (2 : R)]

/-- A skew diagonal coefficient is zero because two has an actual inverse. -/
theorem tensorCoordinates_minus_diagonal (b : Module.Basis ι R M)
    (x : minusSubmodule (tensorSwap (R := R) (M := M))) (i : ι) :
    tensorCoordinates b x (i, i) = 0 := by
  have h := tensorCoordinates_minus b x i i
  have hz : tensorCoordinates b x (i, i) + tensorCoordinates b x (i, i) = 0 :=
    eq_neg_iff_add_eq_zero.mp h
  calc
    _ = (⅟2 : R) * ((2 : R) * tensorCoordinates b x (i, i)) := by
      rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [two_mul, hz, mul_zero]

/-- Skew reconstruction negates the lower coordinates and sets the diagonal to zero. -/
def minusExpand : (MinusIndex ι → R) →ₗ[R] (ι × ι → R) where
  toFun c p := if h : p.1 < p.2 then c ⟨p, h⟩
    else if h' : p.2 < p.1 then -c ⟨p.swap, h'⟩ else 0
  map_add' c d := by
    funext p
    dsimp
    split_ifs <;> simp only [neg_add, add_zero]
  map_smul' r c := by
    funext p
    dsimp
    split_ifs <;> simp only [mul_neg, mul_zero]

omit [Fintype ι] [Invertible (2 : R)] in
theorem minusExpand_swap (c : MinusIndex ι → R) (i j : ι) :
    minusExpand c (j, i) = -minusExpand c (i, j) := by
  rcases lt_trichotomy i j with hij | he | hji
  · simp [minusExpand, hij, not_lt_of_ge hij.le]
  · subst j
    simp [minusExpand]
  · simp [minusExpand, hji, not_lt_of_ge hji.le]

/-- Strictly upper coordinates and skew reconstruction are inverse actual maps. -/
def minusCoordinateEquiv (b : Module.Basis ι R M) :
    minusSubmodule (tensorSwap (R := R) (M := M)) ≃ₗ[R] (MinusIndex ι → R) where
  toFun x p := tensorCoordinates b x p.1
  invFun c := ⟨(tensorCoordinates b).symm (minusExpand c), by
    rw [mem_minusSubmodule]
    apply (tensorCoordinates b).injective
    funext p
    rcases p with ⟨i, j⟩
    simp only [tensorCoordinates_swap, map_neg, LinearEquiv.apply_symm_apply, Pi.neg_apply]
    exact minusExpand_swap c i j⟩
  left_inv x := by
    apply Subtype.ext
    apply (tensorCoordinates b).injective
    rw [LinearEquiv.apply_symm_apply]
    funext p
    rcases p with ⟨i, j⟩
    rcases lt_trichotomy i j with hij | he | hji
    · simp [minusExpand, hij]
    · subst j
      simp [minusExpand, tensorCoordinates_minus_diagonal]
    · simp only [minusExpand, LinearMap.coe_mk, AddHom.coe_mk,
        dif_neg (not_lt_of_ge hji.le), dif_pos hji]
      exact (tensorCoordinates_minus b x j i).symm
  right_inv c := by
    funext p
    change tensorCoordinates b ((tensorCoordinates b).symm (minusExpand c)) p.1 = c p
    rw [LinearEquiv.apply_symm_apply]
    simp [minusExpand, p.property]
  map_add' x y := by
    funext p
    exact congrFun ((tensorCoordinates b).map_add (x : M ⊗[R] M) y) p.1
  map_smul' r x := by
    funext p
    exact congrFun ((tensorCoordinates b).map_smul r (x : M ⊗[R] M)) p.1

/-- The actual difference basis of the anti-invariant kernel. -/
def minusBasis (b : Module.Basis ι R M) :
    Module.Basis (MinusIndex ι) R (minusSubmodule (tensorSwap (R := R) (M := M))) :=
  Module.Basis.ofEquivFun (minusCoordinateEquiv b)

@[simp] theorem minusCoordinateEquiv_basis (b : Module.Basis ι R M) (p : MinusIndex ι) :
    minusCoordinateEquiv b (minusBasis b p) = Pi.single p 1 := by
  simp [minusBasis, Module.Basis.coe_ofEquivFun]

/-- The anti-invariant basis vector is the actual tensor difference. -/
theorem minusBasis_difference (b : Module.Basis ι R M) {i j : ι} (hij : i < j) :
    (minusBasis b ⟨(i, j), hij⟩ : M ⊗[R] M) =
      b i ⊗ₜ[R] b j - b j ⊗ₜ[R] b i := by
  let v : minusSubmodule (tensorSwap (R := R) (M := M)) :=
    ⟨b i ⊗ₜ[R] b j - b j ⊗ₜ[R] b i, by
      simp only [mem_minusSubmodule, map_sub, tensorSwap_tmul, neg_sub]⟩
  have hv : minusBasis b ⟨(i, j), hij⟩ = v := by
    apply (minusCoordinateEquiv b).injective
    rw [minusCoordinateEquiv_basis]
    funext q
    change (Pi.single ⟨(i, j), hij⟩ (1 : R) : MinusIndex ι → R) q =
      tensorCoordinates b (b i ⊗ₜ[R] b j - b j ⊗ₜ[R] b i) q.1
    have hs : (j, i) ≠ q.1 := by
      intro hs
      have ho := q.property.le
      rw [← hs] at ho
      exact (not_le_of_gt hij) ho
    simp only [map_sub, Pi.sub_apply, tensorCoordinates_basisTensor, if_neg hs, sub_zero]
    by_cases hq : q = ⟨(i, j), hij⟩
    · subst q
      simp
    · have ht : (i, j) ≠ q.1 := by
        intro ht
        apply hq
        exact Subtype.ext ht.symm
      simp [Pi.single_apply, hq, Ne.symm hq, ht]
  exact congrArg Subtype.val hv

end Minus

/-- The upper-triangular index count comes from actual sorted unordered pairs. -/
theorem plusIndex_card : Fintype.card (PlusIndex ι) = (Fintype.card ι + 1).choose 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 ι ≃ PlusIndex ι), Sym2.card]

/-- Separating the diagonal gives the actual strict-upper index count. -/
def plusIndexEquivSum : PlusIndex ι ≃ ι ⊕ MinusIndex ι where
  toFun p := if h : p.1.1 = p.1.2 then Sum.inl p.1.1
    else Sum.inr ⟨p.1, lt_of_le_of_ne p.property h⟩
  invFun p := match p with
    | Sum.inl i => ⟨(i, i), le_rfl⟩
    | Sum.inr p => ⟨p.1, p.property.le⟩
  left_inv p := by
    dsimp
    split_ifs with h
    · apply Subtype.ext
      change (p.1.1, p.1.1) = p.1
      exact Prod.ext rfl h
    · rfl
  right_inv p := by
    rcases p with i | p
    · simp
    · simp [p.property.ne]

theorem minusIndex_card : Fintype.card (MinusIndex ι) = (Fintype.card ι).choose 2 := by
  have h := Fintype.card_congr (plusIndexEquivSum (ι := ι))
  rw [plusIndex_card, Fintype.card_sum, Nat.choose_succ_succ', Nat.choose_one_right] at h
  exact (Nat.add_left_cancel h).symm

theorem plusIndex_card_formula :
    Fintype.card (PlusIndex ι) = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  rw [plusIndex_card, Nat.choose_two_right, Nat.add_sub_cancel]
  rw [Nat.mul_comm]

theorem minusIndex_card_formula :
    Fintype.card (MinusIndex ι) = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [minusIndex_card, Nat.choose_two_right]

section Rank

variable [Nontrivial R]

theorem plus_finrank (b : Module.Basis ι R M) :
    Module.finrank R (plusSubmodule (tensorSwap (R := R) (M := M))) =
      Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  rw [Module.finrank_eq_card_basis (plusBasis b), plusIndex_card_formula]

theorem minus_finrank [Invertible (2 : R)] (b : Module.Basis ι R M) :
    Module.finrank R (minusSubmodule (tensorSwap (R := R) (M := M))) =
      Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [Module.finrank_eq_card_basis (minusBasis b), minusIndex_card_formula]

end Rank

end ArithCoh.Mumford.TensorEigenspaceBasis
