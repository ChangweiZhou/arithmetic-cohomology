module

public import RequestProject.Mumford.TensorEigenspaceBasis
public import RequestProject.Mumford.TensorUnipotence
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Actual determinant characters of the tensor-flip kernels

The tensor square of an actual linear map preserves the two flip kernels.
Their determinant characters are computed from the actual symmetric and skew
bases. The diagonal computation cancels the common off-diagonal factors.
Nilpotent increments give determinant one on both actual restrictions.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct BigOperators

namespace ArithCoh.Mumford.TensorDeterminantCharacter

open InvolutionSplit EquivariantTensor TensorEigenspaceBasis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The actual tensor-square endomorphism. -/
def tensorSquare (f : Module.End K V) : Module.End K (V ⊗[K] V) :=
  TensorProduct.map f f

@[simp] theorem tensorSquare_tmul (f : Module.End K V) (x y : V) :
    tensorSquare f (x ⊗ₜ[K] y) = f x ⊗ₜ[K] f y := rfl

theorem tensorSquare_commutes (f : Module.End K V) :
    (tensorSquare f).comp tensorSwap = tensorSwap.comp (tensorSquare f) :=
  TensorProduct.map_comp_comm_eq f f

@[simp] theorem tensorSquare_one : tensorSquare (1 : Module.End K V) = 1 :=
  TensorProduct.map_id

@[simp] theorem tensorSquare_mul (f g : Module.End K V) :
    tensorSquare (f * g) = tensorSquare f * tensorSquare g :=
  TensorProduct.map_comp f f g g

/-- Functorial actual restriction to the symmetric kernel. -/
def tensorPlusEnd : Module.End K V →*
    Module.End K (plusSubmodule (tensorSwap (R := K) (M := V))) where
  toFun f := plusMap tensorSwap tensorSwap (tensorSquare f) (tensorSquare_commutes f)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorSquare 1 (x : V ⊗[K] V) = x
    rw [tensorSquare_one]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorSquare (f * g) (x : V ⊗[K] V) = tensorSquare f (tensorSquare g x)
    rw [tensorSquare_mul]
    rfl

/-- Functorial actual restriction to the alternating kernel. -/
def tensorMinusEnd : Module.End K V →*
    Module.End K (minusSubmodule (tensorSwap (R := K) (M := V))) where
  toFun f := minusMap tensorSwap tensorSwap (tensorSquare f) (tensorSquare_commutes f)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorSquare 1 (x : V ⊗[K] V) = x
    rw [tensorSquare_one]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorSquare (f * g) (x : V ⊗[K] V) = tensorSquare f (tensorSquare g x)
    rw [tensorSquare_mul]
    rfl

@[simp] theorem tensorPlusEnd_coe (f : Module.End K V)
    (x : plusSubmodule (tensorSwap (R := K) (M := V))) :
    (tensorPlusEnd f x : V ⊗[K] V) = tensorSquare f x := rfl

@[simp] theorem tensorMinusEnd_coe (f : Module.End K V)
    (x : minusSubmodule (tensorSwap (R := K) (M := V))) :
    (tensorMinusEnd f x : V ⊗[K] V) = tensorSquare f x := rfl

section Nilpotent

variable [FiniteDimensional K V]

/-- The determinant of a genuine unipotent map follows from its characteristic polynomial. -/
theorem det_one_add_of_isNilpotent (N : Module.End K V) (hN : IsNilpotent N) :
    LinearMap.det (1 + N) = 1 := by
  have h := LinearMap.eval_charpoly (-N) (1 : K)
  rw [hN.neg.charpoly_eq_X_pow_finrank] at h
  simpa using h.symm

/-- A nilpotent tensor increment restricts to the actual plus kernel. -/
theorem tensorPlusEnd_increment_nilpotent (f : Module.End K V)
    (hf : IsNilpotent (tensorSquare f - 1)) : IsNilpotent (tensorPlusEnd f - 1) := by
  let hp : ∀ (x : V ⊗[K] V),
      x ∈ plusSubmodule (tensorSwap (R := K) (M := V)) →
      (tensorSquare f - 1) x ∈ plusSubmodule (tensorSwap (R := K) (M := V)) := by
    intro x hx
    exact Submodule.sub_mem _
      ((tensorPlusEnd f ⟨x, hx⟩).property) hx
  have hr := Module.End.isNilpotent.restrict hp hf
  have he : (tensorSquare f - 1).restrict hp = tensorPlusEnd f - 1 := by
    ext x
    rfl
  rwa [he] at hr

/-- A nilpotent tensor increment restricts to the actual minus kernel. -/
theorem tensorMinusEnd_increment_nilpotent (f : Module.End K V)
    (hf : IsNilpotent (tensorSquare f - 1)) : IsNilpotent (tensorMinusEnd f - 1) := by
  let hp : ∀ (x : V ⊗[K] V),
      x ∈ minusSubmodule (tensorSwap (R := K) (M := V)) →
      (tensorSquare f - 1) x ∈ minusSubmodule (tensorSwap (R := K) (M := V)) := by
    intro x hx
    exact Submodule.sub_mem _
      ((tensorMinusEnd f ⟨x, hx⟩).property) hx
  have hr := Module.End.isNilpotent.restrict hp hf
  have he : (tensorSquare f - 1).restrict hp = tensorMinusEnd f - 1 := by
    ext x
    rfl
  rwa [he] at hr

theorem tensorPlusEnd_det_one_of_increment_nilpotent (f : Module.End K V)
    (hf : IsNilpotent (tensorSquare f - 1)) : LinearMap.det (tensorPlusEnd f) = 1 := by
  have h := det_one_add_of_isNilpotent (tensorPlusEnd f - 1)
    (tensorPlusEnd_increment_nilpotent f hf)
  rw [show 1 + (tensorPlusEnd f - 1) = tensorPlusEnd f by abel] at h
  exact h

theorem tensorMinusEnd_det_one_of_increment_nilpotent (f : Module.End K V)
    (hf : IsNilpotent (tensorSquare f - 1)) : LinearMap.det (tensorMinusEnd f) = 1 := by
  have h := det_one_add_of_isNilpotent (tensorMinusEnd f - 1)
    (tensorMinusEnd_increment_nilpotent f hf)
  rw [show 1 + (tensorMinusEnd f - 1) = tensorMinusEnd f by abel] at h
  exact h

end Nilpotent

section Diagonal

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- A map acting diagonally in a basis has the expected actual diagonal matrix. -/
theorem toMatrix_eq_diagonal_of_basis_eigenvectors {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ K V)
    (f : Module.End K V) (a : κ → K) (hf : ∀ i, f (b i) = a i • b i) :
    LinearMap.toMatrix b b f = Matrix.diagonal a := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply, hf, map_smul, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal, hij]

theorem tensorPlusEnd_basis_eigenvector (b : Module.Basis ι K V)
    (f : Module.End K V) (a : ι → K) (hf : ∀ i, f (b i) = a i • b i)
    (p : PlusIndex ι) :
    tensorPlusEnd f (plusBasis b p) = (a p.1.1 * a p.1.2) • plusBasis b p := by
  apply Subtype.ext
  rcases p with ⟨⟨i, j⟩, hij⟩
  change tensorSquare f (plusBasis b ⟨(i, j), hij⟩ : V ⊗[K] V) =
    (a i * a j) • (plusBasis b ⟨(i, j), hij⟩ : V ⊗[K] V)
  by_cases he : i = j
  · subst j
    rw [plusBasis_diagonal]
    simp only [tensorSquare_tmul, hf, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      smul_smul]
  · rw [plusBasis_offDiagonal b (lt_of_le_of_ne hij he)]
    simp only [map_add, tensorSquare_tmul, hf, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, smul_smul, smul_add]
    rw [mul_comm (a j) (a i)]

theorem tensorMinusEnd_basis_eigenvector [Invertible (2 : K)] (b : Module.Basis ι K V)
    (f : Module.End K V) (a : ι → K) (hf : ∀ i, f (b i) = a i • b i)
    (p : MinusIndex ι) :
    tensorMinusEnd f (minusBasis b p) = (a p.1.1 * a p.1.2) • minusBasis b p := by
  apply Subtype.ext
  rcases p with ⟨⟨i, j⟩, hij⟩
  change tensorSquare f (minusBasis b ⟨(i, j), hij⟩ : V ⊗[K] V) =
    (a i * a j) • (minusBasis b ⟨(i, j), hij⟩ : V ⊗[K] V)
  rw [minusBasis_difference]
  simp only [map_sub, tensorSquare_tmul, hf, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_smul, smul_sub]
  rw [mul_comm (a j) (a i)]

/-- Sorting separates diagonal factors from the identical off-diagonal factors. -/
theorem plus_eigenvalue_product (a : ι → K) :
    (∏ p : PlusIndex ι, a p.1.1 * a p.1.2) =
      (∏ p : MinusIndex ι, a p.1.1 * a p.1.2) * (∏ i, a i) ^ 2 := by
  let c : ι ⊕ MinusIndex ι → K := Sum.elim (fun i => a i * a i)
    (fun p => a p.1.1 * a p.1.2)
  have hp := (plusIndexEquivSum (ι := ι)).symm.prod_comp
    (fun p : PlusIndex ι => a p.1.1 * a p.1.2)
  have hc : (fun q => a ((plusIndexEquivSum (ι := ι)).symm q).1.1 *
      a ((plusIndexEquivSum (ι := ι)).symm q).1.2) = c := by
    funext q
    cases q <;> rfl
  rw [hc] at hp
  rw [Fintype.prod_sum_type] at hp
  change (∏ i, a i * a i) * (∏ p : MinusIndex ι, a p.1.1 * a p.1.2) =
    (∏ p : PlusIndex ι, a p.1.1 * a p.1.2) at hp
  rw [Finset.prod_mul_distrib, ← pow_two] at hp
  exact hp.symm.trans (mul_comm _ _)

/-- Genuine diagonal endomorphisms satisfy the determinant character. -/
theorem tensor_determinant_character_of_diagonal [Invertible (2 : K)]
    (b : Module.Basis ι K V) (f : Module.End K V) (a : ι → K)
    (hf : ∀ i, f (b i) = a i • b i) :
    LinearMap.det (tensorPlusEnd f) =
      LinearMap.det (tensorMinusEnd f) * LinearMap.det f ^ 2 := by
  classical
  rw [← LinearMap.det_toMatrix (plusBasis b),
    toMatrix_eq_diagonal_of_basis_eigenvectors (plusBasis b) (tensorPlusEnd f)
      (fun p => a p.1.1 * a p.1.2) (tensorPlusEnd_basis_eigenvector b f a hf),
    ← LinearMap.det_toMatrix (minusBasis b),
    toMatrix_eq_diagonal_of_basis_eigenvectors (minusBasis b) (tensorMinusEnd f)
      (fun p => a p.1.1 * a p.1.2) (tensorMinusEnd_basis_eigenvector b f a hf),
    ← LinearMap.det_toMatrix b, toMatrix_eq_diagonal_of_basis_eigenvectors b f a hf]
  simp only [Matrix.det_diagonal]
  exact plus_eigenvalue_product a

end Diagonal

section Character

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Invertible (2 : K)]

/-- The actual endomorphism obtained from a transvection has a square-zero increment. -/
theorem transvection_increment_square_zero (b : Module.Basis ι K V)
    (t : Matrix.TransvectionStruct ι K) :
    let N := Matrix.toLinAlgEquiv b (Matrix.single t.i t.j t.c)
    ∀ x, N (N x) = 0 := by
  intro N x
  have hh : Matrix.single t.i t.j t.c * Matrix.single t.i t.j t.c = 0 :=
    Matrix.single_mul_single_of_ne t.c t.i t.j t.i t.hij.symm t.c
  have hn : N * N = 0 := by
    change Matrix.toLinAlgEquiv b (Matrix.single t.i t.j t.c) *
      Matrix.toLinAlgEquiv b (Matrix.single t.i t.j t.c) = 0
    rw [← map_mul, hh, map_zero]
  change (N * N) x = 0
  rw [hn]
  rfl

/-- Tensor-square transvections have a genuinely nilpotent increment. -/
theorem transvection_tensor_increment_nilpotent (b : Module.Basis ι K V)
    (t : Matrix.TransvectionStruct ι K) :
    IsNilpotent (tensorSquare (Matrix.toLinAlgEquiv b t.toMatrix) - 1) := by
  have hn := TensorUnipotence.tensorSquareIncrement_isNilpotent
    (Matrix.toLinAlgEquiv b (Matrix.single t.i t.j t.c))
    (transvection_increment_square_zero b t)
  simpa only [tensorSquare, TensorUnipotence.tensorSquareIncrement,
    Matrix.TransvectionStruct.toMatrix, Matrix.transvection, map_add, map_one] using hn

/-- Both genuine transvection restrictions have determinant one. -/
theorem tensor_determinant_character_of_transvection (b : Module.Basis ι K V)
    (t : Matrix.TransvectionStruct ι K) :
    LinearMap.det (tensorPlusEnd (Matrix.toLinAlgEquiv b t.toMatrix)) =
      LinearMap.det (tensorMinusEnd (Matrix.toLinAlgEquiv b t.toMatrix)) *
        LinearMap.det (Matrix.toLinAlgEquiv b t.toMatrix) ^ 2 := by
  letI := Module.Finite.of_basis b
  have ht := transvection_tensor_increment_nilpotent b t
  rw [tensorPlusEnd_det_one_of_increment_nilpotent _ ht,
    tensorMinusEnd_det_one_of_increment_nilpotent _ ht,
    ← LinearMap.det_toMatrix b,
    show LinearMap.toMatrix b b (Matrix.toLinAlgEquiv b t.toMatrix) = t.toMatrix from
      (LinearMap.toMatrixAlgEquiv b).apply_symm_apply t.toMatrix]
  simp

/-- The actual tensor-kernel determinant character holds for every endomorphism. -/
theorem tensor_determinant_character (b : Module.Basis ι K V) (f : Module.End K V) :
    LinearMap.det (tensorPlusEnd f) =
      LinearMap.det (tensorMinusEnd f) * LinearMap.det f ^ 2 := by
  classical
  let P : Matrix ι ι K → Prop := fun A =>
    LinearMap.det (tensorPlusEnd (Matrix.toLinAlgEquiv b A)) =
      LinearMap.det (tensorMinusEnd (Matrix.toLinAlgEquiv b A)) *
        LinearMap.det (Matrix.toLinAlgEquiv b A) ^ 2
  have h := Matrix.diagonal_transvection_induction P (LinearMap.toMatrixAlgEquiv b f)
    (fun a _ => tensor_determinant_character_of_diagonal b
      (Matrix.toLinAlgEquiv b (Matrix.diagonal a)) a (by
        intro i
        rw [Matrix.toLinAlgEquiv_self]
        simp [Matrix.diagonal]))
    (tensor_determinant_character_of_transvection b)
    (by
      intro A B hA hB
      change LinearMap.det (tensorPlusEnd (Matrix.toLinAlgEquiv b (A * B))) =
        LinearMap.det (tensorMinusEnd (Matrix.toLinAlgEquiv b (A * B))) *
          LinearMap.det (Matrix.toLinAlgEquiv b (A * B)) ^ 2
      rw [map_mul]
      simp only [map_mul]
      change _ = _ at hA hB
      rw [hA, hB]
      ring)
  simpa only [P, Matrix.toLinAlgEquiv_toMatrixAlgEquiv] using h

end Character

section ActualEquivalences

/-- The tensor square of a genuine equivalence restricts to a genuine plus equivalence. -/
def tensorPlusEquiv (f : V ≃ₗ[K] V) :
    plusSubmodule (tensorSwap (R := K) (M := V)) ≃ₗ[K]
      plusSubmodule (tensorSwap (R := K) (M := V)) where
  __ := tensorPlusEnd f.toLinearMap
  invFun := tensorPlusEnd f.symm.toLinearMap
  left_inv x := by
    change (tensorPlusEnd f.symm.toLinearMap * tensorPlusEnd f.toLinearMap) x = x
    rw [← map_mul, show f.symm.toLinearMap * f.toLinearMap = 1 from f.symm_comp, map_one]
    rfl
  right_inv x := by
    change (tensorPlusEnd f.toLinearMap * tensorPlusEnd f.symm.toLinearMap) x = x
    rw [← map_mul, show f.toLinearMap * f.symm.toLinearMap = 1 from f.comp_symm, map_one]
    rfl

/-- The tensor square of a genuine equivalence restricts to a genuine minus equivalence. -/
def tensorMinusEquiv (f : V ≃ₗ[K] V) :
    minusSubmodule (tensorSwap (R := K) (M := V)) ≃ₗ[K]
      minusSubmodule (tensorSwap (R := K) (M := V)) where
  __ := tensorMinusEnd f.toLinearMap
  invFun := tensorMinusEnd f.symm.toLinearMap
  left_inv x := by
    change (tensorMinusEnd f.symm.toLinearMap * tensorMinusEnd f.toLinearMap) x = x
    rw [← map_mul, show f.symm.toLinearMap * f.toLinearMap = 1 from f.symm_comp, map_one]
    rfl
  right_inv x := by
    change (tensorMinusEnd f.toLinearMap * tensorMinusEnd f.symm.toLinearMap) x = x
    rw [← map_mul, show f.toLinearMap * f.symm.toLinearMap = 1 from f.comp_symm, map_one]
    rfl

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The actual symmetric basis is transported by the actual tensor-square action. -/
theorem plusBasis_map (b : Module.Basis ι K V) (f : V ≃ₗ[K] V) :
    (plusBasis b).map (tensorPlusEquiv f) = plusBasis (b.map f) := by
  apply DFunLike.ext
  intro p
  apply Subtype.ext
  rcases p with ⟨⟨i, j⟩, hij⟩
  change tensorSquare f.toLinearMap (plusBasis b ⟨(i, j), hij⟩ : V ⊗[K] V) =
    (plusBasis (b.map f) ⟨(i, j), hij⟩ : V ⊗[K] V)
  by_cases he : i = j
  · subst j
    rw [plusBasis_diagonal, plusBasis_diagonal]
    rfl
  · rw [plusBasis_offDiagonal b (lt_of_le_of_ne hij he),
      plusBasis_offDiagonal (b.map f) (lt_of_le_of_ne hij he)]
    simp only [map_add, tensorSquare_tmul, Module.Basis.map_apply, LinearEquiv.coe_coe]

/-- The actual alternating basis is transported by the actual tensor-square action. -/
theorem minusBasis_map [Invertible (2 : K)] (b : Module.Basis ι K V) (f : V ≃ₗ[K] V) :
    (minusBasis b).map (tensorMinusEquiv f) = minusBasis (b.map f) := by
  apply DFunLike.ext
  intro p
  apply Subtype.ext
  rcases p with ⟨⟨i, j⟩, hij⟩
  change tensorSquare f.toLinearMap (minusBasis b ⟨(i, j), hij⟩ : V ⊗[K] V) =
    (minusBasis (b.map f) ⟨(i, j), hij⟩ : V ⊗[K] V)
  rw [minusBasis_difference, minusBasis_difference]
  simp only [map_sub, tensorSquare_tmul, Module.Basis.map_apply, LinearEquiv.coe_coe]

end ActualEquivalences

section DeterminantLines

open ArithCoh.RelativeCanonical ArithCoh.SerreLambda

variable [Invertible (2 : K)]

abbrev PlusDegree (n : ℕ) := Fintype.card (PlusIndex (Fin n))
abbrev MinusDegree (n : ℕ) := Fintype.card (MinusIndex (Fin n))

/-- A fixed enumeration of the actual plus basis, shared by every input frame. -/
def plusFinBasis {n : ℕ} (b : Module.Basis (Fin n) K V) :
    Module.Basis (Fin (PlusDegree n)) K
      (plusSubmodule (tensorSwap (R := K) (M := V))) :=
  (plusBasis b).reindex (Fintype.equivFin _)

/-- A fixed enumeration of the actual minus basis, shared by every input frame. -/
def minusFinBasis {n : ℕ} (b : Module.Basis (Fin n) K V) :
    Module.Basis (Fin (MinusDegree n)) K
      (minusSubmodule (tensorSwap (R := K) (M := V))) :=
  (minusBasis b).reindex (Fintype.equivFin _)

theorem plusFinBasis_map {n : ℕ} (b : Module.Basis (Fin n) K V) (f : V ≃ₗ[K] V) :
    (plusFinBasis b).map (tensorPlusEquiv f) = plusFinBasis (b.map f) := by
  apply DFunLike.ext
  intro i
  simp only [Module.Basis.map_apply, plusFinBasis, Module.Basis.reindex_apply]
  exact congrArg (fun B => B ((Fintype.equivFin (PlusIndex (Fin n))).symm i))
    (plusBasis_map b f)

theorem minusFinBasis_map {n : ℕ} (b : Module.Basis (Fin n) K V) (f : V ≃ₗ[K] V) :
    (minusFinBasis b).map (tensorMinusEquiv f) = minusFinBasis (b.map f) := by
  apply DFunLike.ext
  intro i
  simp only [Module.Basis.map_apply, minusFinBasis, Module.Basis.reindex_apply]
  exact congrArg (fun B => B ((Fintype.equivFin (MinusIndex (Fin n))).symm i))
    (minusBasis_map b f)

/-- A proved action on every basis vector identifies the genuine transition determinant. -/
theorem determinant_basis_transition {κ W : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup W] [Module K W] (b c : Module.Basis κ K W) (f : Module.End K W)
    (hf : ∀ i, f (b i) = c i) : (b.toMatrix c).det = LinearMap.det f := by
  rw [← Module.Basis.det_apply]
  have hc : (c : κ → W) = f ∘ b := by
    funext i
    exact (hf i).symm
  rw [hc, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- The character is the exact transition law of the actual two tensor bases. -/
theorem tensor_basis_transition_character {n : ℕ} (b c : Module.Basis (Fin n) K V) :
    ((plusFinBasis b).toMatrix (plusFinBasis c)).det =
      ((minusFinBasis b).toMatrix (minusFinBasis c)).det * (b.toMatrix c).det ^ 2 := by
  let f := b.equiv c (Equiv.refl (Fin n))
  have hbc : b.map f = c := by simp [f]
  have hp := plusFinBasis_map b f
  have hm := minusFinBasis_map b f
  rw [hbc] at hp hm
  have hpdet := determinant_basis_transition (plusFinBasis b) (plusFinBasis c)
    (tensorPlusEnd f.toLinearMap) (fun i => congrArg (fun B => B i) hp)
  have hmdet := determinant_basis_transition (minusFinBasis b) (minusFinBasis c)
    (tensorMinusEnd f.toLinearMap) (fun i => congrArg (fun B => B i) hm)
  have hfdet := determinant_basis_transition b c f.toLinearMap (by
    intro i
    change b.equiv c (Equiv.refl (Fin n)) (b i) = c i
    simp only [Module.Basis.equiv_apply, Equiv.refl_apply])
  rw [hpdet, hmdet, hfdet]
  exact tensor_determinant_character b f.toLinearMap

/-- Actual coordinates on the square of the ordinary determinant line. -/
def determinantSquareFrame {n : ℕ} (b : Module.Basis (Fin n) K V) :
    (⋀[K]^n V) ⊗[K] (⋀[K]^n V) ≃ₗ[K] K :=
  (TensorProduct.congr (determinantFrame b) (determinantFrame b)).trans (TensorProduct.lid K K)

@[simp] theorem determinantSquareFrame_tmul {n : ℕ} (b : Module.Basis (Fin n) K V)
    (x y : ⋀[K]^n V) :
    determinantSquareFrame b (x ⊗ₜ[K] y) = determinantFrame b x * determinantFrame b y := by
  simp only [determinantSquareFrame, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]

/-- The tensor-kernel determinant ratio is mapped to the square of the actual determinant. -/
def tensorDeterminantRatioEquiv {n : ℕ} (b : Module.Basis (Fin n) K V) :
    (⋀[K]^(PlusDegree n) (plusSubmodule (tensorSwap (R := K) (M := V)))) ⊗[K]
      Module.Dual K (⋀[K]^(MinusDegree n) (minusSubmodule (tensorSwap (R := K) (M := V)))) ≃ₗ[K]
        (⋀[K]^n V) ⊗[K] (⋀[K]^n V) :=
  ((TensorProduct.congr (determinantFrame (plusFinBasis b))
    (dualDeterminantFrame (minusFinBasis b))).trans (TensorProduct.lid K K)).trans
      (determinantSquareFrame b).symm

@[simp] theorem tensorDeterminantRatioEquiv_coordinate {n : ℕ}
    (b : Module.Basis (Fin n) K V)
    (x : ⋀[K]^(PlusDegree n) (plusSubmodule (tensorSwap (R := K) (M := V))))
    (φ : Module.Dual K (⋀[K]^(MinusDegree n)
      (minusSubmodule (tensorSwap (R := K) (M := V))))) :
    determinantSquareFrame b (tensorDeterminantRatioEquiv b (x ⊗ₜ[K] φ)) =
      determinantFrame (plusFinBasis b) x * dualDeterminantFrame (minusFinBasis b) φ := by
  simp only [tensorDeterminantRatioEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    smul_eq_mul]

theorem determinantSquareFrame_change_basis {n : ℕ}
    (b c : Module.Basis (Fin n) K V) (t : (⋀[K]^n V) ⊗[K] (⋀[K]^n V)) :
    determinantSquareFrame b t = (b.toMatrix c).det ^ 2 * determinantSquareFrame c t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [(determinantSquareFrame b).map_zero,
      (determinantSquareFrame c).map_zero, mul_zero]
  | tmul x y =>
    rw [determinantSquareFrame_tmul, determinantSquareFrame_tmul,
      determinantFrame_change_basis b c x, determinantFrame_change_basis b c y]
    ring
  | add x y hx hy => simp only [(determinantSquareFrame b).map_add,
      (determinantSquareFrame c).map_add, hx, hy, mul_add]

/-- The transition character proves equality of actual maps for every chosen input frame. -/
theorem tensorDeterminantRatioEquiv_basis_independent {n : ℕ}
    (b c : Module.Basis (Fin n) K V) :
    tensorDeterminantRatioEquiv b = tensorDeterminantRatioEquiv c := by
  apply LinearEquiv.ext
  intro t
  apply (determinantSquareFrame b).injective
  induction t using TensorProduct.induction_on with
  | zero => rw [(tensorDeterminantRatioEquiv b).map_zero,
      (tensorDeterminantRatioEquiv c).map_zero]
  | tmul x φ =>
    rw [tensorDeterminantRatioEquiv_coordinate,
      determinantSquareFrame_change_basis b c,
      tensorDeterminantRatioEquiv_coordinate,
      determinantFrame_change_basis (plusFinBasis b) (plusFinBasis c) x,
      dualDeterminantFrame_change_basis (minusFinBasis c) (minusFinBasis b) φ,
      tensor_basis_transition_character b c]
    ring
  | add x y hx hy => simp only [(tensorDeterminantRatioEquiv b).map_add,
      (tensorDeterminantRatioEquiv c).map_add, (determinantSquareFrame b).map_add, hx, hy]


end DeterminantLines

end ArithCoh.Mumford.TensorDeterminantCharacter
