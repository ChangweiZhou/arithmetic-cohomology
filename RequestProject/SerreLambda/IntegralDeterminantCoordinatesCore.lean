module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered finite determinant coordinates and exact block permutation signs
Exact original declarations, extracted before the unrelated cone composition.
-/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda
open DRR
open scoped TensorProduct

section IntegralSwap
variable {R : Type*} [CommRing R]
/-- Swap the last two factors, keeping the first factor and its order fixed. -/
def lastTwoSwap {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : ((A × B) × C) ≃ₗ[R] (A × C) × B :=
  (LinearEquiv.prodAssoc R A B C).trans
    (((LinearEquiv.refl R A).prodCongr (LinearEquiv.prodComm R B C)).trans
      (LinearEquiv.prodAssoc R A C B).symm)

@[simp] theorem lastTwoSwap_apply {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (a : A) (b : B) (c : C) :
    lastTwoSwap (R := R) ((a, b), c) = ((a, c), b) := rfl

end IntegralSwap

section FiniteDeterminantCoordinates

variable {K A B C D E : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinate determinant of a direct sum is the product of the two
coordinate determinants, with the same order on both sides. -/
theorem determinantScalar_prod
    (a : Module.Basis ι K A) (b : Module.Basis κ K B)
    (c : Module.Basis ι K C) (d : Module.Basis κ K D)
    (e : A ≃ₗ[K] C) (f : B ≃ₗ[K] D) :
    determinantScalar (a.prod b) (c.prod d) (e.prodCongr f) =
      determinantScalar a c e * determinantScalar b d f := by
  unfold determinantScalar
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : (c.prod d).toMatrix (fun i => (e.prodCongr f) (a.prod b i)) =
      Matrix.fromBlocks (c.toMatrix (fun i => e (a i))) 0 0
        (d.toMatrix (fun i => f (b i))) := by
    ext (i | i) (j | j) <;> simp [Module.Basis.toMatrix_apply]
  rw [hm, Matrix.det_fromBlocks_zero₂₁]

/-- Finite ordered coordinate determinants compose without any unrecorded
choice of an index permutation. -/
theorem determinantScalar_fin_trans {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (hmn : m = n) (hnr : n = r)
    (e : A ≃ₗ[K] B) (f : B ≃ₗ[K] C) :
    determinantScalar (a.reindex (finCongr (hmn.trans hnr))) c (e.trans f) =
      determinantScalar (b.reindex (finCongr hnr)) c f *
        determinantScalar (a.reindex (finCongr hmn)) b e := by
  subst n r
  simpa only [finCongr_refl, Module.Basis.reindex_refl] using
    determinantScalar_trans a b c e f

/-- Ordered concatenation is compatible with the direct-sum product formula. -/
theorem determinantScalar_fin_prod {m n r s : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (d : Module.Basis (Fin s) K D)
    (hmr : m = r) (hns : n = s) (e : A ≃ₗ[K] C) (f : B ≃ₗ[K] D) :
    determinantScalar ((finProdBasis a b).reindex (finCongr (congrArg₂ (· + ·) hmr hns)))
      (finProdBasis c d) (e.prodCongr f) =
      determinantScalar (a.reindex (finCongr hmr)) c e *
        determinantScalar (b.reindex (finCongr hns)) d f := by
  subst r s
  simp only [finCongr_refl, Module.Basis.reindex_refl, finProdBasis,
    determinantScalar_reindex, determinantScalar_prod]

@[simp] theorem finProdBasis_castAdd {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) (i : Fin m) :
    finProdBasis a b (Fin.castAdd n i) = (a i, 0) := by
  simp [finProdBasis]

@[simp] theorem finProdBasis_natAdd {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) (i : Fin n) :
    finProdBasis a b (Fin.natAdd m i) = (0, b i) := by
  simp [finProdBasis]

/-- Reassociation preserves the concatenated order of the three bases. -/
theorem finProdBasis_assoc {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    (((finProdBasis (finProdBasis a b) c).reindex (finCongr (Nat.add_assoc m n r))).map
      (LinearEquiv.prodAssoc K A B C)) = finProdBasis a (finProdBasis b c) := by
  apply DFunLike.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hj : (finCongr (Nat.add_assoc m n r)).symm (Fin.castAdd (n + r) j) =
        Fin.castAdd r (Fin.castAdd n j) := by apply Fin.ext; rfl
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hj]
    simp
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      have hk : (finCongr (Nat.add_assoc m n r)).symm
          (Fin.natAdd m (Fin.castAdd r k)) = Fin.castAdd r (Fin.natAdd m k) := by
        apply Fin.ext; rfl
      rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hk]
      simp
    · intro k
      have hk : (finCongr (Nat.add_assoc m n r)).symm
          (Fin.natAdd m (Fin.natAdd n k)) = Fin.natAdd (m + n) k := by
        apply Fin.ext
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hk]
      simp

/-- Reassociation contributes scalar one, with the rank equality explicit. -/
theorem determinantScalar_fin_assoc {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    determinantScalar
      ((finProdBasis (finProdBasis a b) c).reindex (finCongr (Nat.add_assoc m n r)))
      (finProdBasis a (finProdBasis b c)) (LinearEquiv.prodAssoc K A B C) = 1 := by
  rw [← finProdBasis_assoc a b c]
  exact determinantScalar_map_basis _ _

/-- The sign of the actual ordered block exchange, including its `Fin` cast. -/
theorem sign_finAddFlip_cast (m n : ℕ) :
    Equiv.Perm.sign ((finAddFlip : Fin (m + n) ≃ Fin (n + m)).trans
      (finCongr (Nat.add_comm n m))) = (-1 : ℤˣ) ^ (m * n) := by
  classical
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  dsimp [finAddFlip]
  simp only [Fin.cast_lt_cast]
  simp_rw [← finSumFinEquiv.prod_comp, ← Finset.prod_map_equiv finSumFinEquiv.symm]
  simp only [Equiv.symm_apply_apply, ← Fin.val_fin_lt, Equiv.symm_symm,
    Function.comp_apply, ← Finset.prod_ite_mem_eq (Finset.map _ _),
    Finset.mem_map_equiv, Finset.mem_Ioi, Fintype.prod_sum_type,
    finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.swap_inl,
    finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.swap_inr,
    add_lt_add_iff_left, ← ite_not (α := ℤˣ) (p := _ < _) (y := 1),
    ← ite_and, and_not_self]
  simp [(Fin.isLt _).trans_le, (Fin.isLt _).le.trans, ← pow_mul, Nat.mul_comm]

/-- Exchanging two ordered blocks has exactly the Koszul determinant sign. -/
theorem determinantScalar_finProdBasis_prodComm {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) :
    determinantScalar
      ((finProdBasis a b).reindex (finCongr (Nat.add_comm m n)))
      (finProdBasis b a) (LinearEquiv.prodComm K A B) =
      (-1 : K) ^ (m * n) := by
  classical
  let σ : Equiv.Perm (Fin (n + m)) :=
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans
      (finCongr (Nat.add_comm m n))
  have hb (j : Fin (n + m)) :
      LinearEquiv.prodComm K A B
        (((finProdBasis a b).reindex (finCongr (Nat.add_comm m n))) (σ j)) =
        finProdBasis b a j := by
    simp only [σ, Equiv.trans_apply, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    induction j using Fin.addCases <;>
      simp [finProdBasis, Module.Basis.reindex_apply]
  have hv :
      (fun i => LinearEquiv.prodComm K A B
        (((finProdBasis a b).reindex (finCongr (Nat.add_comm m n))) i)) =
      (finProdBasis b a : Fin (n + m) → B × A) ∘ σ.symm := by
    funext i
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using hb (σ.symm i)
  unfold determinantScalar
  rw [hv, AlternatingMap.map_perm, Module.Basis.det_self, Equiv.Perm.sign_symm]
  rw [show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (n * m) from sign_finAddFlip_cast n m]
  simp [Units.smul_def, zsmul_eq_mul, Nat.mul_comm]

theorem determinantScalar_fin_symm_mul {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (h : m = n) (e : A ≃ₗ[K] B) :
    determinantScalar (b.reindex (finCongr h.symm)) a e.symm *
      determinantScalar (a.reindex (finCongr h)) b e = 1 := by
  subst n
  simpa only [finCongr_refl, Module.Basis.reindex_refl] using
    determinantScalar_symm_mul a b e

theorem determinantScalar_fin_assoc_symm {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    determinantScalar
      ((finProdBasis a (finProdBasis b c)).reindex
        (finCongr (Nat.add_assoc m n r).symm))
      (finProdBasis (finProdBasis a b) c)
      (LinearEquiv.prodAssoc K A B C).symm = 1 := by
  have h := determinantScalar_fin_symm_mul
    (finProdBasis (finProdBasis a b) c) (finProdBasis a (finProdBasis b c))
    (Nat.add_assoc m n r) (LinearEquiv.prodAssoc K A B C)
  rw [determinantScalar_fin_assoc, mul_one] at h
  exact h

/-- The stabilized cone exchanges only its last two ordered factors. -/
theorem determinantScalar_fin_lastTwoSwap {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    determinantScalar
      ((finProdBasis (finProdBasis a b) c).reindex
        (finCongr (Nat.add_right_comm m n r)))
      (finProdBasis (finProdBasis a c) b)
      (lastTwoSwap (R := K) (A := A) (B := B) (C := C)) =
      (-1 : K) ^ (n * r) := by
  rw [lastTwoSwap,
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis a b) c)
      (finProdBasis a (finProdBasis b c))
      (finProdBasis (finProdBasis a c) b)
      (Nat.add_assoc m n r)
      ((congrArg (m + ·) (Nat.add_comm n r)).trans
        (Nat.add_assoc m r n).symm),
    determinantScalar_fin_trans
      (finProdBasis a (finProdBasis b c))
      (finProdBasis a (finProdBasis c b))
      (finProdBasis (finProdBasis a c) b)
      (congrArg (m + ·) (Nat.add_comm n r))
      (Nat.add_assoc m r n).symm]
  rw [determinantScalar_fin_assoc, determinantScalar_fin_assoc_symm,
    determinantScalar_fin_prod a (finProdBasis b c) a (finProdBasis c b)
      rfl (Nat.add_comm n r),
    determinantScalar_finProdBasis_prodComm]
  simp

/-- The canceled middle factor contributes one minus sign per basis vector. -/
theorem determinantScalar_neg {n : ℕ} (a : Module.Basis (Fin n) K A) :
    determinantScalar a a (LinearEquiv.neg K) = (-1 : K) ^ n := by
  change a.det (fun i => -a i) = _
  have h := a.det.toMultilinearMap.map_smul_univ (fun _ => (-1 : K)) a
  change a.det (fun i => (-1 : K) • a i) =
    (∏ _ : Fin n, (-1 : K)) • a.det a at h
  simpa only [neg_one_smul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.Basis.det_self, mul_one] using h

end FiniteDeterminantCoordinates

end ArithCoh.SerreLambda
