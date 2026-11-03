import RequestProject.Infrastructure.DetStep
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bases along a point step

General infrastructure over a nontrivial commutative ring `B`.

* `kerBasis`: for `0 → N → M → L → 0` with `L` a line, and a basis `h` of `M` whose vector
  `h 0` maps to the generator of `L`, the basis `h (j+1) − c_j h 0` of `N`, with
  `c_j = b(h(j+1))` (`kerBasis_apply`).
* `det_rotate_unipotent`: the adapted basis `(h 1 − c₀ h 0, …, h r − c_{r−1} h 0, h 0)` has
  determinant `(−1)^r` against `h`.
* `splitOfLifts`: for `0 → L → M' → M → 0` and lifts `ℓ_j` of a basis `b` of `M`, the splitting
  of `L → M'` with coordinates `b.repr ∘ c`.
-/

noncomputable section

open Module

namespace ArithCoh.Infrastructure

variable {B : Type*} [CommRing B] [Nontrivial B]

/-! ### The rotation determinant -/

/-- The matrix with columns `e_{j+1} − c_j e_0` (`j < r`) and `e_0`. -/
def rotMat {r : ℕ} (c : Fin r → B) : Matrix (Fin (r + 1)) (Fin (r + 1)) B :=
  fun i j => Fin.lastCases (if i = 0 then 1 else 0)
    (fun j' => (if i = j'.succ then 1 else 0) - (if i = 0 then c j' else 0)) j

lemma rotMat_det {r : ℕ} (c : Fin r → B) : (rotMat c).det = (-1) ^ r := by
  set τ := (finRotate (r + 1)).symm
  have hB : ((rotMat c).submatrix id τ).det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp only [Matrix.submatrix_apply, id]
      refine Fin.cases ?_ (fun i' => ?_) i
      · have : τ 0 = Fin.last r := by
          rw [Equiv.symm_apply_eq, finRotate_last]
        rw [this, rotMat, Fin.lastCases_last, if_pos rfl]
      · have : τ i'.succ = i'.castSucc := by
          rw [Equiv.symm_apply_eq, finRotate_succ_apply, Fin.coeSucc_eq_succ]
        rw [this, rotMat, Fin.lastCases_castSucc, if_pos rfl, if_neg (Fin.succ_ne_zero _), sub_zero]
    · intro i j hji
      simp only [Matrix.submatrix_apply, id]
      have hi : i ≠ 0 := by
        intro h; subst h; exact absurd hji (by simp)
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      revert hji
      refine Fin.cases ?_ (fun j' => ?_) j <;> intro hji
      · have : τ 0 = Fin.last r := by rw [Equiv.symm_apply_eq, finRotate_last]
        rw [this, rotMat, Fin.lastCases_last, if_neg (Fin.succ_ne_zero _)]
      · have : τ j'.succ = j'.castSucc := by
          rw [Equiv.symm_apply_eq, finRotate_succ_apply, Fin.coeSucc_eq_succ]
        rw [this, rotMat, Fin.lastCases_castSucc, if_neg (Fin.succ_ne_zero _), sub_zero, if_neg]
        intro h
        simp only [id] at hji
        rw [h] at hji
        exact lt_irrefl _ hji
  have hp := Matrix.det_permute' τ (rotMat c)
  rw [hB] at hp
  have hs : (Equiv.Perm.sign τ : B) = (-1) ^ r := by
    rw [Equiv.Perm.sign_symm, sign_finRotate]; push_cast; ring
  rw [hs] at hp
  have h2 : ((-1 : B) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(-1 : B) ^ r) * hp - (rotMat c).det * h2

/-- **The rotation determinant.** If `T = (h 1 − c₀ h 0, …, h r − c_{r−1} h 0, h 0)` in the
indexing `Fin (finrank)`, then `h.det T = (−1)^r`. -/
theorem det_rotate_unipotent {M : Type*} [AddCommGroup M] [Module B M]
    (h : Basis (Fin (finrank B M)) B M) {r : ℕ} (hM : finrank B M = r + 1)
    (T : Fin (finrank B M) → M) (c : Fin r → B)
    (hT1 : ∀ j : Fin r, T (Fin.cast hM.symm j.castSucc) =
      h (Fin.cast hM.symm j.succ) - c j • h (Fin.cast hM.symm 0))
    (hT2 : T (Fin.cast hM.symm (Fin.last r)) = h (Fin.cast hM.symm 0)) :
    h.det T = (-1) ^ r := by
  rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr hM), ← rotMat_det c]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, finCongr_symm,
    finCongr_apply]
  have hrep : ∀ (x : Fin (r + 1)), h.repr (h (Fin.cast hM.symm x)) (Fin.cast hM.symm i) =
      if i = x then 1 else 0 := by
    intro x
    rw [Basis.repr_self, Finsupp.single_apply]
    by_cases hx : i = x
    · subst hx; simp
    · rw [if_neg (fun e => hx (Fin.ext (by have := congrArg Fin.val e; simpa using this.symm))),
        if_neg hx]
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [hT2, hrep, rotMat, Fin.lastCases_last]
  · rw [hT1, map_sub, map_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, hrep, hrep, rotMat, Fin.lastCases_castSucc, smul_eq_mul, mul_ite,
      mul_one, mul_zero]

/-! ### The basis of the kernel -/

section Ker

variable {N M L : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B M]
  [AddCommGroup L] [Module B L] {a : N →ₗ[B] M} {b : M →ₗ[B] L} (ha : Function.Injective a)
  (hab : ∀ y, b (a y) = 0) (hker : ∀ x, b x = 0 → ∃ y, a y = x) (bL : Basis Unit B L) {r : ℕ}
  (h : Basis (Fin (r + 1)) B M) (h0 : b (h 0) = bL ())

/-- `c_j`: the coordinate of `b(h(j+1))`. -/
def kerCoeff (j : Fin r) : B := bL.coord () (b (h j.succ))

include h0 in
lemma kerVec_mem (j : Fin r) : b (h j.succ - kerCoeff (b := b) bL h j • h 0) = 0 := by
  rw [map_sub, map_smul, h0, kerCoeff, ← eq_coord_smul, sub_self]

/-- The vectors `h(j+1) − c_j h 0` of `N`. -/
def kerVec (j : Fin r) : N := (hker _ (kerVec_mem bL h h0 j)).choose

lemma a_kerVec (j : Fin r) : a (kerVec hker bL h h0 j) = h j.succ - kerCoeff (b := b) bL h j • h 0 :=
  (hker _ (kerVec_mem bL h h0 j)).choose_spec

include ha hab in
lemma kerVec_li : LinearIndependent B (kerVec hker bL h h0) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : a (∑ i, g i • kerVec hker bL h h0 i) = 0 := by rw [hg, map_zero]
  rw [map_sum] at h1
  simp only [map_smul, a_kerVec, smul_sub, smul_smul, Finset.sum_sub_distrib] at h1
  have h2 := congrArg (fun v => h.repr v j.succ) h1
  simp only [map_sub, map_sum, map_smul, Basis.repr_self, Finsupp.sub_apply,
    Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, Fin.succ_ne_zero, if_false, mul_zero, Finset.sum_const_zero, sub_zero,
    map_zero, Finsupp.coe_zero, Pi.zero_apply, Fin.succ_inj, mul_ite, mul_one] at h2
  rw [Finset.sum_ite_eq'] at h2
  simpa [(Fin.succ_ne_zero j).symm] using h2

include ha hab in
lemma kerVec_sp : ⊤ ≤ Submodule.span B (Set.range (kerVec hker bL h h0)) := by
  intro y _
  set R := h.repr (a y)
  have hy : a y = R 0 • h 0 + ∑ j : Fin r, R j.succ • h j.succ := by
    conv_lhs => rw [← h.sum_repr (a y)]
    rw [Fin.sum_univ_succ]
  have hb : R 0 + ∑ j : Fin r, R j.succ * kerCoeff (b := b) bL h j = 0 := by
    have := congrArg (bL.coord ()) (hab y)
    rw [hy] at this
    simp only [map_add, map_sum, map_smul, h0, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero] at this
    simpa [kerCoeff, Basis.coord_apply] using this
  have hy' : y = ∑ j : Fin r, R j.succ • kerVec hker bL h h0 j := by
    apply ha
    rw [map_sum]
    simp only [map_smul, a_kerVec, smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [hy, ← Finset.sum_smul]
    have : R 0 = -∑ j : Fin r, R j.succ * kerCoeff (b := b) bL h j := by linear_combination hb
    rw [this, neg_smul]
    abel
  rw [hy']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **The basis `h(j+1) − c_j h 0` of the kernel.** -/
def kerBasis : Basis (Fin r) B N :=
  Basis.mk (kerVec_li ha hab hker bL h h0) (kerVec_sp ha hab hker bL h h0)

lemma a_kerBasis (j : Fin r) :
    a (kerBasis ha hab hker bL h h0 j) = h j.succ - kerCoeff (b := b) bL h j • h 0 := by
  rw [kerBasis, Basis.mk_apply, a_kerVec]

end Ker

/-! ### Splittings from lifts -/

section Lifts

variable {L M' M : Type*} [AddCommGroup L] [Module B L] [AddCommGroup M'] [Module B M']
  [AddCommGroup M] [Module B M] {δ : L →ₗ[B] M'} {c : M' →ₗ[B] M} (hδ : Function.Injective δ)
  (hkerc : ∀ x, c x = 0 → ∃ y, δ y = x) (hcδ : ∀ y, c (δ y) = 0) {m : ℕ}
  (b : Basis (Fin m) B M) (ℓ : Fin m → M') (hℓ : ∀ j, c (ℓ j) = b j)

/-- **The splitting of `L → M'` attached to lifts `ℓ` of a basis of `M`.** -/
def splitOfLifts : Split δ m where
  ℓ := ℓ
  π := (LinearEquiv.funCongrLeft B B (Equiv.refl _)).toLinearMap ∘ₗ
    (Finsupp.linearEquivFunOnFinite B B (Fin m)).toLinearMap ∘ₗ b.repr.toLinearMap ∘ₗ c
  π_u y := by
    funext j
    simp [hcδ]
  π_ℓ j := by
    funext j'
    simp [hℓ, Finsupp.single_apply, Pi.single_apply, eq_comm]
  ker x hx := by
    apply hkerc
    apply b.repr.injective
    ext j
    have := congrFun hx j
    simpa using this
  inj := hδ

lemma splitOfLifts_ℓ (j) : (splitOfLifts hδ hkerc hcδ b ℓ hℓ).ℓ j = ℓ j := rfl

end Lifts

end ArithCoh.Infrastructure
