module

public import RequestProject.Archimedean.WentworthHaarFiniteDeterminantExpansion
public import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

/-!
# Finite tuple coefficients and the actual finite Haar determinant

UNCOMPILED CANDIDATE. This counts the ordered parametrizations of an n-element
subfamily and cancels precisely the same n! as in the Haar presentation series.
Repeated-index determinants vanish. The intended result identifies the finite
tuple expansion with the literal identity-plus-pairing matrix determinant.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle

private noncomputable def tupleImageEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (hs : s.card = n) :
    {t : Fin n → ι // Finset.univ.image t = s} ≃ (Fin n ≃ s) where
  toFun t := by
    let f : Fin n → s := fun i => ⟨t.val i, by
      have hi : t.val i ∈ Finset.univ.image t.val :=
        Finset.mem_image_of_mem t.val (Finset.mem_univ i)
      exact (congrArg (fun q : Finset ι => t.val i ∈ q) t.property).mp hi⟩
    apply Equiv.ofBijective f
    apply (Fintype.bijective_iff_surjective_and_card f).2
    constructor
    · intro y
      have hy : y.val ∈ Finset.univ.image t.val := by
        rw [t.property]
        exact y.property
      obtain ⟨i, hi, hiy⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext hiy⟩
    · rw [Fintype.card_fin, Fintype.card_coe, hs]
  invFun e := ⟨fun i => (e i).val, by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    rfl
  right_inv e := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl

/-- The finite-index version of the same factorial-normalized tuple formula. -/
def haarFiniteDeterminantCoefficient
    {ι : Type*} [Fintype ι] (u v : ι → H) (n : ℕ) : ℂ :=
  ∑ t : Fin n → ι,
    Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) / (n.factorial : ℂ)

private theorem tuple_fiber_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H)
    (n : ℕ) (s : Finset ι) (hs : s.card = n) :
    (∑ t : {t : Fin n → ι // Finset.univ.image t = s},
      Matrix.det (fun i j => inner ℂ (v (t.val i)) (u (t.val j))) /
        (n.factorial : ℂ)) =
      Matrix.det (fun i j : s => inner ℂ (v i.val) (u j.val)) := by
  classical
  let e₀ : Fin n ≃ s := (Finset.equivFinOfCardEq hs).symm
  have hcard : Fintype.card {t : Fin n → ι // Finset.univ.image t = s} = n.factorial := by
    rw [Fintype.card_congr (tupleImageEquiv s hs), Fintype.card_equiv e₀, Fintype.card_fin]
  have hdet (t : {t : Fin n → ι // Finset.univ.image t = s}) :
      Matrix.det (fun i j => inner ℂ (v (t.val i)) (u (t.val j))) =
        Matrix.det (fun i j : s => inner ℂ (v i.val) (u j.val)) := by
    let e : Fin n ≃ s := tupleImageEquiv s hs t
    exact Matrix.det_submatrix_equiv_self e
      (fun i j : s => inner ℂ (v i.val) (u j.val))
  simp_rw [hdet]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hn]

/-- Grouping the finite tuple coefficient by its actual image removes all
repetitions and cancels the n! ordered parametrizations of each subfamily. -/
theorem haarFiniteDeterminantCoefficient_eq_principal_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) (n : ℕ) :
    haarFiniteDeterminantCoefficient u v n =
      ∑ s : Finset ι, if s.card = n then
        Matrix.det (fun i j : s => inner ℂ (v i.val) (u j.val)) else 0 := by
  classical
  unfold haarFiniteDeterminantCoefficient
  rw [← Fintype.sum_fiberwise
    (fun t : Fin n → ι => Finset.univ.image t)
    (fun t : Fin n → ι =>
      Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) / (n.factorial : ℂ))]
  apply Finset.sum_congr rfl
  intro s hmem
  by_cases hs : s.card = n
  · rw [if_pos hs]
    exact tuple_fiber_sum u v n s hs
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro t ht
    have hnot : ¬ Function.Injective t.val := by
      intro hinj
      have hc := Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) hinj
      rw [t.property, Finset.card_univ, Fintype.card_fin] at hc
      exact hs hc
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot
    have hd : Matrix.det (fun i j => inner ℂ (v (t.val i)) (u (t.val j))) = 0 :=
      Matrix.det_zero_of_row_eq hne (by funext k; rw [hij])
    rw [hd, zero_div]

/-- The original finite identity-plus-pairing determinant is the sum of its
factorial-normalized tuple coefficients through the actual finite dimension. -/
theorem haar_finite_det_eq_sum_tuple_coefficients
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) :
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + inner ℂ (v i) (u j)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), haarFiniteDeterminantCoefficient u v n := by
  classical
  rw [haar_finite_det_identity_add_expansion]
  simp_rw [haarFiniteDeterminantCoefficient_eq_principal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hc : s.card ∈ Finset.range (Fintype.card ι + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  simp [eq_comm, hc]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
