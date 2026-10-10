module

public import RequestProject.Archimedean.QuillenHeatZeta_Lemma1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 2: variational port, constrained infimum
Constrained eigenvalueOn; monotonicity and Courant–Fischer lower bound.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section VariationalPort2

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  (emb : V →L[ℝ] L) {B : V →L[ℝ] V →L[ℝ] ℝ}

omit [CompleteSpace V] [CompleteSpace L] in
/-- With no constraint the values are those of the whole sphere. -/
lemma qz_rayleighValuesOn_univ :
    qzRayleighValuesOn emb B Set.univ = qzRayleighValues emb B := by
  rw [qzRayleighValuesOn, qzRayleighValues, Set.inter_univ]

omit [CompleteSpace V] [CompleteSpace L] in
/-- With no constraint the infimum is the principal eigenvalue. -/
lemma qz_eigenvalueOn_univ :
    qzEigenvalueOn emb B Set.univ = qzPrincipalEigenvalue emb B := by
  rw [qzEigenvalueOn, qz_rayleighValuesOn_univ, qzPrincipalEigenvalue]

omit [CompleteSpace V] [CompleteSpace L] in
/-- Positive semidefiniteness bounds the constrained values below. -/
lemma qz_rayleighValuesOn_bddBelow (hco : IsCoercive B) (S : Set V) :
    BddBelow (qzRayleighValuesOn emb B S) :=
  ⟨0, by rintro _ ⟨U, -, rfl⟩; exact qz_bilin_self_nonneg hco U⟩

omit [CompleteSpace V] [CompleteSpace L] in
/-- The constrained infimum is a lower bound on the constrained sphere. -/
lemma qz_eigenvalueOn_le (hco : IsCoercive B) {S : Set V}
    {U : V} (hU : ‖emb U‖ = 1) (hUS : U ∈ S) :
    qzEigenvalueOn emb B S ≤ B U U :=
  csInf_le (qz_rayleighValuesOn_bddBelow emb hco S) ⟨U, ⟨hU, hUS⟩, rfl⟩

omit [CompleteSpace V] [CompleteSpace L] in
/-- Tightening the constraint raises the infimum. -/
lemma qz_principalEigenvalue_le_eigenvalueOn (hco : IsCoercive B) {S : Set V}
    (hne : (qzRayleighSphere emb ∩ S).Nonempty) :
    qzPrincipalEigenvalue emb B ≤ qzEigenvalueOn emb B S := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨U, hU, rfl⟩
  exact qz_principalEigenvalue_le emb hco hU.1

omit [CompleteSpace V] [CompleteSpace L] in
/-- Tightening the constraint raises the infimum (comparison form). -/
lemma qz_eigenvalueOn_mono (hco : IsCoercive B) {S S' : Set V} (hsub : S ⊆ S')
    (hne : (qzRayleighSphere emb ∩ S).Nonempty) :
    qzEigenvalueOn emb B S' ≤ qzEigenvalueOn emb B S := by
  apply csInf_le_csInf (qz_rayleighValuesOn_bddBelow emb hco S') (hne.image _)
  exact Set.image_mono (Set.inter_subset_inter_right _ hsub)

omit [CompleteSpace V] [CompleteSpace L] in
/-- Minimality of the principal eigenvalue: any nonzero weak eigenfunction
has eigenvalue at least `λ₁`. -/
theorem qz_principalEigenvalue_le_of_weak_eigenvector (hco : IsCoercive B)
    {lam : ℝ} {U : V} (hU : U ≠ 0)
    (heig : ∀ W : V, B U W = lam * ⟪emb U, emb W⟫) :
    qzPrincipalEigenvalue emb B ≤ lam := by
  have hUU : B U U = lam * ‖emb U‖ ^ 2 := by
    rw [heig U, real_inner_self_eq_norm_sq]
  have hnz : emb U ≠ 0 := by
    intro h0
    obtain ⟨C, hC, hcoer⟩ := id hco
    have hzero : B U U = 0 := by rw [hUU, h0]; simp
    have hUpos : 0 < ‖U‖ := norm_pos_iff.mpr hU
    nlinarith [hcoer U, mul_pos (mul_pos hC hUpos) hUpos]
  have hpos : 0 < ‖emb U‖ ^ 2 := by
    have := norm_pos_iff.mpr hnz
    positivity
  have hkey := qz_principalEigenvalue_mul_norm_sq_le emb hco U
  rw [hUU] at hkey
  exact le_of_mul_le_mul_right hkey hpos

omit [CompleteSpace V] [CompleteSpace L] in
/-- Every eigenvalue of an orthonormal eigenfamily is at least the
principal one (Courant–Fischer lower bound). -/
theorem qz_principalEigenvalue_le_of_eigen_family (hco : IsCoercive B) {n : ℕ}
    {w : Fin n → V} {lam : Fin n → ℝ}
    (hwnorm : ∀ i, ‖emb (w i)‖ = 1)
    (hweig : ∀ i, ∀ W : V, B (w i) W = lam i * ⟪emb (w i), emb W⟫)
    (i : Fin n) :
    qzPrincipalEigenvalue emb B ≤ lam i := by
  refine qz_principalEigenvalue_le_of_weak_eigenvector emb hco (fun h0 => ?_) (hweig i)
  have h := hwnorm i
  rw [h0] at h
  simp at h


end VariationalPort2

end ArithCoh.Archimedean