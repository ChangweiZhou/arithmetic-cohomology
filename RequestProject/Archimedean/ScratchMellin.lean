module
public import RequestProject.Archimedean.MellinZeta_PerMode
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ArithCoh.Archimedean
section Scratch
variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B}
example (W : WeylLowerBound D) {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (∫ t in Set.Ioi (0:ℝ),
        ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
        = ((D.eigval (n+1) : ℂ)^(-s)) * Complex.Gamma s := by
  have hs0 : 0 < s.re := by linarith [hs]
  have hlam := eigval_pos_of_weyl W n
  have hme := mellin_exp_neg (s := s) (lam := D.eigval (n+1)) hs0 hlam
  unfold mellin at hme
  trace_state
  simp only [smul_eq_mul] at hme
  trace_state
  sorry
end Scratch
end ArithCoh.Archimedean
