module
public import RequestProject.Parshin.AllPrime.Frames
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil

/-- One analytic threshold works for every rational parameter in the tail. -/
theorem rational_analytic_threshold {l : ℝ → Fin 6 → ℝ}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hl : ∀ i, Tendsto (fun t => l t i/Real.log t) atTop (nhds 1))
    (hA : Tendsto (fun t => Complex.normSq (A t).det) atTop (nhds 1)) :
    ∃ N : ℝ, 1024 ≤ N ∧ ∀ u v : ℝ, N ≤ u/v →
      (∀ i, Real.log (u/v)/2 ≤ l (u/v) i) ∧
        1/2 ≤ Complex.normSq (A (u/v)).det := by
  rcases exists_analytic_threshold hl hA with ⟨N,hN,h⟩
  exact ⟨N,hN,fun u v huv => h (u/v) huv⟩

/-- The compact constant is obtained from an attained Gram minimum. -/
theorem compact_uniform_constant {G : ℝ → ℝ} (C : ℝ)
    (hcont : ContinuousOn G (Set.Icc 0 1))
    (hpos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < G t) :
    ∃ K : ℝ, ∀ u v h e Δ δ J : ℝ, 0 < v → 0 ≤ u/v → u/v ≤ 1 →
      noether 3 h e Δ δ →
      h = 3*Real.log v-J-1/2*Real.log (G (u/v)) →
      |Δ-Real.log (|boundary u v|)| ≤ C →
      e ≤ 1/3*Δ-δ-12*J+K := by
  rcases positive_compact_minimum hcont hpos with ⟨m,hm,_,hmin⟩
  refine ⟨compactConstant C m,?_⟩
  intro u v h e Δ δ J hv h0 h1 hN hh hcomparison
  exact compact_chart_bound hv h0 h1 hN hm (hmin (u/v) ⟨h0,h1⟩) hh hcomparison
end ArithCoh.Parshin.AllPrime
