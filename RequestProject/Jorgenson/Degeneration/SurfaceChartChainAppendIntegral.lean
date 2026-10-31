module

public import RequestProject.Jorgenson.Degeneration.SurfaceChartChainExtension

/-! # The actual integral of a chart chain with one appended segment -/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain

open ArithCoh.Jorgenson.Surface

universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M} {n : ℕ}

theorem appendSegment_integral (C : ChartChain S n) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hjoin : C.finish = (S.chart i).symm (γ 0)) (ω : Differential S ℂ) :
    (C.appendSegment i γ hγ hmem hjoin).integral ω = C.integral ω + period ω i γ := by
  change (∑ k : Fin (n + 1 + 1),
    period ω (Fin.lastCases i C.index k) (Fin.lastCases γ C.curve k)) = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  rfl

end ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain
