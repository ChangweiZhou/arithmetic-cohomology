module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains

/-! # Extending an actual chart chain by one segment

Appending a single smooth coordinate segment preserves every existing segment
and its joins. This provides the finite construction used to prove existence of
exterior arcs on a connected surface, rather than assuming an arc as extra data.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain

open ArithCoh.Jorgenson.Surface

universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M} {n : ℕ}

def appendSegment (C : ChartChain S n) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hjoin : C.finish = (S.chart i).symm (γ 0)) : ChartChain S (n + 1) where
  index := Fin.lastCases i C.index
  curve := Fin.lastCases γ C.curve
  smooth k := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [Fin.lastCases_last] using hγ
    · simpa only [Fin.lastCases_castSucc] using C.smooth j
  mem k := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [Fin.lastCases_last] using hmem
    · simpa only [Fin.lastCases_castSucc] using C.mem j
  join k := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last] using hjoin
    · simpa only [Fin.lastCases_castSucc, Fin.succ_castSucc] using C.join j

@[simp] theorem appendSegment_start (C : ChartChain S n) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hjoin : C.finish = (S.chart i).symm (γ 0)) :
    (C.appendSegment i γ hγ hmem hjoin).start = C.start := by
  change (S.chart (Fin.lastCases i C.index ((0 : Fin (n + 1)).castSucc))).symm
    (Fin.lastCases γ C.curve ((0 : Fin (n + 1)).castSucc) 0) = C.start
  simp only [Fin.lastCases_castSucc]
  rfl

@[simp] theorem appendSegment_finish (C : ChartChain S n) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hjoin : C.finish = (S.chart i).symm (γ 0)) :
    (C.appendSegment i γ hγ hmem hjoin).finish = (S.chart i).symm (γ 1) := by
  simp [finish, appendSegment]

end ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain
