module

public import RequestProject.Jorgenson.Degeneration.FayCompletePlumbingForms
public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingChartChains

/-! # Fixed B-cycles and the precise fixed Riemann-bilinear coupling input

All data here live on the fixed normalization. The coupling identity is the
classical equality between a normalized third-kind B-period and the first-kind
Abel integral, including its two marked-disk primitive corrections. There is
no varying period, degeneration limit or sewing estimate among the fields.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Plumbing Differentials

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

structure FixedBPeriodData (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) where
  oldSegments : ι → ℕ
  oldB : ∀ i, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (oldSegments i)
  oldB_closed : ∀ i, (oldB i).finish = (oldB i).start
  crossing : CrossingArc B S r hr hr1
  bilinearCoupling : ∀ i,
    (oldB i).integral (N.data (Sum.inr ())).seed =
      crossing.chain.integral (N.data (Sum.inl i)).seed +
        regularCrossingLimit (N.fixed (Sum.inl i)).seedCoefficients r

namespace FixedBPeriodData

variable {N : NormalizedSeedCollection (ι := ι) B S e₁ e₂}
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}

def oldPeriodMatrix (P : FixedBPeriodData N r hr hr1) (i j : ι) : ℂ :=
  (P.oldB i).integral (N.data (Sum.inl j)).seed

def coupling (P : FixedBPeriodData N r hr hr1) (i : ι) : ℂ :=
  (P.oldB i).integral (N.data (Sum.inr ())).seed

def cornerConstant (P : FixedBPeriodData N r hr hr1) : ℂ :=
  P.crossing.chain.integral (N.data (Sum.inr ())).seed +
    (-2 * (N.data (Sum.inr ())).residue * (Real.log r : ℂ) +
      regularCrossingLimit (N.fixed (Sum.inr ())).seedCoefficients r)

def segments (P : FixedBPeriodData N r hr hr1) : ι ⊕ Unit → ℕ :=
  Sum.elim P.oldSegments (fun _ => P.crossing.n + 1)

end FixedBPeriodData
end ArithCoh.Jorgenson.Degeneration.Fay
