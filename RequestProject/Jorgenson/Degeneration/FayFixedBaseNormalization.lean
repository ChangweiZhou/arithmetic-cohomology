module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceOpenDifferentials
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains

/-! # Precise fixed-base normalized first-kind differential input

All objects here belong to the fixed normalization, with no plumbing
parameter. A regular exterior covector has holomorphic marked-disk germs
that agree with its actual coefficients. The classical completeness statement
for the fixed normalized first-kind basis gives the expansion by its actual
fixed A-periods, hence uniqueness when those periods vanish.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Plumbing Differentials

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (S : FiniteHolAtlas X) (e₁ e₂ : S.ι)

/-- The precise regular-at-the-punctures condition, stated entirely on the
fixed normalization and its actual exterior coefficient functions. -/
def RegularFixedExterior (ω : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ) : Prop :=
  ∃ f : Fin 2 → ℂ → ℂ,
    (∀ i, DifferentiableOn ℂ (f i) (Metric.ball 0 1)) ∧
    (∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
      coefficient ω e₁ (B.first x) = f 0 (B.first x)) ∧
    (∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
      coefficient ω e₂ (B.second x) = f 1 (B.second x))

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The allowed classical fixed normalized first-kind basis fact. The
expansion concerns only regular fixed-base covectors and fixed A-cycles.
It assumes no varying form, sewing equation or degeneration asymptotic. -/
structure FixedNormalizedFirstKindBasis (m : ι → ℕ)
    (A : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m a)) where
  form : ι → Differential S ℂ
  normalized : ∀ a j, (A a).integral (restrict (form j) B.exterior B.exterior_nonempty) =
    if a = j then 1 else 0
  complete : ∀ ω : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ,
    RegularFixedExterior B S e₁ e₂ ω →
    ∀ i z, z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target →
      coefficient ω i z = ∑ a, (A a).integral ω * coefficient (form a) i z

namespace FixedNormalizedFirstKindBasis

variable {B S e₁ e₂} {m : ι → ℕ}
variable {A : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m a)}

theorem zero_of_periods (F : FixedNormalizedFirstKindBasis B S e₁ e₂ m A)
    (ω : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ)
    (hreg : RegularFixedExterior B S e₁ e₂ ω) (hzero : ∀ a, (A a).integral ω = 0)
    (i : S.ι) (z : ℂ) (hz : z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target) :
    coefficient ω i z = 0 := by
  rw [F.complete ω hreg i z hz]
  simp only [hzero, zero_mul, Finset.sum_const_zero]

end FixedNormalizedFirstKindBasis
end ArithCoh.Jorgenson.Degeneration.Fay
