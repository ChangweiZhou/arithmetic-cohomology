module

public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Exact-body narrow core for the original tensor chart construction. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace ArithCoh.Geom

universe u
variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
  {g g' g'' : ChartCocycle U}
  (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)

/-- Componentwise multiplication for the already-constructed compatible tuples. -/
def chartSecMul {W : X.Opens} (s : ChartSec U g W) (t : ChartSec U g' W) :
    ChartSec U g'' W :=
  ⟨fun i => s.1 i * t.1 i, by
    intro i j
    change resO _ (s.1 i * t.1 i) =
      resO _ (g''.transition i j) * resO _ (s.1 j * t.1 j)
    rw [map_mul, hg, map_mul, map_mul, s.compat i j, t.compat i j]
    ring⟩

@[simp] lemma chartSecMul_apply {W : X.Opens} (s : ChartSec U g W)
    (t : ChartSec U g' W) (i : ι) : (chartSecMul hg s t).1 i = s.1 i * t.1 i := rfl

/-- The componentwise product is bilinear over the actual structure-section ring. -/
def chartSecMulLinear (W : X.Opens) :
    ChartSec U g W →ₗ[Γ(X, W)] ChartSec U g' W →ₗ[Γ(X, W)] ChartSec U g'' W :=
  LinearMap.mk₂ _ (chartSecMul hg)
    (fun s s' t => ChartSec.ext' fun i => by
      change (s.1 i + s'.1 i) * t.1 i = s.1 i * t.1 i + s'.1 i * t.1 i
      exact add_mul _ _ _)
    (fun r s t => ChartSec.ext' fun i => by
      change (resO inf_le_left r * s.1 i) * t.1 i =
        resO inf_le_left r * (s.1 i * t.1 i)
      exact mul_assoc _ _ _)
    (fun s t t' => ChartSec.ext' fun i => by
      change s.1 i * (t.1 i + t'.1 i) = s.1 i * t.1 i + s.1 i * t'.1 i
      exact mul_add _ _ _)
    (fun r s t => ChartSec.ext' fun i => by
      change s.1 i * (resO inf_le_left r * t.1 i) =
        resO inf_le_left r * (s.1 i * t.1 i)
      ring)

lemma chartSecMul_res {W W' : X.Opens} (h : W' ≤ W)
    (s : ChartSec U g W) (t : ChartSec U g' W) :
    chartRes h (chartSecMul hg s t) = chartSecMul hg (chartRes h s) (chartRes h t) := by
  apply ChartSec.ext'
  intro i
  change resO _ (s.1 i * t.1 i) = resO _ (s.1 i) * resO _ (t.1 i)
  exact map_mul _ _ _

end ArithCoh.Geom

