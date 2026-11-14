module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinSquare
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinContinuousSquare

/-! Holomorphic spin transition data on the actual plumbing fibre, produced
from fixed normalization spin data. Every transition is the SAME transition
of the previously constructed global line, and its square is the actual
canonical derivative. No global spin line or square compatibility is supplied. -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
include hcharts

def plumbingSpinAtlas : SpinAtlas (plumbingDifferentialAtlas B τ S hcharts
    (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)) :=
  spinAtlasOfContinuousSquare _ (plumbingSpinChange B τ S P e₁ e₂ he₁ he₂)
    (plumbingSpinChange_continuousOn B τ S P e₁ e₂ he₁ he₂)
    (plumbingSpinChange_self B τ S P e₁ e₂ he₁ he₂)
    (plumbingSpinChange_comp B τ S P e₁ e₂ he₁ he₂)
    (plumbingSpinChange_square B τ S P e₁ e₂ he₁ he₂ hcharts)

theorem plumbingSpinAtlas_actual_transition (i j : S.ι ⊕ Unit) (p : Fiber B τ) (z : ℂ) :
    (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j p z =
      (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts).change i j p * z :=
  plumbingSpinChange_apply B τ S P e₁ e₂ he₁ he₂ i j p z

theorem plumbingSpinBundle_holomorphic_transition (i j : S.ι ⊕ Unit) :
    DifferentiableOn ℂ (fun z =>
      (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j
        ((differentialChart B τ S j).symm z) 1)
      (transition (differentialChart B τ S) j i).source :=
  (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts).holomorphic i j

theorem plumbingSpinBundle_actual_square (i j : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source ∩ (differentialChart B τ S j).source) (z : ℂ) :
    ((plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j p z) ^ 2 =
      deriv (transition (differentialChart B τ S) j i) (differentialChart B τ S j p) * z ^ 2 := by
  rw [plumbingSpinChange_apply B τ S P e₁ e₂ he₁ he₂,mul_pow,
    plumbingSpinChange_square B τ S P e₁ e₂ he₁ he₂ hcharts i j p hp]

end ArithCoh.Jorgenson.Degeneration.Plumbing
