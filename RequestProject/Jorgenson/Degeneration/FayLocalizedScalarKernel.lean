module

public import RequestProject.Jorgenson.Degeneration.FayScalarCircleFamily
public import RequestProject.Jorgenson.Degeneration.FayCauchyCoefficients

/-! # Zero extension of fixed regular kernel coordinate germs

The scalar regular kernel is needed only on an open neighborhood of the closed
marked disk. Zero extension elsewhere gives continuous pole-circle sections at
every output point, without assuming any global coordinate extension theorem.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Fay

def localizedScalarKernel (U : Opens ℂ) (H : ℂ → ℂ → ℂ) (z w : ℂ) : ℂ := by
  classical
  exact if z ∈ U then H z w else 0

@[simp] theorem localizedScalarKernel_of_mem (U : Opens ℂ) (H : ℂ → ℂ → ℂ)
    {z : ℂ} (hz : z ∈ U) (w : ℂ) : localizedScalarKernel U H z w = H z w := by
  simp only [localizedScalarKernel, if_pos hz]

theorem localizedScalarKernel_joint (U : Opens ℂ) (H : ℂ → ℂ → ℂ) (ρ : ℝ)
    (hH : ContinuousOn (Function.uncurry H) ((U : Set ℂ) ×ˢ Metric.sphere 0 ρ)) :
    ContinuousOn (Function.uncurry (localizedScalarKernel U H)) ((U : Set ℂ) ×ˢ Metric.sphere 0 ρ) := by
  apply hH.congr
  intro p hp
  exact localizedScalarKernel_of_mem U H hp.1 p.2

theorem localizedScalarKernel_holomorphic (U : Opens ℂ) (H : ℂ → ℂ → ℂ) (w : ℂ)
    (hH : DifferentiableOn ℂ (fun z => H z w) U) :
    DifferentiableOn ℂ (fun z => localizedScalarKernel U H z w) U := by
  apply hH.congr
  intro z hz
  exact localizedScalarKernel_of_mem U H hz w

theorem localizedScalarKernel_sectionContinuous (U : Opens ℂ) (H : ℂ → ℂ → ℂ) (ρ : ℝ)
    (hH : ContinuousOn (Function.uncurry H) ((U : Set ℂ) ×ˢ Metric.sphere 0 ρ)) (z : ℂ) :
    ContinuousOn (localizedScalarKernel U H z) (Metric.sphere (0 : ℂ) ρ) := by
  classical
  by_cases hz : z ∈ U
  · have hc := hH.comp (Continuous.prodMk_right z).continuousOn (fun w hw => ⟨hz, hw⟩)
    apply hc.congr
    intro w hw
    exact localizedScalarKernel_of_mem U H hz w
  · apply (continuousOn_const (c := (0 : ℂ))).congr
    intro w hw
    simp only [localizedScalarKernel, if_neg hz]

theorem exists_localizedKernel_bound (U : Fin 2 → Fin 2 → Opens ℂ)
    (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ) (ρ : ℝ)
    (hclosed : ∀ i j, Metric.closedBall (0 : ℂ) 1 ⊆ U i j)
    (hH : ∀ i j, ContinuousOn (Function.uncurry (H i j))
      ((U i j : Set ℂ) ×ˢ Metric.sphere 0 ρ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖localizedScalarKernel (U i j) (H i j) z w‖ ≤ M := by
  apply exists_fixedKernel_bound (fun i j => localizedScalarKernel (U i j) (H i j)) ρ
  intro i j
  exact (localizedScalarKernel_joint (U i j) (H i j) ρ (hH i j)).mono
    (fun p hp => ⟨hclosed i j (Metric.sphere_subset_closedBall hp.1), hp.2⟩)

end ArithCoh.Jorgenson.Degeneration.Fay
