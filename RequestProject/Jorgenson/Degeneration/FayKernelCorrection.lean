module

public import RequestProject.Jorgenson.Degeneration.FayFixedKernelData
public import RequestProject.Jorgenson.Degeneration.SurfacePeriodLinearMaps

/-! # Actual fixed-kernel corrections for arbitrary bounded coefficients

No coefficient equation is assumed. The principal part of each correction
is computed directly, leaving the regular integral tail in both marked charts.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData

open ArithCoh.Jorgenson.Surface Plumbing Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

def correction (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace) (τ : ℂ)
    (hτ : ‖τ‖ < D.radius) : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ :=
  sewnExterior 0 D.kernel a τ D.radius D.radius_pos hτ

def correctionRegular (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace) (τ : ℂ)
    (hτ : ‖τ‖ < D.radius) (i : Fin 2) : ℂ → ℂ :=
  regularKernelTail (fun _ _ => 0) D.regular a τ D.radius D.radius_pos hτ i

theorem correctionRegular_holomorphic (D : FixedKernelData B S e₁ e₂)
    (a : CoeffSpace) (τ : ℂ) (hτ : ‖τ‖ < D.radius) (i : Fin 2) :
    DifferentiableOn ℂ (D.correctionRegular a τ hτ i) (Metric.closedBall 0 1) :=
  regularKernelTail_holomorphic _ D.regular a τ D.radius D.radius_pos hτ
    (fun _ => differentiableOn_const 0) D.regular_holomorphic i

theorem correction_first (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius)
    (x : B.exterior) (hx : (x : X) ∈ B.first.source) (hhi : ‖B.first x‖ < 1) :
    coefficient (D.correction a τ.value hτ) e₁ (B.first x) =
      D.correctionRegular a τ.value hτ 0 (B.first x) -
        τ.value / (B.first x) ^ 2 * coefficientFunction a 1 (τ.value / B.first x) := by
  have hp := integrated_regularizedPrincipal (coefficient (D.kernel 1) e₁ (B.first x))
    (D.regular 0 1 (B.first x)) a 1 τ.value (B.first x) D.radius D.radius_pos hτ
    (D.radius_lt_quarter.trans (B.exterior_norm_first x hx))
    (D.kernel_first_principal x hx hhi)
  change 0 + (weightedIntegralCLM (angularWeight a 0 τ.value D.radius_pos hτ)
    (coefficient (D.kernel 0) e₁ (B.first x)) +
    weightedIntegralCLM (angularWeight a 1 τ.value D.radius_pos hτ)
      (coefficient (D.kernel 1) e₁ (B.first x))) = _
  rw [D.kernel_first_regular x hx hhi, hp]
  unfold correctionRegular regularKernelTail
  ring

theorem correction_second (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius)
    (x : B.exterior) (hx : (x : X) ∈ B.second.source) (hhi : ‖B.second x‖ < 1) :
    coefficient (D.correction a τ.value hτ) e₂ (B.second x) =
      D.correctionRegular a τ.value hτ 1 (B.second x) -
        τ.value / (B.second x) ^ 2 * coefficientFunction a 0 (τ.value / B.second x) := by
  have hp := integrated_regularizedPrincipal (coefficient (D.kernel 0) e₂ (B.second x))
    (D.regular 1 0 (B.second x)) a 0 τ.value (B.second x) D.radius D.radius_pos hτ
    (D.radius_lt_quarter.trans (B.exterior_norm_second x hx))
    (D.kernel_second_principal x hx hhi)
  change 0 + (weightedIntegralCLM (angularWeight a 0 τ.value D.radius_pos hτ)
    (coefficient (D.kernel 0) e₂ (B.second x)) +
    weightedIntegralCLM (angularWeight a 1 τ.value D.radius_pos hτ)
      (coefficient (D.kernel 1) e₂ (B.second x))) = _
  rw [D.kernel_second_regular x hx hhi, hp]
  unfold correctionRegular regularKernelTail
  ring

theorem correction_chain_zero (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace)
    (τ : ℂ) (hτ : ‖τ‖ < D.radius) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (hzero : ∀ j, C.integral (D.kernel j) = 0) : C.integral (D.correction a τ hτ) = 0 := by
  unfold correction sewnExterior exteriorCorrection
  rw [C.integral_add, C.integral_add, C.integral_map, C.integral_map, hzero 0, hzero 1]
  simp only [map_zero, add_zero]
  exact (C.integralLinearMap.map_zero)

end ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData
