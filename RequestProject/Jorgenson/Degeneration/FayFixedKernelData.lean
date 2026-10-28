module

public import RequestProject.Jorgenson.Degeneration.FayLocalKernelMatching
public import RequestProject.Jorgenson.Degeneration.PlumbingDifferentialOverlap

/-! # Precise fixed-normalization inputs for Fay sewing

Every field concerns the fixed normalization and its fixed quarter-disk
exterior. There is no plumbing parameter in this structure. In particular no
varying differential, contraction, sewing equation or degeneration limit is
supplied as an input. The local principal expansions specify the normalized
third-kind kernel, indexed by the opposite branch's regular tail.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Differentials Plumbing ArithCoh.Jorgenson.Surface

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

structure FixedKernelData (B : BaseCharts X) (S : FiniteHolAtlas X) (e₁ e₂ : S.ι) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_quarter : radius < 1 / 4
  scalarRegular : Fin 2 → Fin 2 → ℂ → ℂ → ℂ
  regular : Fin 2 → Fin 2 → ℂ → AngularFunctions
  regular_holomorphic : ∀ i j, DifferentiableOn ℂ (regular i j) (Metric.closedBall 0 1)
  scalar_realization : ∀ i j z t, scalarRegular i j z (circleMap 0 radius t) = regular i j z t
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  regular_bound : ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
    ∀ w ∈ Metric.sphere (0 : ℂ) radius, ‖scalarRegular i j z w‖ ≤ bound
  seedRegular : Fin 2 → ℂ → ℂ
  seedRegular_holomorphic : ∀ i, DifferentiableOn ℂ (seedRegular i) (Metric.closedBall 0 1)
  seedCoefficients : CoeffSpace
  seedCoefficients_eq : ∀ i n, circleCoefficient (seedRegular i) 1 n = seedCoefficients (i, n)
  seed : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ
  kernel : Fin 2 → Differential (openAtlas S B.exterior B.exterior_nonempty) AngularFunctions
  residue : ℂ
  seed_first : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
    coefficient seed e₁ (B.first x) = residue / B.first x + seedRegular 0 (B.first x)
  seed_second : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
    coefficient seed e₂ (B.second x) = -residue / B.second x + seedRegular 1 (B.second x)
  kernel_first_regular : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
    coefficient (kernel 0) e₁ (B.first x) = regular 0 0 (B.first x)
  kernel_second_regular : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
    coefficient (kernel 1) e₂ (B.second x) = regular 1 1 (B.second x)
  kernel_first_principal : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
    ∀ t, (B.first x - circleMap 0 radius t)⁻¹ - (B.first x)⁻¹ =
      regular 0 1 (B.first x) t - coefficient (kernel 1) e₁ (B.first x) t
  kernel_second_principal : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
    ∀ t, (B.second x - circleMap 0 radius t)⁻¹ - (B.second x)⁻¹ =
      regular 1 0 (B.second x) t - coefficient (kernel 0) e₂ (B.second x) t

namespace FixedKernelData

variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

def columns (D : FixedKernelData B S e₁ e₂) : KernelColumns :=
  KernelColumns.ofExteriorCauchyKernel D.scalarRegular D.radius D.bound D.radius_pos
    D.bound_nonneg D.regular_bound

def coefficients (D : FixedKernelData B S e₁ e₂) (τ : ℂ) : CoeffSpace :=
  D.columns.solvedCoefficients D.seedCoefficients τ

def exterior (D : FixedKernelData B S e₁ e₂) (τ : ℂ) (hτ : ‖τ‖ < D.radius) :
    Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ :=
  sewnExterior D.seed D.kernel (D.coefficients τ) τ D.radius D.radius_pos hτ

theorem regular_identity (D : FixedKernelData B S e₁ e₂) (τ : ℂ)
    (hτ : ‖τ‖ < D.radius) (ha : D.columns.admissible τ) (i : Fin 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    regularKernelTail D.seedRegular D.regular (D.coefficients τ) τ D.radius D.radius_pos hτ i z =
      coefficientFunction (D.coefficients τ) i z :=
  solved_regularKernelTail D.scalarRegular D.regular D.seedRegular D.columns D.seedCoefficients
    τ D.radius D.radius_pos hτ ha (fun _ _ _ => rfl) D.scalar_realization
    D.regular_holomorphic D.seedRegular_holomorphic D.seedCoefficients_eq i hz

theorem coefficients_norm (D : FixedKernelData B S e₁ e₂) (τ : ℂ)
    (ha : D.columns.admissible τ) : ‖D.coefficients τ‖ ≤ 2 * ‖D.seedCoefficients‖ := by
  classical
  change ‖D.columns.solvedCoefficients D.seedCoefficients τ‖ ≤ _
  rw [KernelColumns.solvedCoefficients, dif_pos ha]
  exact D.columns.solution_norm τ ha D.seedCoefficients

end FixedKernelData
end ArithCoh.Jorgenson.Degeneration.Fay
