module

public import RequestProject.Jorgenson.Degeneration.FayFixedScalarKernelData

/-! # Classical scalar fixed-kernel data supplies the sewing interface

All Banach holomorphy, bounded coefficient sequences and uniform kernel
constants are derived. The only remaining fixed input consists of the scalar
normalization kernel and seed facts stated in FixedScalarKernelData.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Complex
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

def kernelBound (D : FixedScalarKernelData B S e₁ e₂) : ℝ :=
  Classical.choose (exists_localizedKernel_bound D.regularOpen D.regularScalar D.radius D.closedDisk D.regular_joint)

theorem kernelBound_spec (D : FixedScalarKernelData B S e₁ e₂) :
    0 ≤ D.kernelBound ∧ ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) D.radius, ‖D.totalRegular i j z w‖ ≤ D.kernelBound :=
  Classical.choose_spec (exists_localizedKernel_bound D.regularOpen D.regularScalar D.radius D.closedDisk D.regular_joint)

theorem regular_holomorphic (D : FixedScalarKernelData B S e₁ e₂) (i j : Fin 2) :
    DifferentiableOn ℂ (D.regular i j) (Metric.closedBall 0 1) := by
  have hc := localizedScalarKernel_joint (D.regularOpen i j) (D.regularScalar i j)
    D.radius (D.regular_joint i j)
  have hs (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) D.radius) :
      DifferentiableOn ℂ (fun z => D.totalRegular i j z w) (D.regularOpen i j) :=
    localizedScalarKernel_holomorphic _ _ w (D.regular_scalar_holomorphic i j w hw)
  exact (angularKernelFamily_holomorphic _ D.radius D.radius_pos
    (D.regularOpen i j).isOpen hc hs).mono (D.closedDisk i j)

/-- Construct the complete existing fixed-kernel sewing interface using
only scalar fixed-normalization facts. -/
def toFixedKernelData (D : FixedScalarKernelData B S e₁ e₂) : FixedKernelData B S e₁ e₂ where
  radius := D.radius
  radius_pos := D.radius_pos
  radius_lt_quarter := D.radius_lt_quarter
  scalarRegular := D.totalRegular
  regular := D.regular
  regular_holomorphic := D.regular_holomorphic
  scalar_realization i j z t := (D.regular_realization i j z t).symm
  bound := D.kernelBound
  bound_nonneg := D.kernelBound_spec.1
  regular_bound := D.kernelBound_spec.2
  seedRegular := D.seedRegular
  seedRegular_holomorphic := D.seedRegular_holomorphic
  seedCoefficients := fixedSeedCoefficients D.seedRegular D.seedRegular_holomorphic
  seedCoefficients_eq i n := (fixedSeedCoefficients_apply D.seedRegular D.seedRegular_holomorphic i n).symm
  seed := D.seed
  kernel := D.kernel
  residue := D.residue
  seed_first := D.seed_first
  seed_second := D.seed_second
  kernel_first_regular := by
    intro x hx hr
    apply BoundedContinuousFunction.ext
    intro t
    rw [D.kernel_apply 0 e₁ (marked_point_target e₁ B.first D.first_chart x hx), D.regular_apply 0 0 hr.le]
    exact D.kernel_first_regular x hx hr _ (poleAngle D.radius D.radius_pos t).property
  kernel_second_regular := by
    intro x hx hr
    apply BoundedContinuousFunction.ext
    intro t
    rw [D.kernel_apply 1 e₂ (marked_point_target e₂ B.second D.second_chart x hx), D.regular_apply 1 1 hr.le]
    exact D.kernel_second_regular x hx hr _ (poleAngle D.radius D.radius_pos t).property
  kernel_first_principal := by
    intro x hx hr t
    rw [D.regular_apply 0 1 hr.le, D.kernel_apply 1 e₁ (marked_point_target e₁ B.first D.first_chart x hx)]
    exact D.kernel_first_principal x hx hr _ (poleAngle D.radius D.radius_pos t).property
  kernel_second_principal := by
    intro x hx hr t
    rw [D.regular_apply 1 0 hr.le, D.kernel_apply 0 e₂ (marked_point_target e₂ B.second D.second_chart x hx)]
    exact D.kernel_second_principal x hx hr _ (poleAngle D.radius D.radius_pos t).property

end ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData
