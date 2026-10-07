import RequestProject.Parshin.PrymKernelComparison.ExactSequence
import RequestProject.Parshin.PrymBoundary.Length

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymKernelComparison

section Scalar
variable {R : Type*} [CommRing R]

theorem scalar_packet_surjective (a : R) :
    Function.Surjective (packetMap (LinearMap.mulLeft R a) (LinearMap.id : R →ₗ[R] R)) := by
  intro y
  exact ⟨(0,y),by simp [packetMap]⟩

theorem scalar_detector_range (a : R) :
    LinearMap.range (LinearMap.mulLeft R a) = (Ideal.span {a} : Submodule R R) := by
  ext x
  simp only [LinearMap.mem_range,LinearMap.mulLeft_apply,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩; exact ⟨y,hy.symm⟩
  · rintro ⟨y,hy⟩; exact ⟨y,hy.symm⟩

theorem scalar_projection_range (a : R) :
    LinearMap.range (kernelProjection (LinearMap.mulLeft R a) (LinearMap.id : R →ₗ[R] R)) =
      (Ideal.span {a} : Submodule R R) := by
  ext w
  rw [kernelProjection_range_iff,scalar_detector_range]
  rfl

/-- The regression is an actual kernel vector, not just an assigned index. -/
theorem scalar_kernel_generator (a : R) :
    (-1,a) ∈ LinearMap.ker
      (packetMap (LinearMap.mulLeft R a) (LinearMap.id : R →ₗ[R] R)) := by
  simp [LinearMap.mem_ker,packetMap]

end Scalar

/-- Actual DVR length of the projection cokernel in the scalar regression. -/
theorem scalar_projection_length {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (a : R) (ha : a ≠ 0) :
    Module.length R
      (R ⧸ LinearMap.range (kernelProjection (LinearMap.mulLeft R a) (LinearMap.id : R →ₗ[R] R))) =
      IsDiscreteValuationRing.addVal R a := by
  rw [scalar_projection_range]
  exact ArithCoh.Parshin.PrymBoundary.quotient_length a ha

end ArithCoh.Parshin.PrymKernelComparison
