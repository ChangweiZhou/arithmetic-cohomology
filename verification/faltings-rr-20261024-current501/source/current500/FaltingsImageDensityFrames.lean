import FaltingsImageInsertionDensity
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality

/-! Frame evaluation for the original five-term comparison. It is used with
arithmeticPointH0/H1 and the genuine supported quotient map, not with a chosen
scalar-adjusted determinant identification. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

section TransportedFrames
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Mapping a given frame changes only its index length by the proved rank equality. -/
def imageDensityTransportedBasis (e : V ≃ₗ[ℂ] W)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :
    Module.Basis (Fin (Module.finrank ℂ W)) ℂ W :=
  (b.map e).reindex (finCongr e.finrank_eq)

theorem imageDensityTransportedBasis_vector (e : V ≃ₗ[ℂ] W)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :
    topExteriorTransport e (detVector b) = detVector (imageDensityTransportedBasis e b) := by
  have hv := topExteriorTransport_topDetVector e b
  change topExteriorTransport e (detVector b) = _ at hv
  rw [← topDetVector_reindex_finCongr (b.map e) e.finrank_eq] at hv
  exact hv

theorem imageDensityTransportedBasis_dual (e : V ≃ₗ[ℂ] W)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :
    (topExteriorTransport e).symm.dualMap (detCoordinate b).toLinearMap =
      (detCoordinate (imageDensityTransportedBasis e b)).toLinearMap := by
  apply detExterior_linearMap_ext (imageDensityTransportedBasis e b)
  change detCoordinate b ((topExteriorTransport e).symm
      (detVector (imageDensityTransportedBasis e b))) =
    detCoordinate (imageDensityTransportedBasis e b)
      (detVector (imageDensityTransportedBasis e b))
  have h := (topExteriorTransport e).symm_apply_apply (detVector b)
  rw [imageDensityTransportedBasis_vector e b] at h
  rw [h, detCoordinate_detVector, detCoordinate_detVector]
end TransportedFrames

/-- The actual cohomology determinant map carries the volume vector exactly,
with no hidden scalar and the inverse-dual H1 direction unchanged. -/
theorem imageDensity_cohomologyTransport_vector
    {V0 V1 W0 W1 : Type*}
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1]
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (b0 : Module.Basis (Fin (Module.finrank ℂ V0)) ℂ V0)
    (b1 : Module.Basis (Fin (Module.finrank ℂ V1)) ℂ V1) :
    cohomologyExteriorTransport e0 e1 (detLineVector b0 b1) =
      detLineVector (imageDensityTransportedBasis e0 b0)
        (imageDensityTransportedBasis e1 b1) := by
  simp only [cohomologyExteriorTransport, detLineVector, TensorProduct.congr_tmul,
    imageDensityTransportedBasis_vector, imageDensityTransportedBasis_dual]


#print axioms imageDensity_cohomologyTransport_vector

end ArithCoh.Faltings.RiemannRochConstruction
