import FaltingsChiInsertion.FaltingsRRActualCompatibleExtensionCohomology
noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.DRR.InsertionMaps
namespace ArithCoh.Archimedean.ComplexPointInsertion
section TopTransport

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Actual exterior transport, with its rank equality displayed. -/
def topExteriorTransport (e : V ≃ₗ[ℂ] W) : TopExterior V ≃ₗ[ℂ] TopExterior W :=
  (exteriorMapEquiv (Module.finrank ℂ V) e).trans
    (exteriorDegreeCongr W e.finrank_eq)

/-- Transport of the ordered generator requires no determinant frame. -/
theorem topExteriorTransport_topDetVector {n : ℕ}
    (e : V ≃ₗ[ℂ] W) (b : Module.Basis (Fin n) ℂ V) :
    topExteriorTransport e (topDetVector b) = topDetVector (b.map e) := by
  have hn := basisLength_eq_finrank b
  subst n
  change exteriorDegreeCongr W e.finrank_eq
      (exteriorMapEquiv (Module.finrank ℂ V) e (detVector b)) =
    exteriorDegreeCongr W e.finrank_eq (detVector (b.map e))
  rw [exteriorMapEquiv_detVector]

end TopTransport
section CohomologyTransport
variable {A0 A1 A0' A1' : Type*}
  [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1]
  [AddCommGroup A0'] [Module ℂ A0'] [AddCommGroup A1'] [Module ℂ A1']

/-- Covariant H0 and inverse-dual H1 transport on the actual exterior line. -/
def cohomologyExteriorTransport (e0 : A0 ≃ₗ[ℂ] A0') (e1 : A1 ≃ₗ[ℂ] A1') :
    CohomologyLine A0 A1 ≃ₗ[ℂ] CohomologyLine A0' A1' :=
  TensorProduct.congr (topExteriorTransport e0) (topExteriorTransport e1).symm.dualMap

@[simp] theorem cohomologyExteriorTransport_tmul
    (e0 : A0 ≃ₗ[ℂ] A0') (e1 : A1 ≃ₗ[ℂ] A1')
    (a : TopExterior A0) (φ : Module.Dual ℂ (TopExterior A1)) :
    cohomologyExteriorTransport e0 e1 (a ⊗ₜ[ℂ] φ) =
      topExteriorTransport e0 a ⊗ₜ[ℂ] (topExteriorTransport e1).symm.dualMap φ :=
  TensorProduct.congr_tmul _ _ _ _
end CohomologyTransport
end ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
 theorem topLineVector_transport
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {n m : ℕ}
    (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W)
    (e0 : V ≃ₗ[ℂ] V') (e1 : W ≃ₗ[ℂ] W') :
    cohomologyExteriorTransport e0 e1 (topLineVector a b) =
      topLineVector (a.map e0) (b.map e1) := by
  rw [topLineVector_tmul, topLineVector_tmul, cohomologyExteriorTransport_tmul,
    topExteriorTransport_topDetVector]
  congr 1
  apply topDetVector_linearMap_ext (b.map e1)
  simp only [LinearEquiv.dualMap_apply, LinearEquiv.coe_coe, topCoordinate_topDetVector]
  rw [← topExteriorTransport_topDetVector, LinearEquiv.symm_apply_apply,
    topCoordinate_topDetVector]


end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
