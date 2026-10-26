import FaltingsRRActualCompatiblePointContraction
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorRowNaturality

/-! CHECKED COMPONENT SOURCE. A local application helper for the original
complex product. The four premises are the actual kernel/image and
image/full-cokernel row squares, not determinant or metric assumptions.
The existing contraction is evaluated on transported section-adapted bases.
This lemma is public only so the adjacent product attachment can import it. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The two original exact rows transport the EXISTING contraction. The
auxiliary inner products need not be preserved by any of the five maps. -/
theorem originalContraction_rowSquares
    {P0 P1 Q0 Q1 : Type*}
    [NormedAddCommGroup P0] [InnerProductSpace ℂ P0] [FiniteDimensional ℂ P0]
    [NormedAddCommGroup P1] [InnerProductSpace ℂ P1] [FiniteDimensional ℂ P1]
    [NormedAddCommGroup Q0] [InnerProductSpace ℂ Q0] [FiniteDimensional ℂ Q0]
    [NormedAddCommGroup Q1] [InnerProductSpace ℂ Q1] [FiniteDimensional ℂ Q1]
    (dP : P0 →ₗ[ℂ] P1) (dQ : Q0 →ₗ[ℂ] Q1)
    (e0 : P0 ≃ₗ[ℂ] Q0) (e1 : P1 ≃ₗ[ℂ] Q1)
    (eH0 : H0 dP ≃ₗ[ℂ] H0 dQ) (eB : B dP ≃ₗ[ℂ] B dQ)
    (eH1 : leftH1 dP ≃ₗ[ℂ] leftH1 dQ)
    (hsi : e0.toLinearMap.comp (sourceRow dP).i =
      (sourceRow dQ).i.comp eH0.toLinearMap)
    (hsq : eB.toLinearMap.comp (sourceRow dP).q =
      (sourceRow dQ).q.comp e0.toLinearMap)
    (hti : e1.toLinearMap.comp (targetRow dP).i =
      (targetRow dQ).i.comp eB.toLinearMap)
    (htq : eH1.toLinearMap.comp (targetRow dP).q =
      (targetRow dQ).q.comp e1.toLinearMap) :
    (cohomologyExteriorTransport e0 e1).trans (cohomologyContraction dQ) =
      (cohomologyContraction dP).trans (cohomologyExteriorTransport eH0 eH1) := by
  let a := Module.finBasis ℂ (H0 dP)
  let c := Module.finBasis ℂ (leftH1 dP)
  let b := Module.finBasis ℂ (B dP)
  let s := (sourceRow dP).chooseSection
  let t := (targetRow dP).chooseSection
  let s' := transportedSection (sourceRow dP) (sourceRow dQ) e0 eB hsq.symm s
  let t' := transportedSection (targetRow dP) (targetRow dQ) e1 eH1 htq.symm t
  have hs : (sourceBasis dP a b s).map e0 =
      sourceBasis dQ (a.map eH0) (b.map eB) s' := by
    exact rowTransport_adaptedBasis (sourceRow dP) (sourceRow dQ)
      eH0 e0 eB hsi hsq a b s
  have ht : (targetBasis dP c b t).map e1 =
      targetBasis dQ (c.map eH1) (b.map eB) t' := by
    have hsplit := split_naturality (targetRow dP) (targetRow dQ)
      eB e1 eH1 hti htq.symm t
    apply Module.Basis.eq_of_apply_eq
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [targetBasis, Module.Basis.map_apply, orderedSumBasis_castAdd,
        LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
        LinearEquiv.prodCongr_apply, map_zero] using
        LinearEquiv.congr_fun hsplit (0, c j)
    · simpa only [targetBasis, Module.Basis.map_apply, orderedSumBasis_natAdd,
        LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
        LinearEquiv.prodCongr_apply, map_zero] using
        LinearEquiv.congr_fun hsplit (b j, 0)
  have hgen :
      cohomologyContraction dQ
          (cohomologyExteriorTransport e0 e1
            (topLineVector (sourceBasis dP a b s) (targetBasis dP c b t))) =
        cohomologyExteriorTransport eH0 eH1
          (cohomologyContraction dP
            (topLineVector (sourceBasis dP a b s) (targetBasis dP c b t))) := by
    rw [topLineVector_transport, hs, ht,
      cohomologyContraction_sections, cohomologyContraction_sections,
      topLineVector_transport]
  apply LinearEquiv.ext
  intro x
  rw [← topLineVector_spans (sourceBasis dP a b s) (targetBasis dP c b t) x]
  simpa only [LinearEquiv.trans_apply, map_smul] using
    congrArg
      (fun z => topLineCoordinate (sourceBasis dP a b s) (targetBasis dP c b t) x • z)
      hgen

end ArithCoh.Faltings.RiemannRochConstruction
