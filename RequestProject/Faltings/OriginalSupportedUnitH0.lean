import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import RequestProject.RelativeCanonical.PullbackUnit
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! Literal unit denominator of the horizontal restriction norm line. The
canonical pullback-unit sheaf isomorphism is applied to original HR. No unit
cohomology lattice or its determinant is discarded or declared trivial.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.TwistGeneration
open scoped TensorProduct Classical
local macro "supportedUnitActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Cohomology of the actual pullback-unit isomorphism, with both maps fixed. -/
def originalSupportedPullbackUnitH0Equiv :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0 ≃ₗ[𝓞 K]
    HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0 := by
  let e := pullbackUnitIso E.ι
  exact
    { cohomologyLinearMap (baseHom (E.ι ≫ C.f)) e.hom 0 with
      invFun := cohomologyLinearMap (baseHom (E.ι ≫ C.f)) e.inv 0
      left_inv := by
        intro x
        change H'map ((moduleSheafToAb E.D).map e.inv) 0 ⊤
          (H'map ((moduleSheafToAb E.D).map e.hom) 0 ⊤ x) = x
        rw [← H'map_comp, ← Functor.map_comp, e.hom_inv_id,
          CategoryTheory.Functor.map_id (moduleSheafToAb E.D), H'map_id]
      right_inv := by
        intro x
        change H'map ((moduleSheafToAb E.D).map e.hom) 0 ⊤
          (H'map ((moduleSheafToAb E.D).map e.inv) 0 ⊤ x) = x
        rw [← H'map_comp, ← Functor.map_comp, e.inv_hom_id,
          CategoryTheory.Functor.map_id (moduleSheafToAb E.D), H'map_id] }

/-- The original supported unit quotient, transported all the way to the
literal H0(E,O_E) denominator in curveNormLine. -/
def originalSupportedUnitQuotientEquiv :
    HR (baseHom C.f) (restrictQuot E.ι (SheafOfModules.unit C.X.ringCatSheaf)) 0 ≃ₗ[𝓞 K]
    HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0 :=
  (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
    E.ι ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf))
    0 C.f).trans (originalSupportedPullbackUnitH0Equiv C E)

theorem originalSupportedUnitH0_finite :
    Module.Finite (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) := by
  have hunit : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf) := by
    intro x
    refine ⟨⊤, by trivial, ⟨?_⟩⟩
    exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : C.X.Opens).ι).app _ ≪≫
      pullbackUnitIso (⊤ : C.X.Opens).ι
  letI := (supportedUnitActual% actualMiddleQ_finite) C E
    (SheafOfModules.unit C.X.ringCatSheaf) hunit
  exact Module.Finite.equiv (originalSupportedUnitQuotientEquiv C E)

/-- The same canonical frame specified by the actual horizontal norm-line
coordinate source. This remains an actual, possibly nontrivial determinant. -/
def originalSupportedUnitDetData :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) := by
  letI := originalSupportedUnitH0_finite C E
  exact IntegralDeterminantData.ofBasis (𝓞 K) K _
    ((canBasis (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0)).reindex
      (Fintype.equivFin _))

#print axioms originalSupportedPullbackUnitH0Equiv
#print axioms originalSupportedUnitH0_finite
#print axioms originalSupportedUnitDetData
end ArithCoh.Faltings.RiemannRochConstruction
