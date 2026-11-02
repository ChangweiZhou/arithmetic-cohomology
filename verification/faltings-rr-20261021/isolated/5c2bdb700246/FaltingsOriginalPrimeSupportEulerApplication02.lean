import FaltingsOriginalPointEulerApplication02
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! RR-local iteration of the checked original point Euler step, followed by
exactly the inclusion-preserving prime-support kernel isomorphism. The signed
arithmetic divisor family and its degree are attached separately. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]

/-- The actual iterated adjunction kernel loses exactly one Euler rank per point. -/
theorem originalOrderedPointInsertion_euler
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ))) :
    (Module.finrank ℂ (pointH C σ N 0) : ℤ) -
        (Module.finrank ℂ (pointH C σ N 1) : ℤ) =
      ((Module.finrank ℂ (pointH C σ (iteratedKernel (complexFibreMap C σ) N ss) 0) : ℤ) -
        (Module.finrank ℂ (pointH C σ (iteratedKernel (complexFibreMap C σ) N ss) 1) : ℤ)) +
          (ss.length : ℤ) := by
  letI := complexFibreMap_isProper C σ
  letI : IsSeparated (complexFibreMap C σ) := inferInstance
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  induction ss with
  | nil => simp only [iteratedKernel, List.length_nil, Nat.cast_zero, add_zero]
  | cons p ss ih =>
      have hline := iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ss
      have hstep := originalPointInsertion_euler C σ p
        (iteratedKernel (complexFibreMap C σ) N ss) hline
      change (Module.finrank ℂ (pointH C σ N 0) : ℤ) -
          (Module.finrank ℂ (pointH C σ N 1) : ℤ) =
        ((Module.finrank ℂ (pointH C σ
            (twistDown p.val (iteratedKernel (complexFibreMap C σ) N ss)) 0) : ℤ) -
          (Module.finrank ℂ (pointH C σ
            (twistDown p.val (iteratedKernel (complexFibreMap C σ) N ss)) 1) : ℤ)) +
          ((p :: ss).length : ℤ)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

/-- The original prime-support insertion uses the SAME checked ordered-kernel
isomorphism and hence the same actual H0 and H1, not chosen vector-space maps. -/
theorem originalPrimeSupportInsertion_euler
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (Module.finrank ℂ (pointH C σ N 0) : ℤ) -
        (Module.finrank ℂ (pointH C σ N 1) : ℤ) =
      ((Module.finrank ℂ
          (pointH C σ (twistDown (arithmeticComplexSupportInclusion C σ E) N) 0) : ℤ) -
        (Module.finrank ℂ
          (pointH C σ (twistDown (arithmeticComplexSupportInclusion C σ E) N) 1) : ℤ)) +
          ((primeHorizontalOrderedPoints C E σ).length : ℤ) := by
  have h := originalOrderedPointInsertion_euler C σ hSmooth N hN
    (primeHorizontalOrderedPoints C E σ)
  have h₀ : Module.finrank ℂ
      (pointH C σ (iteratedKernel (complexFibreMap C σ) N
        (primeHorizontalOrderedPoints C E σ)) 0) =
      Module.finrank ℂ
        (pointH C σ (twistDown (arithmeticComplexSupportInclusion C σ E) N) 0) :=
    (ActualSwapCohomology.cohomologyEquiv (baseHom (complexFibreMap C σ))
      (primeHorizontalOrderedKernelIso C E σ N) 0).finrank_eq
  have h₁ : Module.finrank ℂ
      (pointH C σ (iteratedKernel (complexFibreMap C σ) N
        (primeHorizontalOrderedPoints C E σ)) 1) =
      Module.finrank ℂ
        (pointH C σ (twistDown (arithmeticComplexSupportInclusion C σ E) N) 1) :=
    (ActualSwapCohomology.cohomologyEquiv (baseHom (complexFibreMap C σ))
      (primeHorizontalOrderedKernelIso C E σ N) 1).finrank_eq
  rw [h₀, h₁] at h
  exact h

#print axioms originalOrderedPointInsertion_euler
#print axioms originalPrimeSupportInsertion_euler
end ArithCoh.Faltings.RiemannRochConstruction
