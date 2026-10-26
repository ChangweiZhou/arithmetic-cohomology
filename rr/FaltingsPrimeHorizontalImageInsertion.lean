import FaltingsPrimeHorizontalOrderedKernelIso
import FaltingsOrderedCohomologicalDeterminantFibre
import RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality

/-! Exact application of the existing sequence-image naturality theorem to
one original prime horizontal divisor. The source and quotient isomorphisms
are the inclusion/projection-normalized maps already constructed for its
literal ordered support. No cohomology isomorphism or norm square is assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.TwistGeneration
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped TensorProduct Classical

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

/-- The SAME original ordered inclusion and support restriction, as one
short-complex isomorphism. Its middle component is literally the identity. -/
def primeHorizontalOrderedSequenceIso
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    ShortComplex.cokernelSequence (iteratedInclusion (complexFibreMap C σ) N
      (primeHorizontalOrderedPoints C E σ)) ≅
        insertionSequence (arithmeticComplexSupportInclusion C σ E) N :=
  ShortComplex.isoMk (primeHorizontalOrderedKernelIso C E σ N)
    (Iso.refl N) (primeHorizontalOrderedQuotientIso C E σ N hN)
    (by simpa only [Iso.refl_hom, Category.comp_id,
        primeHorizontalOrderedKernelIso_hom] using
      primeHorizontalOrderedKernelMap_inclusion C E σ N)
    (by simpa only [Iso.refl_hom, Category.id_comp,
        primeHorizontalOrderedQuotientIso_hom] using
      (primeHorizontalOrderedQuotientMap_projection C E σ N).symm)

@[simp] theorem primeHorizontalOrderedSequenceIso_first
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (primeHorizontalOrderedSequenceIso C E σ N hN).hom.τ₁ =
      primeHorizontalOrderedKernelMap C E σ N := rfl

@[simp] theorem primeHorizontalOrderedSequenceIso_middle
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (primeHorizontalOrderedSequenceIso C E σ N hN).hom.τ₂ = 𝟙 N := rfl

@[simp] theorem primeHorizontalOrderedSequenceIso_quotient
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (primeHorizontalOrderedSequenceIso C E σ N hN).hom.τ₃ =
      primeHorizontalOrderedQuotientMap C E σ N :=
  primeHorizontalOrderedQuotientIso_hom C E σ N hN

local instance primeImageHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

/-- The existing full H0/H1 image insertion square, now specialized to the
original finite support and its exact ordered inclusion. All finiteness and
quotient H1 vanishing are derived here; the inferred type retains the literal
maps, including the original inverse-dual H1 transport. This is not a metric
or arithmetic base-change compatibility assumption. -/
def primeHorizontalOrderedImageInsertion_naturality
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :=
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let φ := baseHom (complexFibreMap C σ)
  let ss := primeHorizontalOrderedPoints C E σ
  let A := iteratedKernel (complexFibreMap C σ) N ss
  let S := ShortComplex.cokernelSequence (iteratedInclusion (complexFibreMap C σ) N ss)
  let S' := insertionSequence (arithmeticComplexSupportInclusion C σ E) N
  let s : S ≅ S' := primeHorizontalOrderedSequenceIso C E σ N hN
  let hS : S.ShortExact := OriginalCokernel.cokernelSequence_shortExact _
  let hS' : S'.ShortExact := ShortComplex.shortExact_of_iso s hS
  let hA : LocallyRankOne A :=
    iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ss
  letI : FiniteDimensional ℂ (HR φ S.X₁ 0) :=
    complexFibre_line_cohomology_finite C σ A hA 0
  letI : FiniteDimensional ℂ (HR φ S.X₁ 1) :=
    complexFibre_line_cohomology_finite C σ A hA 1
  letI : FiniteDimensional ℂ (HR φ S.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ S.X₂ 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : FiniteDimensional ℂ (HR φ S.X₃ 0) :=
    module_finite_of_exact (PointPair.seqG φ S 0) (PointPair.seqδ φ S hS)
      (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S hS)).symm
  letI : Subsingleton (HR φ S.X₃ 1) :=
    ArithCoh.Archimedean.ThetaFamily.iteratedPointQuotientH1_subsingleton
      C σ hSmooth N hN ss
  let a0 : HR φ S.X₁ 0 ≃ₗ[ℂ] HR φ S'.X₁ 0 :=
    cohomologyEquiv φ (ShortComplex.π₁.mapIso s) 0
  let a1 : HR φ S.X₁ 1 ≃ₗ[ℂ] HR φ S'.X₁ 1 :=
    cohomologyEquiv φ (ShortComplex.π₁.mapIso s) 1
  let q0 : HR φ S.X₃ 0 ≃ₗ[ℂ] HR φ S'.X₃ 0 :=
    cohomologyEquiv φ (ShortComplex.π₃.mapIso s) 0
  let q1 : HR φ S.X₃ 1 ≃ₗ[ℂ] HR φ S'.X₃ 1 :=
    cohomologyEquiv φ (ShortComplex.π₃.mapIso s) 1
  letI : FiniteDimensional ℂ (HR φ S'.X₁ 0) :=
    FiniteDimensional.of_injective a0.symm.toLinearMap a0.symm.injective
  letI : FiniteDimensional ℂ (HR φ S'.X₁ 1) :=
    FiniteDimensional.of_injective a1.symm.toLinearMap a1.symm.injective
  letI : FiniteDimensional ℂ (HR φ S'.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ S'.X₂ 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : FiniteDimensional ℂ (HR φ S'.X₃ 0) :=
    FiniteDimensional.of_injective q0.symm.toLinearMap q0.symm.injective
  letI : Subsingleton (HR φ S'.X₃ 1) :=
    ⟨fun x y => q1.symm.injective (Subsingleton.elim _ _)⟩
  sequenceImageInsertion_naturality φ S hS S' hS' s

end ArithCoh.Faltings.RiemannRochConstruction
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedSequenceIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedSequenceIso_first
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedSequenceIso_middle
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedSequenceIso_quotient
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedImageInsertion_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedImageInsertion_naturality
