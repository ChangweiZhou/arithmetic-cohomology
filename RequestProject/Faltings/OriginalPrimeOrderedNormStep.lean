import RequestProject.Faltings.OriginalPrimeOrderedQuotientSquare

/-! Exact original finite-prime suffix application. The only norm input is
homogeneity. The original supported quotient filtration, its connecting maps
and the existing transitivity sign are retained; the sign has proved norm one.
This is the suffix step, not yet the full norm telescope or arithmetic square. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives

set_option cleanup.letToHave false in
/-- One literal suffix in the actual finite-prime ordering. This applies the
existing original-image transitivity, not a replacement determinant map. -/
def primeHorizontalSuffixImageNormStep
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (k : Fin (primeHorizontalOrderedPoints C E σ).length) :=
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let φ := baseHom (complexFibreMap C σ)
  let ss := primeHorizontalOrderedPoints C E σ
  let p := ss[k.val]
  let tail := ss.drop (k.val + 1)
  let M := iteratedKernel (complexFibreMap C σ) N tail
  let hM : LocallyRankOne M :=
    iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN tail
  let S1 := insertionSequence p.val M
  let S2 := ShortComplex.cokernelSequence (iteratedInclusion (complexFibreMap C σ) N tail)
  let ST := ShortComplex.cokernelSequence (S1.f ≫ S2.f)
  let h1 : S1.ShortExact := by
    letI := closedImmersion_unit_epi p.val M hM
    exact kernelSequence_shortExact _
  let h2 : S2.ShortExact := OriginalCokernel.cokernelSequence_shortExact _
  let hT : ST.ShortExact := OriginalCokernel.supportedTotal_shortExact h1 h2
  let SQ := OriginalCokernel.supportedFiltration h1 h2
  let hQ : SQ.ShortExact := OriginalCokernel.supportedFiltration_shortExact h1 h2
  let hA : LocallyRankOne S1.X₁ :=
    iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (p :: tail)
  letI : FiniteDimensional ℂ (HR φ S1.X₁ 0) :=
    complexFibre_line_cohomology_finite C σ S1.X₁ hA 0
  letI : FiniteDimensional ℂ (HR φ S1.X₁ 1) :=
    complexFibre_line_cohomology_finite C σ S1.X₁ hA 1
  letI : FiniteDimensional ℂ (HR φ S1.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ M hM 0
  letI : FiniteDimensional ℂ (HR φ S1.X₂ 1) :=
    complexFibre_line_cohomology_finite C σ M hM 1
  letI : FiniteDimensional ℂ (HR φ S2.X₁ 0) :=
    complexFibre_line_cohomology_finite C σ M hM 0
  letI : FiniteDimensional ℂ (HR φ S2.X₁ 1) :=
    complexFibre_line_cohomology_finite C σ M hM 1
  letI : FiniteDimensional ℂ (HR φ ST.X₁ 0) :=
    complexFibre_line_cohomology_finite C σ S1.X₁ hA 0
  letI : FiniteDimensional ℂ (HR φ ST.X₁ 1) :=
    complexFibre_line_cohomology_finite C σ S1.X₁ hA 1
  letI : FiniteDimensional ℂ (HR φ ST.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ ST.X₂ 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : FiniteDimensional ℂ (HR φ S2.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ S2.X₂ 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : FiniteDimensional ℂ (HR φ S1.X₃ 0) :=
    supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property M hM
  letI : Subsingleton (HR φ S1.X₃ 1) :=
    pointQuotient_H1_subsingleton C σ p M hM
  letI : FiniteDimensional ℂ (HR φ S2.X₃ 0) :=
    module_finite_of_exact (PointPair.seqG φ S2 0) (PointPair.seqδ φ S2 h2)
      (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S2 h2)).symm
  letI : Subsingleton (HR φ S2.X₃ 1) :=
    ArithCoh.Archimedean.ThetaFamily.iteratedPointQuotientH1_subsingleton
      C σ hSmooth N hN tail
  letI : FiniteDimensional ℂ (HR φ SQ.X₁ 0) :=
    supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property M hM
  letI : Subsingleton (HR φ SQ.X₁ 1) :=
    pointQuotient_H1_subsingleton C σ p M hM
  letI : FiniteDimensional ℂ (HR φ SQ.X₃ 0) :=
    inferInstanceAs (FiniteDimensional ℂ (HR φ S2.X₃ 0))
  letI : Subsingleton (HR φ SQ.X₃ 1) :=
    ArithCoh.Archimedean.ThetaFamily.iteratedPointQuotientH1_subsingleton
      C σ hSmooth N hN tail
  letI : FiniteDimensional ℂ (HR φ SQ.X₂ 0) := PointPair.seqH0_finite φ SQ hQ
  letI : FiniteDimensional ℂ (HR φ ST.X₃ 0) := PointPair.seqH0_finite φ SQ hQ
  letI : Subsingleton (HR φ ST.X₃ 1) := PointPair.seqH1_subsingleton φ SQ hQ
  let R := PointPair.seqH0Row φ SQ hQ
  let hm : (PointPair.seqG φ ST 0).comp (PointPair.seqF φ S2 0) =
      R.i.comp (PointPair.seqG φ S1 0) := by
    change (cohomologyLinearMap φ _ 0).comp (cohomologyLinearMap φ _ 0) =
      (cohomologyLinearMap φ _ 0).comp (cohomologyLinearMap φ _ 0)
    rw [← PointPair.moduleMap_comp, ← PointPair.moduleMap_comp]
    exact congrArg (fun f => cohomologyLinearMap φ f 0)
      (OriginalCokernel.firstOriginalToTotal h1 h2).comm₂₃
  let hq : R.q.comp (PointPair.seqG φ ST 0) = PointPair.seqG φ S2 0 := by
    change (cohomologyLinearMap φ _ 0).comp (cohomologyLinearMap φ _ 0) = _
    rw [← PointPair.moduleMap_comp]
    have h : ST.g ≫ SQ.g = S2.g :=
      primeHorizontalSuffixQuotientSheafSquare C E σ hSmooth N hN k
    exact congrArg (fun f => cohomologyLinearMap φ f 0) h
  let hd1 : (PointPair.seqδ φ ST hT).comp R.i = PointPair.seqδ φ S1 h1 := by
    ext x
    exact OriginalCokernel.supported_first_connecting_square h1 h2
      (moduleSheafToAb (complexFibre C σ)) x
  let hd2 : (PointPair.seqF φ S1 1).comp (PointPair.seqδ φ ST hT) =
      (PointPair.seqδ φ S2 h2).comp R.q := by
    ext x
    exact OriginalCokernel.supported_second_connecting_square h1 h2
      (moduleSheafToAb (complexFibre C σ)) x
  let hcomp0 := PointPair.moduleMap_comp φ S1.f S2.f 0
  let hcomp1 := PointPair.moduleMap_comp φ S1.f S2.f 1
  let efT : PointPair.seqF φ ST 0 =
      (PointPair.seqF φ S2 0).comp (PointPair.seqF φ S1 0) := by
    exact hcomp0
  let ehT : PointPair.seqF φ ST 1 =
      (PointPair.seqF φ S2 1).comp (PointPair.seqF φ S1 1) := by
    exact hcomp1
  fun (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) b, ν (c • b) = ‖c‖ * ν b)
    (z : pointLambda C σ S1.X₁)
    (u : TopExterior (HR φ S1.X₃ 0)) (v : TopExterior (HR φ S2.X₃ 0)) =>
    let h := finiteImageInsertion_transitivity_total_maps
      (PointPair.seqF φ ST 0) (PointPair.seqF φ ST 1) R
      (PointPair.seqF φ S1 0) (PointPair.seqF φ S2 0)
      (PointPair.seqG φ S1 0) (PointPair.seqG φ S2 0) (PointPair.seqG φ ST 0)
      (PointPair.seqδ φ S1 h1) (PointPair.seqδ φ S2 h2) (PointPair.seqδ φ ST hT)
      (PointPair.seqF φ S1 1) (PointPair.seqF φ S2 1)
      (PointPair.seqF_zero_injective φ S1 h1) (PointPair.seqF_zero_injective φ S2 h2)
      (PointPair.seqFG_exact φ S1 h1 0) (PointPair.seqFG_exact φ S2 h2 0)
      (PointPair.seqFG_exact φ ST hT 0)
      (PointPair.seqGδ_exact φ S1 h1) (PointPair.seqGδ_exact φ S2 h2)
      (PointPair.seqGδ_exact φ ST hT)
      (PointPair.seqδF_exact φ S1 h1) (PointPair.seqδF_exact φ S2 h2)
      (PointPair.seqδF_exact φ ST hT)
      (PointPair.seqF_one_surjective φ S1 h1) (PointPair.seqF_one_surjective φ S2 h2)
      hm hq hd1 hd2
      efT ehT
      (PointPair.seqF_zero_injective φ ST hT) (PointPair.seqF_one_surjective φ ST hT)
      z u v
    show ν (sequenceImageInsertion φ ST hT (z ⊗ₜ[ℂ] rowExterior R (u ⊗ₜ[ℂ] v))) =
      ν (sequenceImageInsertion φ S2 h2
        (sequenceImageInsertion φ S1 h1 (z ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v)) from by
      have hh := congrArg ν h
      rw [hν, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hh
      exact hh

#print axioms primeHorizontalSuffixImageNormStep
end ArithCoh.Faltings.RiemannRochConstruction
