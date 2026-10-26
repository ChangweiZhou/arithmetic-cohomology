import FaltingsOrderedDeterminantSpecializedH0Fibre
import RequestProject.Archimedean.ThetaFamily.OrderedHeadFiveTermFromLineCohomology
import RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality

/-!
# The actual ordered carrier fibre and the full cohomological determinant

The total literal cokernel row is used, not a replacement by scalar lines.
Its quotient H1 vanishing is an induction through the original cokernel
filtration and point-supported vanishing. The two ambient H1 groups are
retained in the existing five-term exterior map. The final cancellation is
only evaluation of the quotient top exterior against its algebraic dual.
No relative determinant sheaf, metric, theta or arithmetic RR is asserted.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean.OrderedFamily ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance orderedCohomologicalHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance orderedCohomologicalPointHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance orderedCohomologicalPointInjectives : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))

/-- Only the finite-support quotient is acyclic in degree one. This is the
literal original quotient for any ordered list, including empty or repeated points. -/
theorem iteratedPointQuotientH1_subsingleton
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (ss : List (FamilySection (complexFibreMap C σ))) :
    Subsingleton (pointH C σ (cokernel (iteratedInclusion (complexFibreMap C σ) E ss)) 1) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  induction ss with
  | nil =>
      change Subsingleton (pointH C σ (cokernel (𝟙 E)) 1)
      let Q := cokernel (𝟙 E)
      have hQ : IsZero Q := isZero_cokernel_of_epi (𝟙 E)
      have hA : IsZero (modAb Q) :=
        (SheafOfModules.toSheaf (complexFibre C σ).ringCatSheaf).map_isZero hQ
      have hz : ∀ x : pointH C σ Q 1, x = 0 := by
        intro x
        calc
          x = H'map (𝟙 (modAb Q)) 1 ⊤ x := (H'map_id _ _ _ x).symm
          _ = H'map (0 : modAb Q ⟶ modAb Q) 1 ⊤ x := by
            rw [hA.eq_of_src (𝟙 _) 0]
          _ = 0 := H'map_zero _ _ _ _ x
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  | cons s ss ih =>
      let N := iteratedKernel (complexFibreMap C σ) E ss
      let S := cokernelFiltration (insertionSequence s.val N).f
        (iteratedInclusion (complexFibreMap C σ) E ss)
      have hN : LocallyRankOne N :=
        iteratedKernel_locallyRankOne (complexFibreMap C σ) E hE ss
      letI : Subsingleton (pointH C σ S.X₁ 1) :=
        insertionCokernel_H1_subsingleton s.val N hN
      letI : Subsingleton (pointH C σ S.X₃ 1) := ih
      exact PointPair.seqH1_subsingleton (baseHom (complexFibreMap C σ)) S
        (cokernelFiltration_shortExact _ _)

variable (r : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)
  (hb : b ≫ (orderedParameters C σ r).hom = 𝟙 _)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)

local notation "ss" => List.ofFn (orderedFibrePoint C σ r b hb)
local notation "f" => complexFibreMap C σ
local notation "Q" => orderedSpecializedPointQuotient C σ r b hb E

/-- The actual coefficient after all original point kernel insertions. -/
abbrev orderedSpecializedPointKernel : (complexFibre C σ).Modules :=
  iteratedKernel f E ss

/-- The total original inclusion and its literal quotient projection. -/
abbrev orderedSpecializedPointSequence : ShortComplex (complexFibre C σ).Modules :=
  ShortComplex.cokernelSequence (iteratedInclusion f E ss)

/-- Original monicity gives short exactness, with no reconstructed row. -/
theorem orderedSpecializedPointSequence_shortExact :
    (orderedSpecializedPointSequence C σ r b hb E).ShortExact :=
  OriginalCokernel.cokernelSequence_shortExact _

include hSmooth hE in
/-- The actual iterated kernel remains a line, even at collision parameters. -/
theorem orderedSpecializedPointKernel_locallyRankOne :
    LocallyRankOne (orderedSpecializedPointKernel C σ r b hb E) := by
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact iteratedKernel_locallyRankOne f E hE ss

set_option maxHeartbeats 600000 in
/-- The full five-term determinant insertion for the total original row.
Both H1(kernel) and H1(E) remain present; only H1(quotient) vanishes. -/
def orderedSpecializedCohomologyInsertion :
    (pointLambda C σ (orderedSpecializedPointKernel C σ r b hb E) ⊗[ℂ]
      TopExterior (pointH C σ Q 0)) ≃ₗ[ℂ] pointLambda C σ E := by
  let N := orderedSpecializedPointKernel C σ r b hb E
  have hN : LocallyRankOne N := orderedSpecializedPointKernel_locallyRankOne C σ r b hb hSmooth E hE
  have hK0 : FiniteDimensional ℂ (pointH C σ N 0) := complexFibre_line_cohomology_finite C σ N hN 0
  have hK1 : FiniteDimensional ℂ (pointH C σ N 1) := complexFibre_line_cohomology_finite C σ N hN 1
  have hE0 : FiniteDimensional ℂ (pointH C σ E 0) := complexFibre_line_cohomology_finite C σ E hE 0
  have hE1 : FiniteDimensional ℂ (pointH C σ E 1) := complexFibre_line_cohomology_finite C σ E hE 1
  have hQ0 : FiniteDimensional ℂ (pointH C σ Q 0) := orderedSpecializedPointQuotientH0_finite C σ r b hb hSmooth E hE
  have hQ1 : Subsingleton (pointH C σ Q 1) := iteratedPointQuotientH1_subsingleton C σ hSmooth E hE ss
  exact @sequenceImageInsertion (complexFibre C σ) (orderedCohomologicalHasExt C σ)
    (baseHom f) (orderedSpecializedPointSequence C σ r b hb E)
    (orderedSpecializedPointSequence_shortExact C σ r b hb E) hK0 hK1 hE0 hE1 hQ0 hQ1

/-- The proved rank-r quotient identifies its displayed exterior degree with
the top exterior degree. This is equality transport, not a scalar coordinate. -/
def orderedSpecializedQuotientExteriorDegreeEquiv :
    (⋀[ℂ]^r (pointH C σ Q 0)) ≃ₗ[ℂ] TopExterior (pointH C σ Q 0) :=
  exteriorDegreeCongr (pointH C σ Q 0)
    (orderedSpecializedPointQuotientH0_finrank C σ r b hb hSmooth E hE).symm

/-- Invert the actual five-term insertion and evaluate ONLY the quotient
exterior against its algebraic dual. No ambient H1 factor is canceled. -/
def orderedSpecializedCohomologyDownEquiv :
    (pointLambda C σ E ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^r (pointH C σ Q 0))) ≃ₗ[ℂ]
      pointLambda C σ (orderedSpecializedPointKernel C σ r b hb E) := by
  let V := pointH C σ Q 0
  let A := pointLambda C σ (orderedSpecializedPointKernel C σ r b hb E)
  letI : FiniteDimensional ℂ V := orderedSpecializedPointQuotientH0_finite C σ r b hb hSmooth E hE
  exact (TensorProduct.congr
    (orderedSpecializedCohomologyInsertion C σ r b hb hSmooth E hE).symm
    (orderedSpecializedQuotientExteriorDegreeEquiv C σ r b hb hSmooth E hE).symm.dualMap).trans
    ((TensorProduct.assoc ℂ A (TopExterior V) (Module.Dual ℂ (TopExterior V))).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ A)
        ((TensorProduct.comm ℂ (TopExterior V) (Module.Dual ℂ (TopExterior V))).trans
          (topExteriorEvaluationEquiv V))).trans (TensorProduct.rid ℂ A)))

/-- Evaluation normalization fixes the final contraction on generators of
its original five-term insertion; no scalar choice or insertion-order sign
is hidden in the cancellation. -/
theorem orderedSpecializedCohomologyDownEquiv_insertion_tmul
    (z : pointLambda C σ (orderedSpecializedPointKernel C σ r b hb E))
    (q : TopExterior (pointH C σ Q 0))
    (φ : Module.Dual ℂ (⋀[ℂ]^r (pointH C σ Q 0))) :
    orderedSpecializedCohomologyDownEquiv C σ r b hb hSmooth E hE
      (orderedSpecializedCohomologyInsertion C σ r b hb hSmooth E hE
        (z ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] φ) =
      φ ((orderedSpecializedQuotientExteriorDegreeEquiv C σ r b hb hSmooth E hE).symm q) • z := by
  simp only [orderedSpecializedCohomologyDownEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, TensorProduct.assoc_tmul,
    LinearEquiv.refl_apply, TensorProduct.comm_tmul, topExteriorEvaluationEquiv_tmul,
    TensorProduct.rid_tmul]
  rfl

/-- The actual ordered insertion carrier fibre is the full H0/H1 determinant
of the original iterated kernel on the original curve. -/
def orderedInsertionDeterminantCohomologicalPointEquiv :
    orderedInsertionDeterminantGeometricPointFibre C σ r E b hSmooth hE ≃ₗ[ℂ]
      pointLambda C σ (orderedSpecializedPointKernel C σ r b hb E) :=
  (orderedInsertionDeterminantSpecializedH0Equiv C σ r b hb hSmooth E hE).trans
    (orderedSpecializedCohomologyDownEquiv C σ r b hb hSmooth E hE)

/-- The final fibre map retains the previously normalized actual tensor
section, then applies the existing five-term insertion inverse and evaluation. -/
theorem orderedInsertionDeterminantCohomologicalPointEquiv_tensorSection
    (x : GeometricComplexPointFibre (orderedConstantPointLambda C σ r E) b)
    (y : orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b) :
    orderedInsertionDeterminantCohomologicalPointEquiv C σ r b hb hSmooth E hE
      (orderedInsertionDeterminantPointTensorSection C σ r E b hSmooth hE x y) =
    orderedSpecializedCohomologyDownEquiv C σ r b hb hSmooth E hE
      (orderedConstantPointLambdaPointEquiv C σ r E b hb x ⊗ₜ[ℂ]
        orderedInverseDeterminantSpecializedH0Equiv C σ r b hb hSmooth E hE y) :=
  congrArg (orderedSpecializedCohomologyDownEquiv C σ r b hb hSmooth E hE)
    (orderedInsertionDeterminantSpecializedH0Equiv_tensorSection C σ r b hb hSmooth E hE x y)

end ArithCoh.Archimedean.ThetaFamily
