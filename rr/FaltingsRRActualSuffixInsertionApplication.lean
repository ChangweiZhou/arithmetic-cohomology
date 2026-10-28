import FaltingsRRActualSuffixInsertionNormStep
import FaltingsRROriginalSupportExteriorEvaluation

/-! SOURCE ONLY / UNCOMPILED. Typed applications of the existing original
sequence insertion and point quotient exterior identification. No new
insertion, frame normalization, or metric compatibility is postulated. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only the existing degree-one exterior identification on a Fin 1 basis. -/
private theorem originalRankOneTopVector
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Module.Basis (Fin 1) ℂ V) (h : Module.finrank ℂ V = 1) :
    topExteriorRankOneEquiv V h (topDetVector a) = a 0 := by
  have hc : (exteriorDegreeCongr V (basisLength_eq_finrank a)).trans
      (topExteriorRankOneEquiv V h) = exteriorPower.oneEquiv ℂ V := by
    unfold topExteriorRankOneEquiv
    cases h
    rfl
  change ((exteriorDegreeCongr V (basisLength_eq_finrank a)).trans
    (topExteriorRankOneEquiv V h)) (detVector a) = _
  rw [hc]
  exact exteriorPower.oneEquiv_ιMulti a

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "Pt" => FamilySection f
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
variable (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)

include hN in
/-- The original total quotient H0 finiteness used by the insertion map. -/
theorem actualRRSuffixQuotientH0Finite (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) := by
  let S := ShortComplex.cokernelSequence (iteratedInclusion f N ss)
  let hS := OriginalCokernel.cokernelSequence_shortExact (iteratedInclusion f N ss)
  letI : FiniteDimensional ℂ (HR φ N 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ (iteratedKernel f N ss) 1) :=
    complexFibre_line_cohomology_finite C σ _
      (iteratedKernel_locallyRankOne f N hN ss) 1
  exact module_finite_of_exact (PointPair.seqG φ S 0) (PointPair.seqδ φ S hS)
    (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S hS)).symm

local instance (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
  actualRRSuffixQuotientH0Finite C σ hSmooth N hN ss
local instance (ss : List Pt) :
    Subsingleton (HR φ (cokernel (iteratedInclusion f N ss)) 1) :=
  ArithCoh.Archimedean.ThetaFamily.iteratedPointQuotientH1_subsingleton
    C σ hSmooth N hN ss
local instance (ss : List Pt) (q : ℕ) :
    FiniteDimensional ℂ (HR φ (iteratedKernel f N ss) q) :=
  complexFibre_line_cohomology_finite C σ _
    (iteratedKernel_locallyRankOne f N hN ss) q
local instance (q : ℕ) : FiniteDimensional ℂ (HR φ N q) :=
  complexFibre_line_cohomology_finite C σ N hN q
local instance (p : Pt) (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0) :=
  supportedH0PointFibre_finite f p.val p.property _
    (iteratedKernel_locallyRankOne f N hN ss)

/-- This is a name for the SAME original total sequence map, not a map
constructed from a scalar or a norm. -/
def actualRRSuffixInsertion (ss : List Pt) :
    (pointLambda C σ (iteratedKernel f N ss) ⊗[ℂ]
      TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) ≃ₗ[ℂ]
      pointLambda C σ N :=
  sequenceImageInsertion φ (ShortComplex.cokernelSequence (iteratedInclusion f N ss))
    (OriginalCokernel.cokernelSequence_shortExact _)

/-- The head frame is the existing arbitrary point coordinate only for choosing
one nonzero test vector. Its norm is never set equal to one. -/
def actualRRSuffixHeadBasis (p : Pt) (ss : List Pt) :
    Module.Basis (Fin 1) ℂ (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0) :=
  (Module.Basis.singleton (Fin 1) ℂ).map
    ((supportedH0PointFibre f p.val p.property (iteratedKernel f N ss)).trans
      (pointNormFibreCoordinate C σ p (iteratedKernel f N ss)
        (iteratedKernel_locallyRankOne f N hN ss))).symm

/-- Exact rank-one exterior readback on the original quotient carrier. -/
theorem actualRRSuffixHeadBasis_fibre (p : Pt) (ss : List Pt)
    (a : Module.Basis (Fin 1) ℂ (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0)) :
    pointQuotientDetFibreEquiv C σ p (iteratedKernel f N ss)
        (iteratedKernel_locallyRankOne f N hN ss) (topDetVector a) =
      supportedH0PointFibre f p.val p.property (iteratedKernel f N ss) (a 0) := by
  unfold pointQuotientDetFibreEquiv
  rw [LinearEquiv.trans_apply, originalRankOneTopVector]
  rfl

/-- Existing original transitivity, evaluated by a homogeneous norm. The
point factor is the existing geometric insertion on its actual point fibre. -/
theorem actualRRSuffixInsertion_norm_cons
    (p : Pt) (ss : List Pt)
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x)
    (z : pointLambda C σ (iteratedKernel f N (p :: ss)))
    (u : TopExterior (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0))
    (v : TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) :
    ν (actualRRSuffixInsertion C σ hSmooth N hN (p :: ss)
      (z ⊗ₜ[ℂ] rowExterior (actualRRSuffixH0Row C σ hSmooth N hN p ss) (u ⊗ₜ[ℂ] v))) =
    ν (actualRRSuffixInsertion C σ hSmooth N hN ss
      (complexPointGeometricInsertion C σ p (iteratedKernel f N ss)
          (iteratedKernel_locallyRankOne f N hN ss)
          (z ⊗ₜ[ℂ] pointQuotientDetFibreEquiv C σ p (iteratedKernel f N ss)
            (iteratedKernel_locallyRankOne f N hN ss) u) ⊗ₜ[ℂ] v)) := by
  rw [complexPointGeometricInsertion_tmul]
  simpa only [actualRRSuffixInsertion, actualRRSuffixH0Row,
    actualRRSuffixSupportedFiltration, iteratedInclusion_cons,
    complexPointCohomologyInsertion, sequenceImageInsertion, imageFiveTermInsertion,
    PointPair.seqF, PointPair.seqG, PointPair.seqδ] using
      actualRRSuffixImageNormStep C σ hSmooth N hN p ss ν hν z u v

end ArithCoh.Faltings.RiemannRochConstruction
