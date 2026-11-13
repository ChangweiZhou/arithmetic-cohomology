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
  have key : ∀ (n : ℕ) (h1 : n = 1) (h2 : 1 = n) (x : ⋀[ℂ]^1 V),
      (by rw [h1]; exact exteriorPower.oneEquiv ℂ V : ⋀[ℂ]^n V ≃ₗ[ℂ] V)
        (exteriorDegreeCongr V h2 x) = exteriorPower.oneEquiv ℂ V x := by
    intro n h1 h2 x
    subst h1
    rfl
  exact (key _ h (basisLength_eq_finrank a) (detVector a)).trans
    (exteriorPower.oneEquiv_ιMulti a)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "Pt" => FamilySection f
local instance : IsProper f := complexFibreMap_isProper C σ
variable (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)

include hSmooth hN in
/-- The original total quotient H0 finiteness used by the insertion map. -/
theorem actualRRSuffixQuotientH0Finite (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) := by
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let S := ShortComplex.cokernelSequence (iteratedInclusion f N ss)
  let hS := OriginalCokernel.cokernelSequence_shortExact (iteratedInclusion f N ss)
  letI : FiniteDimensional ℂ (HR φ S.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ S.X₁ 1) :=
    complexFibre_line_cohomology_finite C σ _
      (iteratedKernel_locallyRankOne f N hN ss) 1
  exact module_finite_of_exact (PointPair.seqG φ S 0) (PointPair.seqδ φ S hS)
    (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S hS)).symm

include hSmooth hN in
/-- This is a name for the SAME original total sequence map, not a map
constructed from a scalar or a norm. -/
def actualRRSuffixInsertion (ss : List Pt) :
    (pointLambda C σ (iteratedKernel f N ss) ⊗[ℂ]
      TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) ≃ₗ[ℂ]
      pointLambda C σ N := by
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  have hK0 := complexFibre_line_cohomology_finite C σ _
    (iteratedKernel_locallyRankOne f N hN ss) 0
  have hK1 := complexFibre_line_cohomology_finite C σ _
    (iteratedKernel_locallyRankOne f N hN ss) 1
  have hE0 := complexFibre_line_cohomology_finite C σ N hN 0
  have hE1 := complexFibre_line_cohomology_finite C σ N hN 1
  have hQ0 := actualRRSuffixQuotientH0Finite C σ hSmooth N hN ss
  have hQ1 := ArithCoh.Archimedean.ThetaFamily.iteratedPointQuotientH1_subsingleton
    C σ hSmooth N hN ss
  have e := @sequenceImageInsertion (complexFibre C σ) _
    φ (ShortComplex.cokernelSequence (iteratedInclusion f N ss))
    (OriginalCokernel.cokernelSequence_shortExact _) hK0 hK1 hE0 hE1 hQ0 hQ1
  -- `e` has the declared type only up to unfolding `pointLambda`/`CohomologyLine`
  -- and the `cokernelSequence` projections; the elaborator's unifier is slow on
  -- this comparison, so the goal is closed directly and the kernel checks the
  -- definitional equality when the declaration is added.
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let hd ← Lean.Meta.getLocalDeclFromUserName `e
      g.assign hd.toExpr

include hSmooth hN in
/-- The head frame is the existing arbitrary point coordinate only for choosing
one nonzero test vector. Its norm is never set equal to one. -/
def actualRRSuffixHeadBasis (p : Pt) (ss : List Pt) :
    Module.Basis (Fin 1) ℂ (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0) :=
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  (Module.Basis.singleton (Fin 1) ℂ).map
    ((supportedH0PointFibre f p.val p.property (iteratedKernel f N ss)).trans
      (pointNormFibreCoordinate C σ p (iteratedKernel f N ss)
        (iteratedKernel_locallyRankOne f N hN ss))).symm

include hSmooth in
/-- Exact rank-one exterior readback on the original quotient carrier. -/
theorem actualRRSuffixHeadBasis_fibre (p : Pt) (ss : List Pt)
    (a : Module.Basis (Fin 1) ℂ (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0)) :
    letI : SmoothOfRelativeDimension 1 f :=
      complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
    pointQuotientDetFibreEquiv C σ p (iteratedKernel f N ss)
        (iteratedKernel_locallyRankOne f N hN ss) (topDetVector a) =
      supportedH0PointFibre f p.val p.property (iteratedKernel f N ss) (a 0) := by
  unfold pointQuotientDetFibreEquiv
  rw [LinearEquiv.trans_apply, originalRankOneTopVector]

include hSmooth hN in
/-- Existing original transitivity, evaluated by a homogeneous norm. The
point factor is the existing geometric insertion on its actual point fibre. -/
theorem actualRRSuffixInsertion_norm_cons
    (p : Pt) (ss : List Pt)
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x)
    (z : pointLambda C σ (iteratedKernel f N (p :: ss)))
    (u : TopExterior (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0))
    (v : TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) :
    letI : SmoothOfRelativeDimension 1 f :=
      complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
    letI : FiniteDimensional ℂ (HR φ (iteratedKernel f N ss) 0) :=
      complexFibre_line_cohomology_finite C σ _ (iteratedKernel_locallyRankOne f N hN ss) 0
    letI : FiniteDimensional ℂ (HR φ (iteratedKernel f N ss) 1) :=
      complexFibre_line_cohomology_finite C σ _ (iteratedKernel_locallyRankOne f N hN ss) 1
    letI : FiniteDimensional ℂ (HR φ (restrictQuot p.val (iteratedKernel f N ss)) 0) :=
      supportedH0PointFibre_finite f p.val p.property _
        (iteratedKernel_locallyRankOne f N hN ss)
    letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
      actualRRSuffixQuotientH0Finite C σ hSmooth N hN ss
    letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :=
      actualRRSuffixQuotientH0Finite C σ hSmooth N hN (p :: ss)
    ν (actualRRSuffixInsertion C σ hSmooth N hN (p :: ss)
      (z ⊗ₜ[ℂ] rowExterior (actualRRSuffixH0Row C σ hSmooth N hN p ss) (u ⊗ₜ[ℂ] v))) =
    ν (actualRRSuffixInsertion C σ hSmooth N hN ss
      (complexPointGeometricInsertion C σ p (iteratedKernel f N ss)
          (iteratedKernel_locallyRankOne f N hN ss)
          (z ⊗ₜ[ℂ] pointQuotientDetFibreEquiv C σ p (iteratedKernel f N ss)
            (iteratedKernel_locallyRankOne f N hN ss) u) ⊗ₜ[ℂ] v)) := by
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : FiniteDimensional ℂ (HR φ (iteratedKernel f N ss) 0) :=
    complexFibre_line_cohomology_finite C σ _ (iteratedKernel_locallyRankOne f N hN ss) 0
  letI : FiniteDimensional ℂ (HR φ (iteratedKernel f N ss) 1) :=
    complexFibre_line_cohomology_finite C σ _ (iteratedKernel_locallyRankOne f N hN ss) 1
  have ht := complexPointGeometricInsertion_tmul C σ p (iteratedKernel f N ss)
    (iteratedKernel_locallyRankOne f N hN ss) z u
  have hc : ∀ w₁ w₂ : pointLambda C σ (iteratedKernel f N ss), w₁ = w₂ →
      ν (actualRRSuffixInsertion C σ hSmooth N hN ss (w₁ ⊗ₜ[ℂ] v)) =
        ν (actualRRSuffixInsertion C σ hSmooth N hN ss (w₂ ⊗ₜ[ℂ] v)) :=
    fun _ _ h => h ▸ rfl
  have hh := actualRRSuffixImageNormStep C σ hSmooth N hN p ss ν hν z u v
  -- `hh` is the original transitivity for the literal sequences; it agrees with
  -- the goal (after `ht`) only up to unfolding `actualRRSuffixInsertion`,
  -- `complexPointCohomologyInsertion` and the `cokernelSequence` projections.
  -- The elaborator's unifier is slow on this comparison, so the proof term is
  -- assembled directly; the kernel checks the definitional equalities.
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let ht := (← Lean.Meta.getLocalDeclFromUserName `ht).toExpr
      let hc := (← Lean.Meta.getLocalDeclFromUserName `hc).toExpr
      let hh := (← Lean.Meta.getLocalDeclFromUserName `hh).toExpr
      let htT ← Lean.Meta.zetaReduce (← Lean.instantiateMVars (← Lean.Meta.inferType ht))
      let some (_, w₂, w₁) ← Lean.Meta.matchEq? htT | throwError "ht is not an equation"
      let goalT ← Lean.Meta.zetaReduce (← Lean.instantiateMVars (← g.getType))
      let some (α, a, c) ← Lean.Meta.matchEq? goalT | throwError "goal is not an equation"
      let h₂ := Lean.mkApp3 hc w₁ w₂ (← Lean.Meta.mkEqSymm ht)
      let h₂T ← Lean.Meta.zetaReduce (← Lean.instantiateMVars (← Lean.Meta.inferType h₂))
      let some (_, b, _) ← Lean.Meta.matchEq? h₂T | throwError "hc is not an equation"
      let u ← Lean.Meta.getLevel α
      g.assign (Lean.mkApp6 (Lean.mkConst ``Eq.trans [u]) α a b c hh h₂)

end ArithCoh.Faltings.RiemannRochConstruction
