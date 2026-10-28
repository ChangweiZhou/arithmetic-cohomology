import FaltingsRROriginalSupportFiltrationEvaluation
import FaltingsPrimeHorizontalImageInsertion

/-! SOURCE ONLY / UNCOMPILED. The full-list endpoint of the original suffix
component maps is the SAME support evaluation used in the retained canonical
Gram matrices. The only comparison is the actual pullback composition mate. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical
local macro "originalSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "originalMember%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernel
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint_mem_ordered)
namespace ArithCoh.Faltings.RiemannRochConstruction

private def originalSupportCompositeMap {A D X : Scheme.{0}}
    (i : D ⟶ X) (r : A ⟶ D) (N : X.Modules) :
    restrictQuot i N ⟶ restrictQuot (r ≫ i) N :=
  (Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
        ((Scheme.Modules.pullback i).obj N)) ≫
    (Scheme.Modules.pushforwardComp r i).hom.app
      ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback i).obj N)) ≫
    (Scheme.Modules.pushforward (r ≫ i)).map
      ((Scheme.Modules.pullbackComp r i).hom.app N)

private theorem originalSupportCompositeMap_unit {A D X : Scheme.{0}}
    (i : D ⟶ X) (r : A ⟶ D) (N : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N ≫
      originalSupportCompositeMap i r N =
        (Scheme.Modules.pullbackPushforwardAdjunction (r ≫ i)).unit.app N := by
  let e := Scheme.Modules.pullbackComp r i
  let P := Scheme.Modules.pushforward (r ≫ i)
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (Scheme.Modules.pullbackPushforwardAdjunction r))
    (Scheme.Modules.pullbackPushforwardAdjunction (r ≫ i)) e.inv N
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have hh := congrArg (fun a => a ≫ P.map (e.hom.app N)) h
  simp only [P, e, Functor.comp_obj, Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id] at hh
  simpa only [originalSupportCompositeMap, Adjunction.comp_unit_app, Category.assoc] using hh

private def originalSupportComponentMap {A D X : Scheme.{0}}
    (i : D ⟶ X) (r : A ⟶ D) (p : A ⟶ X) (h : r ≫ i = p)
    (N : X.Modules) : restrictQuot i N ⟶ restrictQuot p N :=
  h ▸ originalSupportCompositeMap i r N

private theorem originalSupportComponentMap_unit {A D X : Scheme.{0}}
    (i : D ⟶ X) (r : A ⟶ D) (p : A ⟶ X) (h : r ≫ i = p)
    (N : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N ≫
      originalSupportComponentMap i r p h N =
        (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N := by
  subst p
  exact originalSupportCompositeMap_unit i r N

private theorem originalSupportComponentMap_app_top {A D X : Scheme.{0}}
    (i : D ⟶ X) (r : A ⟶ D) (p : A ⟶ X) (h : r ≫ i = p)
    (N : X.Modules) (s : Γ((Scheme.Modules.pullback i).obj N, ⊤)) :
    (originalSupportComponentMap i r p h N).app ⊤ s =
      ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤
        (((Scheme.Modules.pullbackComp r i).hom.app N).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
            ((Scheme.Modules.pullback i).obj N)).app ⊤ s)) := by
  subst p
  simp only [originalSupportComponentMap, originalSupportCompositeMap,
    Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    AddCommGrpCat.id_apply, Scheme.Hom.preimage_top,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app]
  rfl

/-- Scalar-action transport in the already fixed section equivalence cannot
change its underlying section. This is independent of any arithmetic data. -/
private theorem originalSupportSections_transport_apply
    {R : Type} [CommRing R] {D X : Scheme.{0}} (i : D ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules)
    (p p' : D ⟶ Spec (CommRingCat.of R)) (h : p = p')
    (e : letI := p.sectionsAlgebra (⊤ : D.Opens)
      letI : Module R Γ((Scheme.Modules.pullback i).obj N, ⊤) :=
        Module.compHom _ (algebraMap R Γ(D, ⊤))
      HR (baseHom b) (restrictQuot i N) 0 ≃ₗ[R]
        Γ((Scheme.Modules.pullback i).obj N, ⊤))
    (x : HR (baseHom b) (restrictQuot i N) 0) : (h ▸ e) x = e x := by
  cases h
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra primeNormHasExt primeNormPointHasExt
  primeNormPointInjectives
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "i" => arithmeticComplexSupportInclusion C σ E
local notation "r[" j "]" => actualRRRestrictionSupportPoint C E σ j
local notation "p[" j "]" => primeHorizontalOriginalPoint C E σ j

private theorem originalSupportComponent_eq (j : J) : r[j] ≫ i = (p[j]).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
    primeHorizontalActualSupport_component C E σ j

/-- Literal original-support component projection. -/
def actualRROriginalSupportComponentMap (N : (complexFibre C σ).Modules) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    restrictQuot i N ⟶ restrictQuot (p[j]).val N :=
  letI : Algebra K ℂ := σ.toAlgebra
  originalSupportComponentMap i r[j] (p[j]).val (originalSupportComponent_eq C E σ j) N

/-- The original ordered quotient map preserves its actual component projections. -/
theorem actualRROriginalSupportComponentMap_ordered
    (N : (complexFibre C σ).Modules) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    primeHorizontalOrderedQuotientMap C E σ N ≫
      actualRROriginalSupportComponentMap C E σ N j =
      actualRRSuffixPointQuotientMap C σ N (primeHorizontalOrderedPoints C E σ)
        (p[j]) ((originalMember%) C E σ j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  apply (cancel_epi (cokernel.π (iteratedInclusion (complexFibreMap C σ) N
    (primeHorizontalOrderedPoints C E σ)))).1
  rw [← Category.assoc, primeHorizontalOrderedQuotientMap_projection,
    actualRRSuffixPointQuotientMap_projection]
  exact originalSupportComponentMap_unit i r[j] (p[j]).val
    (originalSupportComponent_eq C E σ j) N

private theorem actualRROriginalSupportSections_apply (N : C.X.Modules)
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot i (complexLine C σ N)) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    (originalSections% arithmeticComplexQuotientH0Sections) C σ E N x =
      ArithCoh.ClosedImmersion.globalSectionsEquiv i
        ((Scheme.Modules.pullback i).obj (complexLine C σ N))
          (H0AddEquiv (modAb (restrictQuot i (complexLine C σ N))) ⊤ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [(originalSections% arithmeticComplexQuotientH0Sections.eq_1)]
  dsimp only [id]
  rw [originalSupportSections_transport_apply]
  rfl

local macro "evalEquiv%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationEquiv
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- The support evaluation identity over abstract morphisms. The two component
proofs are kept separate so that the concrete instantiation is syntactic. -/
private theorem originalSupportEvaluation_generic {D X : Scheme.{0}} (ι₀ : D ⟶ X)
    (r : Spec (CommRingCat.of ℂ) ⟶ D) (p : Spec (CommRingCat.of ℂ) ⟶ X) (h h' : r ≫ ι₀ = p)
    (M : X.Modules)
    (s : Γ((Scheme.Modules.pushforward ι₀).obj ((Scheme.Modules.pullback ι₀).obj M), ⊤)) :
    @Eq (GeometricComplexPointFibre M p)
    (((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤
      (((Scheme.Modules.pullbackComp r ι₀).hom.app M).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
          ((Scheme.Modules.pullback ι₀).obj M)).app ⊤ s)))
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullbackComp r ι₀).app M ≪≫ (Scheme.Modules.pullbackCongr h').app M :
        (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback ι₀).obj M) ≅
          (Scheme.Modules.pullback p).obj M)).hom
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
          ((Scheme.Modules.pullback ι₀).obj M)).app ⊤
        (ArithCoh.ClosedImmersion.globalSectionsEquiv ι₀ ((Scheme.Modules.pullback ι₀).obj M) s))) :=
  rfl

/-- The component H0 map is exactly the retained support evaluation, with its
original pullbackComp and pullbackCongr normalization. -/
theorem actualRROriginalSupportComponentMap_evaluation (N : C.X.Modules) (j : J)
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot i (complexLine C σ N)) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    supportedH0PointFibre (complexFibreMap C σ) (p[j]).val (p[j]).property
        (complexLine C σ N)
      (cohomologyLinearMap (baseHom (complexFibreMap C σ))
        (actualRROriginalSupportComponentMap C E σ (complexLine C σ N) j) 0 x) =
      actualRRRestrictionPointEvaluation C E σ N j x := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [show supportedH0PointFibre (complexFibreMap C σ) (p[j]).val (p[j]).property
      (complexLine C σ N)
        (cohomologyLinearMap (baseHom (complexFibreMap C σ))
          (actualRROriginalSupportComponentMap C E σ (complexLine C σ N) j) 0 x) =
      (actualRROriginalSupportComponentMap C E σ (complexLine C σ N) j).app ⊤
        (H0AddEquiv (modAb (restrictQuot i (complexLine C σ N))) ⊤ x) from
    H0AddEquiv_comp_mk₀ ⊤ x
      ((moduleSheafToAb (complexFibre C σ)).map
        (actualRROriginalSupportComponentMap C E σ (complexLine C σ N) j))]
  rw [actualRROriginalSupportComponentMap, originalSupportComponentMap_app_top]
  -- Rewrite the evaluation into the generic shape with the built equation lemmas
  -- (avoids unfolding its `let`/`have` body, which the kernel cannot compare cheaply).
  rw [(evalEquiv% actualRRRestrictionPointEvaluation_fun) C E σ N j x,
    actualRROriginalSupportSections_apply C E σ N x,
    (evalEquiv% actualRRRestrictionSectionsPointFun.eq_1),
    (evalEquiv% actualRRRestrictionSupportFibreIso.eq_1)]
  exact originalSupportEvaluation_generic i r[j] (p[j]).val
    (originalSupportComponent_eq C E σ j) (actualRRRestrictionPointEvaluation._proof_5 C E σ j)
    (complexLine C σ N) (H0AddEquiv (modAb (restrictQuot i (complexLine C σ N))) ⊤ x)

/-- Full-list endpoint of the suffix readbacks. This is the SAME evaluation
matrix as the canonical numerator/unit Gram construction, not an independent
identification of the quotient with a sum of point fibres. -/
theorem actualRRSuffixPointEvaluation_full_original (N : C.X.Modules) (j : J)
    (x : HR (baseHom (complexFibreMap C σ))
      (cokernel (iteratedInclusion (complexFibreMap C σ) (complexLine C σ N)
        (primeHorizontalOrderedPoints C E σ))) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualRRSuffixPointEvaluation C σ (complexLine C σ N)
      (primeHorizontalOrderedPoints C E σ) (p[j]) ((originalMember%) C E σ j) x =
      actualRRRestrictionPointEvaluation C E σ N j
        (cohomologyLinearMap (baseHom (complexFibreMap C σ))
          (primeHorizontalOrderedQuotientMap C E σ (complexLine C σ N)) 0 x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [← actualRROriginalSupportComponentMap_evaluation C E σ N j]
  change _ = supportedH0PointFibre (complexFibreMap C σ) (p[j]).val (p[j]).property
    (complexLine C σ N) (((cohomologyLinearMap (baseHom (complexFibreMap C σ)) _ 0).comp
      (cohomologyLinearMap (baseHom (complexFibreMap C σ)) _ 0)) x)
  rw [← PointPair.moduleMap_comp, actualRROriginalSupportComponentMap_ordered]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction
