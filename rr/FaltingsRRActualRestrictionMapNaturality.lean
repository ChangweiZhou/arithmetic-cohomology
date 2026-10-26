import FaltingsRRActualRestrictionGreenFrame
import FaltingsRROriginalQuotientH0TmulOriginal07Check
import FaltingsRROriginalQuotientH0ExplicitCoercionNoAuditCheck
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! SOURCE ONLY / UNCOMPILED. Naturality for an arbitrary actual E-sheaf
morphism, not merely the restriction of an ambient-X morphism. The original
closed-immersion H0 comparison, original quotient scalar extension, support
component, and point pullback comparisons are all retained. No matrix or
pointwise equality is supplied by the caller. No compiler/tests/build/Git. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct Classical
local macro "actualMapSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualMapSectionsApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0ExplicitCoercionNoAuditCheck
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_apply)
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The original HR0 map reads back as the actual section map. -/
theorem actualRRH0Map_sections
    {R : Type} [CommRing R] {X : Scheme} (φ : R →+* Γ(X, ⊤))
    {F G : X.Modules} (a : F ⟶ G) (x : HR φ F 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    H0AddEquiv (modAb G) ⊤ (cohomologyLinearMap φ a 0 x) =
      a.app ⊤ (H0AddEquiv (modAb F) ⊤ x) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  H0AddEquiv_comp_mk₀ ⊤ x ((moduleSheafToAb X).map a)

section OriginalRestriction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ) (N M : C.X.Modules)
  (hN : LocallyRankOne N) (hM : LocallyRankOne M)
local notation "R[" F "]" => (Scheme.Modules.pullback E.ι).obj F
local notation "Q[" F "]" => restrictQuot E.ι F
local notation "p" => arithmeticComplexSupportFirst C σ E
local notation "i" => arithmeticComplexSupportInclusion C σ E
local notation "T[" F "]" => (Scheme.Modules.pullback i).obj (complexLine C σ F)
local notation "Qσ[" F "]" => restrictQuot i (complexLine C σ F)
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "φσ" => baseHom (complexFibreMap C σ)

/-- The actual E-only map on the original complex support, through exactly
the original coefficient isomorphisms, without inventing an ambient map. -/
def actualRRRestrictionComplexSheafMap (a : R[N] ⟶ R[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    T[N] ⟶ T[M] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (arithmeticComplexSupportCoefficientIso C σ E N).inv ≫
    (Scheme.Modules.pullback p).map a ≫
      (arithmeticComplexSupportCoefficientIso C σ E M).hom

/-- On an ambient map, the support-map construction is exactly its two
original pullbacks. This is naturality of the existing coefficient NatIso. -/
theorem actualRRRestrictionComplexSheafMap_ambient (a : N ⟶ M) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionComplexSheafMap C E σ N M
      ((Scheme.Modules.pullback E.ι).map a) =
    (Scheme.Modules.pullback i).map ((Scheme.Modules.pullback (complexFibreι C σ)).map a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hn := (arithmeticComplexSupportPullbackIso C σ E).hom.naturality a
  change (Scheme.Modules.pullback p).map ((Scheme.Modules.pullback E.ι).map a) ≫
      (arithmeticComplexSupportCoefficientIso C σ E M).hom =
    (arithmeticComplexSupportCoefficientIso C σ E N).hom ≫
      (Scheme.Modules.pullback i).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a) at hn
  unfold actualRRRestrictionComplexSheafMap
  rw [hn, Iso.inv_hom_id_assoc]

/-- The original supported complex quotient H0 map of that actual support map. -/
def actualRRRestrictionComplexH0Map (a : R[N] ⟶ R[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    HR φσ Qσ[N] 0 →ₗ[ℂ] HR φσ Qσ[M] 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cohomologyLinearMap φσ ((Scheme.Modules.pushforward i).map
    (actualRRRestrictionComplexSheafMap C E σ N M a)) 0

/-- Naturality of the existing derived closed-immersion equivalence. This
avoids replacing that equivalence by an unproved degree-zero surrogate. -/
theorem actualRRRestrictionClosedH0_natural (a : R[N] ⟶ R[M])
    (x : HR (baseHom C.f) Q[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalSupportedQuotientEquiv C E M
      (cohomologyLinearMap (baseHom C.f) ((Scheme.Modules.pushforward E.ι).map a) 0 x) =
    cohomologyLinearMap φ a 0 (originalSupportedQuotientEquiv C E N x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact closedEmbedding_sheafH'_equiv_naturality E.ι.base E.ι.isClosedEmbedding
    ((moduleSheafToAb E.D).map a) 0 ⊤ x

/-- The inverse square used by the ORIGINAL canonical restriction frame. -/
theorem actualRRRestrictionClosedH0_symm_natural (a : R[N] ⟶ R[M])
    (x : HR φ R[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalSupportedQuotientEquiv C E M).symm
      (cohomologyLinearMap φ a 0 x) =
    cohomologyLinearMap (baseHom C.f) ((Scheme.Modules.pushforward E.ι).map a) 0
      ((originalSupportedQuotientEquiv C E N).symm x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (originalSupportedQuotientEquiv C E M).injective
  rw [LinearEquiv.apply_symm_apply, actualRRRestrictionClosedH0_natural,
    LinearEquiv.apply_symm_apply]

/-- The complex quotient-H0 section map is natural for every support map. -/
theorem actualRRRestrictionComplexH0Map_sections (a : R[N] ⟶ R[M])
    (x : HR φσ Qσ[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (actualMapSections% arithmeticComplexQuotientH0Sections) C σ E M
      (actualRRRestrictionComplexH0Map C E σ N M a x) =
    (actualRRRestrictionComplexSheafMap C E σ N M a).app ⊤
      ((actualMapSections% arithmeticComplexQuotientH0Sections) C σ E N x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualMapSectionsApply%, actualMapSectionsApply%]
  exact actualRRH0Map_sections φσ
    ((Scheme.Modules.pushforward i).map
      (actualRRRestrictionComplexSheafMap C E σ N M a)) x

/-- Original quotient base change is natural for arbitrary E-only maps.
The pure-tensor normalization already established for the original map is
used verbatim, then actual adjunction-unit naturality finishes the square. -/
theorem actualRRRestrictionQuotientBaseChange_natural (a : R[N] ⟶ R[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra (𝓞 K) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    ∀ x : ℂ ⊗[𝓞 K] HR (baseHom C.f) Q[N] 0,
    actualRRRestrictionComplexH0Map C E σ N M a
      (arithmeticOriginalQuotientH0 C σ E N hN x) =
    arithmeticOriginalQuotientH0 C σ E M hM
      ((cohomologyLinearMap (baseHom C.f)
        ((Scheme.Modules.pushforward E.ι).map a) 0).baseChange ℂ x) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul z x =>
      apply (H0AddEquiv (modAb Qσ[M]) ⊤).injective
      rw [actualRRH0Map_sections, arithmeticOriginalQuotientH0_tmul,
        LinearMap.baseChange_tmul, arithmeticOriginalQuotientH0_tmul,
        actualRRH0Map_sections]
      change (actualRRRestrictionComplexSheafMap C E σ N M a).app ⊤
          ((arithmeticComplexSupportCoefficientIso C σ E N).hom.app ⊤
            (baseHom (arithmeticComplexSupportMap C σ E) z •
              (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app R[N]).app ⊤
                (H0AddEquiv (modAb Q[N]) ⊤ x)))) =
        (arithmeticComplexSupportCoefficientIso C σ E M).hom.app ⊤
          (baseHom (arithmeticComplexSupportMap C σ E) z •
            (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app R[M]).app ⊤
              (a.app ⊤ (H0AddEquiv (modAb Q[N]) ⊤ x))))
      simp only [actualRRRestrictionComplexSheafMap, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply]
      rw [show (arithmeticComplexSupportCoefficientIso C σ E N).inv.app ⊤
          ((arithmeticComplexSupportCoefficientIso C σ E N).hom.app ⊤ _) = _ from
          congrArg (fun t => t.app ⊤ _) (arithmeticComplexSupportCoefficientIso C σ E N).hom_inv_id]
      rw [Scheme.Modules.Hom.app_smul, pullbackUnit_naturality]

/-- The scalar-extended ORIGINAL canonical restriction-H0 map, including
both scalar-extension stages and the retained closed-immersion comparison. -/
theorem actualRRRestrictionCanonicalScalarExtension_natural (a : R[N] ⟶ R[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra K ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x : ℂ ⊗[K] (K ⊗[𝓞 K] HR φ R[N] 0),
    actualRRRestrictionComplexH0Map C E σ N M a
      (originalSupportedCanonicalPointScalarExtension C E N hN σ x) =
    originalSupportedCanonicalPointScalarExtension C E M hM σ
      (((cohomologyLinearMap φ a 0).baseChange K).baseChange ℂ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy =>
          simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
      | tmul k x =>
          simp only [originalSupportedCanonicalPointScalarExtension,
            LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
          rw [actualRRRestrictionQuotientBaseChange_natural,
            LinearMap.baseChange_tmul, actualRRRestrictionClosedH0_symm_natural]

end OriginalRestriction

section OriginalPoints
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "R[" F "]" => (Scheme.Modules.pullback E.ι).obj F
local notation "i" => arithmeticComplexSupportInclusion C σ E
local notation "r[" j "]" => actualRRRestrictionSupportPoint C E σ j
local notation "q[" j "]" => (primeHorizontalOriginalPoint C E σ j).val
local notation "T[" F "]" => (Scheme.Modules.pullback i).obj (complexLine C σ F)
local notation "Qσ[" F "]" => restrictQuot i (complexLine C σ F)
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "φσ" => baseHom (complexFibreMap C σ)

/-- Exactly the composition/congruence comparison already occurring in the
original point-evaluation definition. -/
def actualRRRestrictionPointComparison (N : C.X.Modules) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullback r[j]).obj T[N] ≅
      (Scheme.Modules.pullback q[j]).obj (complexLine C σ N) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.pullbackComp r[j] i).app (complexLine C σ N) ≪≫
    (Scheme.Modules.pullbackCongr (show r[j] ≫ i = q[j] from by
      simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
        primeHorizontalActualSupport_component C E σ j)).app (complexLine C σ N)

/-- The literal map between original geometric point fibres induced by an
E-only sheaf morphism. The point and coefficient comparisons are fixed. -/
def actualRRRestrictionPointMap (N M : C.X.Modules)
    (a : R[N] ⟶ R[M]) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    GeometricComplexPointFibre (complexLine C σ N) q[j] →ₗ[ℂ]
      GeometricComplexPointFibre (complexLine C σ M) q[j] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((actualRRRestrictionPointComparison C E σ N j).inv ≫
      (Scheme.Modules.pullback r[j]).map
        (actualRRRestrictionComplexSheafMap C E σ N M a) ≫
      (actualRRRestrictionPointComparison C E σ M j).hom)).hom

/-- For an ambient arithmetic map, the arbitrary E-map point construction
is exactly the original double-pullback map on geometric fibres. -/
theorem actualRRRestrictionPointMap_ambient
    (N M : C.X.Modules) (a : N ⟶ M) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointMap C E σ N M ((Scheme.Modules.pullback E.ι).map a) j =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback q[j]).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a))).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := Scheme.Modules.pullbackComp r[j] i ≪≫
    Scheme.Modules.pullbackCongr (show r[j] ≫ i = q[j] from by
      simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
        primeHorizontalActualSupport_component C E σ j)
  have hn := e.hom.naturality ((Scheme.Modules.pullback (complexFibreι C σ)).map a)
  change (Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback i).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a)) ≫
      (actualRRRestrictionPointComparison C E σ M j).hom =
    (actualRRRestrictionPointComparison C E σ N j).hom ≫
      (Scheme.Modules.pullback q[j]).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a) at hn
  unfold actualRRRestrictionPointMap
  rw [actualRRRestrictionComplexSheafMap_ambient, hn, Iso.inv_hom_id_assoc]

/-- The ORIGINAL point evaluation commutes with the actual support map.
This is exactly the adjunction-unit naturality square on the retained H0. -/
theorem actualRRRestrictionPointEvaluation_natural
    (N M : C.X.Modules) (a : R[N] ⟶ R[M]) (j : J)
    (x : HR φσ Qσ[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ M j
      (actualRRRestrictionComplexH0Map C E σ N M a x) =
    actualRRRestrictionPointMap C E σ N M a j
      (actualRRRestrictionPointEvaluation C E σ N j x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold actualRRRestrictionPointEvaluation
  rw [actualRRRestrictionComplexH0Map_sections]
  change (actualRRRestrictionPointComparison C E σ M j).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction r[j]).unit.app T[M]).app ⊤
        ((actualRRRestrictionComplexSheafMap C E σ N M a).app ⊤
          ((actualMapSections% arithmeticComplexQuotientH0Sections) C σ E N x))) = _
  rw [← pullbackUnit_naturality]
  simp only [actualRRRestrictionPointMap, Functor.map_comp, ModuleCat.comp_apply]
  change _ = (actualRRRestrictionPointComparison C E σ M j).hom.app ⊤
    (((Scheme.Modules.pullback r[j]).map
      (actualRRRestrictionComplexSheafMap C E σ N M a)).app ⊤
      ((actualRRRestrictionPointComparison C E σ N j).inv.app ⊤
        ((actualRRRestrictionPointComparison C E σ N j).hom.app ⊤ _)))
  rw [show (actualRRRestrictionPointComparison C E σ N j).inv.app ⊤
      ((actualRRRestrictionPointComparison C E σ N j).hom.app ⊤ _) = _ from
    congrArg (fun t => t.app ⊤ _) (actualRRRestrictionPointComparison C E σ N j).hom_inv_id]

/-- The requested scalar-extension/evaluation square for an arbitrary actual
E-map, in the canonical arithmetic H0 carriers and original complex fibres. -/
theorem actualRRRestrictionCanonicalPoint_natural
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (a : R[N] ⟶ R[M]) (j : J)
    (x : ℂ ⊗[K] (K ⊗[𝓞 K] HR φ R[N] 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ M j
      (originalSupportedCanonicalPointScalarExtension C E M hM σ
        (((cohomologyLinearMap φ a 0).baseChange K).baseChange ℂ x)) =
    actualRRRestrictionPointMap C E σ N M a j
      (actualRRRestrictionPointEvaluation C E σ N j
        (originalSupportedCanonicalPointScalarExtension C E N hN σ x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← actualRRRestrictionCanonicalScalarExtension_natural C E σ N M hN hM a x]
  exact actualRRRestrictionPointEvaluation_natural C E σ N M a j _
/-- Ambient specialization requested for actual arithmetic isomorphism
transport. Apply this to e.hom; no alternative point-map identification is
left for the caller to supply. -/
theorem actualRRRestrictionCanonicalPoint_ambient
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (a : N ⟶ M) (j : J)
    (x : ℂ ⊗[K] (K ⊗[𝓞 K] HR φ R[N] 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ M j
      (originalSupportedCanonicalPointScalarExtension C E M hM σ
        (((cohomologyLinearMap φ ((Scheme.Modules.pullback E.ι).map a) 0).baseChange K).baseChange ℂ x)) =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback q[j]).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a)))
      (actualRRRestrictionPointEvaluation C E σ N j
        (originalSupportedCanonicalPointScalarExtension C E N hN σ x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRRestrictionCanonicalPoint_natural,
    actualRRRestrictionPointMap_ambient]

end OriginalPoints
end ArithCoh.Faltings.RiemannRochConstruction
