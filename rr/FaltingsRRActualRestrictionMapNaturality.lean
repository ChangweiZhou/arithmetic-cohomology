import FaltingsRRActualRestrictionGreenFrame
import FaltingsRROriginalQuotientH0TmulOriginal07Check
import FaltingsRROriginalQuotientH0ExplicitCoercionNoAuditCheck
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.ClosedImmersion.ModuleCohomologyNaturality
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! Naturality for an arbitrary actual E-sheaf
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
    H0AddEquiv (modAb G) ⊤ (cohomologyLinearMap φ a 0 x) =
      a.app ⊤ (H0AddEquiv (modAb F) ⊤ x) :=
  H0AddEquiv_comp_mk₀ ⊤ x ((moduleSheafToAb X).map a)

/-- An inverse section map after the forward section map of the SAME iso. -/
private theorem actualRRModulesIso_hom_inv_app {X : Scheme} {F G : X.Modules}
    (e : F ≅ G) (U : X.Opens) (y : Γ(F, U)) : e.inv.app U (e.hom.app U y) = y := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
  rfl

/-- Conjugating a sheaf map by isomorphisms, evaluated on a scalar multiple. -/
private theorem actualRRModulesIso_conj_smul {X : Scheme} {A A' B B' : X.Modules}
    (eA : A ≅ A') (eB : B ≅ B') (f : A ⟶ B) (c : Γ(X, ⊤)) (u : Γ(A, ⊤)) :
    (eA.inv ≫ f ≫ eB.hom).app ⊤ (eA.hom.app ⊤ (c • u)) = eB.hom.app ⊤ (c • f.app ⊤ u) := by
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, actualRRModulesIso_hom_inv_app, Scheme.Modules.Hom.app_smul]

private theorem actualRRModules_pushforward_app_top {X Y : Scheme} (f : X ⟶ Y)
    {A B : X.Modules} (g : A ⟶ B) (y : Γ(A, ⊤)) :
    ((Scheme.Modules.pushforward f).map g).app ⊤ y = g.app ⊤ y := rfl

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

include σ in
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
  unfold originalSupportedQuotientEquiv
  simpa only [closedImmersion_sheafH_overBase_linearEquiv, baseHom_comp] using
    closedImmersion_sheafH_linearEquiv_naturality E.ι a 0 (baseHom C.f) x

include σ in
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
  rw [LinearEquiv.apply_symm_apply, actualRRRestrictionClosedH0_natural C E σ N M,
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
  exact ((actualMapSectionsApply%) C σ E M _).trans
    ((actualRRH0Map_sections φσ
      ((Scheme.Modules.pushforward i).map
        (actualRRRestrictionComplexSheafMap C E σ N M a)) x).trans
      (congrArg ((actualRRRestrictionComplexSheafMap C E σ N M a).app ⊤)
        ((actualMapSectionsApply%) C σ E N x).symm))

private theorem actualRRRestrictionQuotientBaseChange_tmul (a : R[N] ⟶ R[M]) (z : ℂ)
    (x : HR (baseHom C.f) Q[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionComplexH0Map C E σ N M a
        (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ x)) =
      arithmeticOriginalQuotientH0 C σ E M hM
        ((cohomologyLinearMap (baseHom C.f)
          ((Scheme.Modules.pushforward E.ι).map a) 0).baseChange ℂ (z ⊗ₜ x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have key : H0AddEquiv (modAb Qσ[M]) ⊤
        (actualRRRestrictionComplexH0Map C E σ N M a
          (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ x))) =
      H0AddEquiv (modAb Qσ[M]) ⊤ (arithmeticOriginalQuotientH0 C σ E M hM
        ((cohomologyLinearMap (baseHom C.f)
          ((Scheme.Modules.pushforward E.ι).map a) 0).baseChange ℂ (z ⊗ₜ x))) := by
    rw [actualRRRestrictionComplexH0Map, actualRRH0Map_sections]
    rw [arithmeticOriginalQuotientH0_tmul, LinearMap.baseChange_tmul,
      arithmeticOriginalQuotientH0_tmul, actualRRH0Map_sections]
    have hn : ((Scheme.Modules.pullback p).map a).app (p ⁻¹ᵁ ⊤)
          (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app R[N]).app ⊤
            (H0AddEquiv (modAb (restrictQuot E.ι N)) ⊤ x)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app R[M]).app ⊤
          (((Scheme.Modules.pushforward E.ι).map a).app ⊤
            (H0AddEquiv (modAb ((Scheme.Modules.pushforward E.ι).obj R[N])) ⊤ x)) :=
      pullbackUnit_naturality p a ⊤ (H0AddEquiv (modAb (restrictQuot E.ι N)) ⊤ x)
    dsimp only
    rw [← hn]
    rw [actualRRModules_pushforward_app_top]
    exact actualRRModulesIso_conj_smul (arithmeticComplexSupportCoefficientIso C σ E N)
      (arithmeticComplexSupportCoefficientIso C σ E M) ((Scheme.Modules.pullback p).map a) _ _
  exact (H0AddEquiv (modAb Qσ[M]) ⊤).injective key

/-- Original quotient base change is natural for arbitrary E-only maps.
The pure-tensor normalization already established for the original map is
used verbatim, then actual adjunction-unit naturality finishes the square. -/
theorem actualRRRestrictionQuotientBaseChange_natural (a : R[N] ⟶ R[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x : ℂ ⊗[𝓞 K] HR (baseHom C.f) Q[N] 0,
    actualRRRestrictionComplexH0Map C E σ N M a
      (arithmeticOriginalQuotientH0 C σ E N hN x) =
    arithmeticOriginalQuotientH0 C σ E M hM
      ((cohomologyLinearMap (baseHom C.f)
        ((Scheme.Modules.pushforward E.ι).map a) 0).baseChange ℂ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul z x => exact actualRRRestrictionQuotientBaseChange_tmul C E σ N M hN hM a z x

private theorem actualRRCanonicalScalarExtension_tmul (N : C.X.Modules)
    (hN : LocallyRankOne N) (z : ℂ) (k : K) (x : HR φ R[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalSupportedCanonicalPointScalarExtension C E N hN σ (z ⊗ₜ[K] (k ⊗ₜ[𝓞 K] x)) =
      arithmeticOriginalQuotientH0 C σ E N hN
        ((k • z) ⊗ₜ[𝓞 K] (originalSupportedQuotientEquiv C E N).symm x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalSupportedCanonicalPointScalarExtension
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearEquiv.baseChange_tmul]

private theorem actualRRRestrictionCanonicalScalarExtension_tmul (a : R[N] ⟶ R[M])
    (z : ℂ) (k : K) (x : HR φ R[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionComplexH0Map C E σ N M a
      (originalSupportedCanonicalPointScalarExtension C E N hN σ (z ⊗ₜ[K] (k ⊗ₜ[𝓞 K] x))) =
    originalSupportedCanonicalPointScalarExtension C E M hM σ
      (((cohomologyLinearMap φ a 0).baseChange K).baseChange ℂ (z ⊗ₜ[K] (k ⊗ₜ[𝓞 K] x))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRCanonicalScalarExtension_tmul C E σ N hN, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, actualRRCanonicalScalarExtension_tmul C E σ M hM,
    actualRRRestrictionQuotientBaseChange_natural C E σ N M hN hM a, LinearMap.baseChange_tmul,
    actualRRRestrictionClosedH0_symm_natural C E σ N M a]

set_option maxHeartbeats 1000000 in
private theorem actualRRRestrictionCanonicalScalarExtension_left (a : R[N] ⟶ R[M]) (z : ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ y : K ⊗[𝓞 K] HR φ R[N] 0,
    actualRRRestrictionComplexH0Map C E σ N M a
      (originalSupportedCanonicalPointScalarExtension C E N hN σ (z ⊗ₜ[K] y)) =
    originalSupportedCanonicalPointScalarExtension C E M hM σ
      (((cohomologyLinearMap φ a 0).baseChange K).baseChange ℂ (z ⊗ₜ[K] y)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro y
  induction y using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add]
      exact (map_add (originalSupportedCanonicalPointScalarExtension C E M hM σ) _ _).symm
  | tmul k x => exact actualRRRestrictionCanonicalScalarExtension_tmul C E σ N M hN hM a z k x

/-- The scalar-extended ORIGINAL canonical restriction-H0 map, including
both scalar-extension stages and the retained closed-immersion comparison. -/
theorem actualRRRestrictionCanonicalScalarExtension_natural (a : R[N] ⟶ R[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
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
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul z x => exact actualRRRestrictionCanonicalScalarExtension_left C E σ N M hN hM a z x

end OriginalRestriction

section OriginalPoints
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
attribute [local instance] instFieldPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instFiniteDimensionalPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instIsSeparablePrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
local notation "J" =>
  @primeHorizontalPointIndex K (primeHorizontalGenericField C E) _ _ _ σ.toAlgebra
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
    (Scheme.Modules.pullbackCongr (actualRRRestrictionPointEvaluation._proof_5 C E σ j)).app (complexLine C σ N)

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
  have hn : (Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback i).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a)) ≫
      (actualRRRestrictionPointComparison C E σ M j).hom =
    (actualRRRestrictionPointComparison C E σ N j).hom ≫
      (Scheme.Modules.pullback q[j]).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map a) := by
    have h1 : (Scheme.Modules.pullback r[j]).map ((Scheme.Modules.pullback i).map
          ((Scheme.Modules.pullback (complexFibreι C σ)).map a)) ≫
          (Scheme.Modules.pullbackComp r[j] i).hom.app (complexLine C σ M) =
        (Scheme.Modules.pullbackComp r[j] i).hom.app (complexLine C σ N) ≫
          (Scheme.Modules.pullback (r[j] ≫ i)).map
            ((Scheme.Modules.pullback (complexFibreι C σ)).map a) :=
      (Scheme.Modules.pullbackComp r[j] i).hom.naturality _
    have h2 : (Scheme.Modules.pullback (r[j] ≫ i)).map
          ((Scheme.Modules.pullback (complexFibreι C σ)).map a) ≫
          (Scheme.Modules.pullbackCongr
            (actualRRRestrictionPointEvaluation._proof_5 C E σ j)).hom.app (complexLine C σ M) =
        (Scheme.Modules.pullbackCongr
            (actualRRRestrictionPointEvaluation._proof_5 C E σ j)).hom.app (complexLine C σ N) ≫
          (Scheme.Modules.pullback q[j]).map
            ((Scheme.Modules.pullback (complexFibreι C σ)).map a) :=
      (Scheme.Modules.pullbackCongr _).hom.naturality _
    unfold actualRRRestrictionPointComparison
    rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Iso.app_hom, Iso.app_hom,
      ← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  unfold actualRRRestrictionPointMap
  rw [actualRRRestrictionComplexSheafMap_ambient, hn, Iso.inv_hom_id_assoc]

private theorem actualRRRestrictionPointEvaluation_comparison
    (N : C.X.Modules) (j : J) (x : HR φσ Qσ[N] 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ N j x =
      (actualRRRestrictionPointComparison C E σ N j).hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction r[j]).unit.app T[N]).app ⊤
          ((actualMapSections% arithmeticComplexQuotientH0Sections) C σ E N x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold actualRRRestrictionPointEvaluation actualRRRestrictionPointComparison
  rfl

private theorem actualRRModuleSpecΓ_map_apply {F G : (Spec (CommRingCat.of ℂ)).Modules}
    (g : F ⟶ G) (y : Γ(F, ⊤)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map g).hom y = g.app ⊤ y := rfl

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
  rw [actualRRRestrictionPointEvaluation_comparison, actualRRRestrictionPointEvaluation_comparison,
    actualRRRestrictionComplexH0Map_sections, ← pullbackUnit_naturality]
  unfold actualRRRestrictionPointMap
  rw [actualRRModuleSpecΓ_map_apply, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, actualRRModulesIso_hom_inv_app]
  rfl

/-- The requested scalar-extension/evaluation square for an arbitrary actual
E-map, in the canonical arithmetic H0 carriers and original complex fibres. -/
theorem actualRRRestrictionCanonicalPoint_natural
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (a : R[N] ⟶ R[M]) (j : J)
    :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (x : ℂ ⊗[K] (K ⊗[𝓞 K] HR φ R[N] 0)),
    actualRRRestrictionPointEvaluation C E σ M j
      (originalSupportedCanonicalPointScalarExtension C E M hM σ
        (((cohomologyLinearMap φ a 0).baseChange K).baseChange ℂ x)) =
    actualRRRestrictionPointMap C E σ N M a j
      (actualRRRestrictionPointEvaluation C E σ N j
        (originalSupportedCanonicalPointScalarExtension C E N hN σ x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  rw [← actualRRRestrictionCanonicalScalarExtension_natural C E σ N M hN hM a x]
  exact actualRRRestrictionPointEvaluation_natural C E σ N M a j _
/-- Ambient specialization requested for actual arithmetic isomorphism
transport. Apply this to e.hom; no alternative point-map identification is
left for the caller to supply. -/
theorem actualRRRestrictionCanonicalPoint_ambient
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (a : N ⟶ M) (j : J)
    :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (x : ℂ ⊗[K] (K ⊗[𝓞 K] HR φ R[N] 0)),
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
  intro x
  rw [actualRRRestrictionCanonicalPoint_natural C E σ N M hN hM _ j x,
    actualRRRestrictionPointMap_ambient]
  rfl

end OriginalPoints
end ArithCoh.Faltings.RiemannRochConstruction
