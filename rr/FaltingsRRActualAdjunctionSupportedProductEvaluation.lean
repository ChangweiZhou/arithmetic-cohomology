import FaltingsRRActualAdjunctionSupportedProduct
import FaltingsRRActualResiduePairingMatrix
import FaltingsRRActualRestrictionMapNaturality
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates
import RequestProject.SerreLambda.ExtPullbackUnitIsoCoherence
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-! SOURCE ONLY / UNCOMPILED.
The component formula for the already defined ORIGINAL supported product.
Its definition remains genuine O_{E_C}-multiplication on support sections.
The proof uses the original adjunction unit and the two original unit maps;
it does not define multiplication through point evaluation, replace the unit
frame, or assume a trace, metric, scalar, or pairing compatibility equation.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.TwistGeneration
open scoped Classical
local macro "productEvalSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
local macro "productEvalLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

section OriginalSupport
variable (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "i" => arithmeticComplexSupportInclusion C₀ σ E
local notation "jσ" => complexFibreι C₀ σ
local notation "Dσ" => arithmeticComplexSupport C₀ σ E
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "BU" => HR φ (restrictQuot i (complexLine C₀ σ O)) 0
local notation "RW" => HR φ (restrictQuot i (complexLine C₀ σ SI)) 0
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)

/-- Read the SAME support scalar in the SAME two-pullback unit coordinate.
The primed unit maps in supported multiplication and the unprimed unit maps
in the Green datum are the identical canonical pullbackObjUnitToUnit maps. -/
theorem originalAdjunctionSupportScalarSection_point (x : BU) (j : J) :
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ x j =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((actualRRRestrictionSupportPoint C₀ E σ j).appTop
          (originalAdjunctionSupportScalarSection C E σ x)) := by
  let r := actualRRRestrictionSupportPoint C₀ E σ j
  let q := (primeHorizontalOriginalPoint C₀ E σ j).val
  let M := complexLine C₀ σ O
  let T := (Scheme.Modules.pullback i).obj M
  let U : T ≅ SheafOfModules.unit (Dσ).ringCatSheaf :=
    (Scheme.Modules.pullback i).mapIso (pullbackUnitIso jσ) ≪≫ pullbackUnitIso i
  let s : Γ(T, ⊤) := (productEvalSections%) C₀ σ E O x
  have hr : r ≫ i = q := by
    simpa only [r, q, actualRRRestrictionSupportPoint, Category.assoc] using
      primeHorizontalActualSupport_component C₀ E σ j
  let F := Scheme.Modules.pullbackComp r i ≪≫ Scheme.Modules.pullbackCongr hr
  let e := actualRRRestrictionPointComparison C₀ E σ O j
  have hn := F.hom.naturality (pullbackUnitIso jσ).hom
  change (Scheme.Modules.pullback r).map
      ((Scheme.Modules.pullback i).map (pullbackUnitIso jσ).hom) ≫
        F.hom.app (SheafOfModules.unit (complexFibre C₀ σ).ringCatSheaf) =
    e.hom ≫ (Scheme.Modules.pullback q).map (pullbackUnitIso jσ).hom at hn
  have hu : F.hom.app (SheafOfModules.unit (complexFibre C₀ σ).ringCatSheaf) ≫
      (pullbackUnitIso q).hom =
      (Scheme.Modules.pullback r).map (pullbackUnitIso i).hom ≫
        (pullbackUnitIso r).hom := by
    dsimp only [F, Iso.trans_hom, NatTrans.comp_app]
    rw [Category.assoc, pullbackUnitIso_congr hr, pullbackUnitIso_comp r i]
  have he : e.hom ≫ (Scheme.Modules.pullback q).map (pullbackUnitIso jσ).hom ≫
      (pullbackUnitIso q).hom =
    (Scheme.Modules.pullback r).map U.hom ≫ (pullbackUnitIso r).hom := by
    calc
      _ = ((Scheme.Modules.pullback r).map
          ((Scheme.Modules.pullback i).map (pullbackUnitIso jσ).hom) ≫
            F.hom.app (SheafOfModules.unit (complexFibre C₀ σ).ringCatSheaf)) ≫
              (pullbackUnitIso q).hom := by
        rw [← Category.assoc]
        exact congrArg (fun f => f ≫ (pullbackUnitIso q).hom) hn.symm
      _ = (Scheme.Modules.pullback r).map
          ((Scheme.Modules.pullback i).map (pullbackUnitIso jσ).hom) ≫
            ((Scheme.Modules.pullback r).map (pullbackUnitIso i).hom ≫
              (pullbackUnitIso r).hom) := by rw [Category.assoc, hu]
      _ = _ := by
        simp only [U, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
          Category.assoc]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction r).unit.app T
  change geometricComplexUnitFibreIso.hom
      ((e.hom ≫ (Scheme.Modules.pullback q).map (pullbackUnitIso jσ).hom ≫
          (pullbackUnitIso q).hom).app ⊤ (η.app ⊤ s)) = _
  rw [he]
  change geometricComplexUnitFibreIso.hom
      ((pullbackUnitIso r).hom.app ⊤
        (((Scheme.Modules.pullback r).map U.hom).app ⊤ (η.app ⊤ s))) = _
  rw [pullbackMap_unit_top r U.hom s, pullbackUnitIso_unit_top r (U.hom.app ⊤ s),
    geometricComplexUnitFibreIso_hom_apply]
  rfl

/-- The original support-section multiplication evaluated in the original
coefficient fibre. Its scalar is the already fixed unit metric coordinate,
not an independently selected scalar and not a product defined by evaluation. -/
theorem originalAdjunctionSupportedProduct_point (v : RW) (x : BU) (j : J) :
    actualRRRestrictionPointEvaluation C₀ E σ SI j
      (originalAdjunctionSupportedProduct C E σ v x) =
    (actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ x j) •
      actualRRRestrictionPointEvaluation C₀ E σ SI j v := by
  let r := actualRRRestrictionSupportPoint C₀ E σ j
  let M := complexLine C₀ σ SI
  let T := (Scheme.Modules.pullback i).obj M
  let e := actualRRRestrictionPointComparison C₀ E σ SI j
  let η := (Scheme.Modules.pullbackPushforwardAdjunction r).unit.app T
  let s : Γ(T, ⊤) := (productEvalSections%) C₀ σ E SI v
  let a := originalAdjunctionSupportScalarSection C E σ x
  let z := actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ x j
  have hs : (productEvalSections%) C₀ σ E SI
      (originalAdjunctionSupportedProduct C E σ v x) = a • s :=
    ((productEvalSections%) C₀ σ E SI).apply_symm_apply (a • s)
  have hz : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z = r.appTop a := by
    dsimp only [z]
    rw [originalAdjunctionSupportScalarSection_point C E σ x j]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom_inv_id (r.appTop a)
  change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e).hom
      (η.app ⊤ ((productEvalSections%) C₀ σ E SI
        (originalAdjunctionSupportedProduct C E σ v x))) =
    z • ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e).hom (η.app ⊤ s)
  rw [hs, Scheme.Modules.Hom.app_smul]
  change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e).hom
      ((r.appTop a) • η.app ⊤ s) =
    z • ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e).hom (η.app ⊤ s)
  rw [← hz]
  exact map_smul ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e).hom z
    (η.app ⊤ s)

end OriginalSupport

section CanonicalResidue
variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (productEvalLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (productEvalLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (productEvalLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (productEvalLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (productEvalLines% actualRRPrimeClosure_isIntegral) C₀ p
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "i" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "BU" => HR φ
  (restrictQuot i (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf))) 0
local notation "RW" => HR φ (restrictQuot i (complexLine C₀ w.embedding SI)) 0
local notation "rE" => actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "uE" => actualRRRestrictionUnitMetricEvaluationEquiv C₀ E w.embedding

/-- The terminal component formula for the genuine supported product in the
SAME dfG/fG residue coefficient and SAME original unit coordinate. -/
theorem actualRRCanonicalResidueEvaluation_product (r : RW) (x : BU) (j : J) :
    rE (originalAdjunctionSupportedProduct C E w.embedding r x) j =
      uE x j * rE r j := by
  rw [actualRRCanonicalResidueEvaluationEquiv_apply,
    originalAdjunctionSupportedProduct_point C E w.embedding r x j]
  rw [map_smul, smul_eq_mul]
  rfl

end CanonicalResidue
end ArithCoh.Faltings.RiemannRochConstruction
