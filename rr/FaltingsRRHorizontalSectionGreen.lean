import FaltingsRROriginalPointUnitNormalization
import FaltingsRRHorizontalSectionMetricDeterminant
import FaltingsRROriginalPointFunctional
import FaltingsRRHorizontalTensorPointSquare
import FaltingsRRHorizontalSectionDeterminant
import FaltingsRRActualPositiveSectionZeroIdeal
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! SOURCE ONLY / UNCOMPILED. The canonical positive singleton section in the
SAME original Green fibre coordinates. The finite meeting, its full ring and
both original singleton unit factors are retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.TwistGeneration
open ArithCoh.Faltings.Calculus
open scoped Classical TensorProduct BigOperators
local macro "sectionGreenLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenZero%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPositiveSectionZeroIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenMetric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedAwayCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenAway%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticAwayGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenVertical%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenSingleton%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeSingletonSection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionGreenScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] coordinateAlgebra

private theorem originalFiniteRing_no_complex_point
    (B : Type) [CommRing B] [Finite B] (f : B →+* ℂ) : False := by
  letI := Fintype.ofFinite B
  have h := congrArg f (Nat.cast_card_eq_zero B)
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at h
  exact (Fintype.card_pos (α := B)).ne' h

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (sectionGreenLines% actualRRPrime) C
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf

/-- Distinct original horizontal prime supports are disjoint after the fixed
complex embedding. The proof uses the FULL finite meeting ring, so it does
not replace a thickening by its reduced support. -/
theorem actualRRDistinctHorizontalPrimePoints_ne
    (p q : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (hq : (C.f q.1).asIdeal = ⊥) (hpq : p ≠ q) (σ : K →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let E := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
    let F := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
    letI : IsIntegral E.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
    letI : IsIntegral F.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
    letI : Field (primeHorizontalGenericField C F) := primeHorizontalGenericField_field C F
    letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
    letI : FiniteDimensional K (primeHorizontalGenericField C F) := primeHorizontalGenericField_finite C F
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C F) := primeHorizontalGenericField_separable C F
    ∀ (a : primeHorizontalPointIndex K (primeHorizontalGenericField C E))
      (b : primeHorizontalPointIndex K (primeHorizontalGenericField C F)),
      primeHorizontalOriginalPoint C E σ a ≠ primeHorizontalOriginalPoint C F σ b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro E F
  letI : IsIntegral E.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
  letI : IsIntegral F.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : Field (primeHorizontalGenericField C F) := primeHorizontalGenericField_field C F
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : FiniteDimensional K (primeHorizontalGenericField C F) := primeHorizontalGenericField_finite C F
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C F) := primeHorizontalGenericField_separable C F
  intro a b hab
  let ea := actualRRRestrictionSupportPoint C E σ a ≫ arithmeticComplexSupportFirst C σ E
  let eb := actualRRRestrictionSupportPoint C F σ b ≫ arithmeticComplexSupportFirst C σ F
  have hp' : ea ≫ E.ι = (primeHorizontalOriginalPoint C E σ a).val ≫ complexFibreι C σ := by
    simp only [ea, Category.assoc, ← arithmeticComplexSupportInclusion_first]
    rw [← Category.assoc]
    congr 1
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      primeHorizontalActualSupport_component C E σ a
  have hq' : eb ≫ F.ι = (primeHorizontalOriginalPoint C F σ b).val ≫ complexFibreι C σ := by
    simp only [eb, Category.assoc, ← arithmeticComplexSupportInclusion_first]
    rw [← Category.assoc]
    congr 1
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      primeHorizontalActualSupport_component C F σ b
  let z : Spec (CommRingCat.of ℂ) ⟶ (sectionGreenMeeting% actualRRPrimeMeeting) C p q :=
    pullback.lift ea eb (hp'.trans ((congrArg
      (fun x : ComplexRationalPoint C σ => x.val ≫ complexFibreι C σ) hab).trans hq'.symm))
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  exact originalFiniteRing_no_complex_point
    Γ((sectionGreenMeeting% actualRRPrimeMeeting) C p q, ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp z.appTop.hom)


private theorem sectionGreen_freeOne_projection {X : Scheme.{0}}
    {F : X.Modules} {U : X.Opens}
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (e ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm).hom ≫
      freeSheafProjection U.toScheme.ringCatSheaf 1 0 = e.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have h : (freeOneIso U.toScheme.ringCatSheaf).inv ≫
      freeSheafProjection U.toScheme.ringCatSheaf 1 0 = 𝟙 _ := by
    simp [freeOneIso, freeSheafProjection, biproductIso]
    exact biproduct.ι_π_self _ _
  rw [h, Category.comp_id]

private theorem sectionGreen_presheaf_nat {Y : Scheme.{0}} {M N : Y.Modules} (φ : M ⟶ N)
    {V W : Y.Opens} (f : V ⟶ W) (x : Γ(M, W)) :
    N.presheaf.map f.op (φ.app W x) = φ.app V (M.presheaf.map f.op x) :=
  (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality f.op) x).symm

private theorem sectionGreen_unit_map_one {Y : Scheme.{0}} {V W : Y.Opens} (f : V ⟶ W) :
    (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf).presheaf.map f.op
      (1 : Γ(Y, W)) = (1 : Γ(Y, V)) :=
  map_one (Y.presheaf.map f.op).hom

private theorem sectionGreen_restrictUnit_one {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsOpenImmersion f] (O : X.Opens) :
    (Scheme.Modules.restrictUnitIso f).hom.app O (1 : Γ(Y, f ''ᵁ O)) = (1 : Γ(X, O)) :=
  map_one (f.appIso O).hom.hom

private theorem sectionGreen_lineCoordinates_unit {Y : Scheme.{0}} (F : Y.Modules)
    (eR : F ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (lineCoordinatesOfRestrictionIso
      ((Scheme.Modules.restrictFunctor (⊤ : Y.Opens).ι).mapIso eR ≪≫
        Scheme.Modules.restrictUnitIso (⊤ : Y.Opens).ι)).e ⊤ le_rfl
      (eR.inv.app ⊤ (1 : Γ(Y, ⊤))) = 1 := by
  change (moduleRankFrameOfRestrictionIso (((Scheme.Modules.restrictFunctor (⊤ : Y.Opens).ι).mapIso eR ≪≫
        Scheme.Modules.restrictUnitIso (⊤ : Y.Opens).ι) ≪≫ (freeOneIso _).symm)).e ⊤ le_rfl
      (eR.inv.app ⊤ (1 : Γ(Y, ⊤))) 0 = 1
  rw [moduleRankFrameOfRestrictionIso_coordinate, sectionGreen_freeOne_projection]
  erw [sectionGreen_presheaf_nat]
  rw [sectionGreen_unit_map_one]
  have hid : ∀ (V : Y.Opens) (y : Γ((show Y.Modules from SheafOfModules.unit Y.ringCatSheaf), V)),
      eR.hom.app V (eR.inv.app V y) = y := fun V y =>
    congrArg (fun (a : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ _) =>
      Scheme.Modules.Hom.app a V y) eR.inv_hom_id
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h2 : ∀ (O : (⊤ : Y.Opens).toScheme.Opens) (x : Γ(F, (⊤ : Y.Opens).ι ''ᵁ O)),
      Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor (⊤ : Y.Opens).ι).mapIso eR).hom O x =
        eR.hom.app ((⊤ : Y.Opens).ι ''ᵁ O) x := fun _ _ => rfl
  rw [h2]
  erw [hid]
  rw [sectionGreen_restrictUnit_one]
  exact map_one _

private theorem sectionGreen_unitFibre_comp {X Y : Scheme.{0}} (f : Y ⟶ X)
    (g : Spec (CommRingCat.of ℂ) ⟶ Y) (M : X.Modules)
    (a : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) g) :
    geometricComplexUnitFibreIso.hom
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback (g ≫ f)).map a ≫ (pullbackUnitIso (g ≫ f)).hom)
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          ((Scheme.Modules.pullbackComp g f).hom.app M) v)) =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a)) v) := by
  have h : (Scheme.Modules.pullbackComp g f).hom.app M ≫
      (Scheme.Modules.pullback (g ≫ f)).map a ≫ (pullbackUnitIso (g ≫ f)).hom =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a) ≫
        (Scheme.Modules.pullback g).map (pullbackUnitIso f).hom ≫ (pullbackUnitIso g).hom := by
    rw [← (Scheme.Modules.pullbackComp g f).hom.naturality_assoc,
      ArithCoh.Archimedean.originalPullbackUnitIso_comp]
    rfl
  have h2 := congrArg (fun φ => geometricComplexUnitFibreIso.hom
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map φ v)) h
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at h2
  exact h2

private theorem sectionGreen_awayCoordinate_generic {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M : X.Modules) (a : M ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) (qU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hqU : qU ≫ U.ι = q ≫ f) (c : ℂ) (hc : c ≠ 0)
    (hcoef : (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (qU.app ⊤ (originalPointFunctionalLocalCoefficient M a U e)) = c)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q) :
    ((((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullbackComp q f).app M)).toLinearEquiv.trans
        (geometricComplexPointFibreCoordinates M (q ≫ f) U qU hqU e)).trans
      (LinearEquiv.smulOfNeZero ℂ ℂ c hc)) v =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback q).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso q) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map a)) v) := by
  rw [← sectionGreen_unitFibre_comp, originalPointFunctional_coordinate M a (q ≫ f) U qU hqU e,
    hcoef]
  rfl

private theorem sectionGreen_chartEvaluation {Y T : Scheme.{0}} [IsAffine T] {R : CommRingCat.{0}}
    (s : Γ(T, ⊤) ⟶ R) (u : Spec R ⟶ Y) [IsOpenImmersion u] (W : (Spec R).affineOpens)
    (x : Spec (CommRingCat.of ℂ) ⟶ Y) (hxW : Set.range x ⊆ (u ''ᵁ W.1 : Set Y))
    (y : Spec (CommRingCat.of ℂ) ⟶ Spec R) (hy : y ≫ u = x) (t : Γ(T, ⊤)) :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      ((y ≫ Spec.map s ≫ T.isoSpec.inv).app ⊤ t) =
    cartierPointEquationEvaluation ⟨u ''ᵁ W.1, W.2.image_of_isOpenImmersion u⟩ x hxW
      ((u.appIso W.1).inv ((Spec R).presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso R).inv (s t)))) := by
  subst hy
  unfold cartierPointEquationEvaluation
  congr 1
  have hl := cartierPointLift_fac ⟨u ''ᵁ W.1, W.2.image_of_isOpenImmersion u⟩ (y ≫ u) hxW
  set ℓ := cartierPointLift ⟨u ''ᵁ W.1, W.2.image_of_isOpenImmersion u⟩ (y ≫ u) hxW
  have hT : T.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(T, ⊤)).inv := by
    have h1 : T.isoSpec.inv.appTop ≫ T.toSpecΓ.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv]
      rfl
    rw [Scheme.toSpecΓ_appTop] at h1
    exact (Iso.comp_hom_eq_id _).mp h1
  have H : (y ≫ Spec.map s ≫ T.isoSpec.inv).app ⊤ = s ≫ (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op ≫ (u.appIso W.1).inv ≫
        Y.presheaf.map (homOfLE ((u ''ᵁ W.1).ι_image_le ⊤)).op ≫
          ((u ''ᵁ W.1).ι.appIso ⊤).hom ≫ ℓ.app ⊤ := by
    change T.isoSpec.inv.appTop ≫ (Spec.map s).appTop ≫ y.appTop = _
    rw [hT, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    refine congrArg (s ≫ (Scheme.ΓSpecIso R).inv ≫ ·) ?_
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE_assoc, Scheme.Hom.app_eq_appLE ℓ,
      Scheme.Hom.appLE_comp_appLE]
    simp only [hl]
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc, Scheme.Hom.map_appLE,
      Scheme.Hom.map_appLE]
    exact (Scheme.Hom.appLE_eq_app y (U := ⊤)).symm
  rw [H]
  rfl

private theorem sectionGreen_unitEval_comp {Y : Scheme.{0}} (g : Spec (CommRingCat.of ℂ) ⟶ Y)
    {A B : Y.Modules} (a : A ≅ B) (b : B ≅ SheafOfModules.unit Y.ringCatSheaf)
    (y : GeometricComplexPointFibre A g) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso (a ≪≫ b) ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv y =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso b ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback g).map a.hom) y) := by
  change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso (a ≪≫ b) ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).hom y =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso b ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).hom
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback g).map a.hom) y)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, ConcreteCategory.comp_apply]

private theorem sectionGreen_unitEval_hom {Y : Scheme.{0}} (g : Spec (CommRingCat.of ℂ) ⟶ Y)
    {A B : Y.Modules} (c : A ≅ SheafOfModules.unit Y.ringCatSheaf) (a : A ⟶ B)
    (b : B ≅ SheafOfModules.unit Y.ringCatSheaf) (h : c.hom = a ≫ b.hom)
    (y : GeometricComplexPointFibre A g) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso c ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv y =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso b ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv.toLinearMap.comp
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback g).map a)).hom y := by
  change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso c ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).hom y =
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback g).mapIso b ≪≫ pullbackUnitIso g) ≪≫
        geometricComplexUnitFibreIso).hom
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback g).map a) y)
  simp only [Iso.trans_hom, Functor.mapIso_hom, h, Functor.map_comp, ConcreteCategory.comp_apply]

section CanonicalContraction
variable (q : ((sectionGreenLines% actualRRPrime) C))
local notation "Iq" => (sectionGreenLines% actualRRPrimeNegative) C q
local notation "Pq" => (sectionGreenLines% actualRRPrimePositive) C hregular hdim q
local notation "hIq" => (sectionGreenLines% actualRRPrimeNegative_locallyRankOne)
  C hregular hdim q
local notation "iq" => (sectionGreenLines% actualRRPrimeImmersion) C q
local notation "sq" => (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection)
  C hregular hdim q
local notation "word" => (sectionGreenZero% positiveZeroWordIso) C hregular hdim q
local notation "eval" => (sectionGreenLines% actualRRPrimeNegativePositiveIso)
  C hregular hdim q
local notation "cI" => commonFrames Iq Iq hIq hIq
local notation "cancelU" => (sectionGreenCancel% actualRRPositiveCancellationCover)
  C hregular hdim q One (locallyRankOne_unit C.X)

/-- Contraction against the original positive singleton section is exactly
its original ideal inclusion, after removing the two specified right units.
This is a map equation, with no freely supplied pointwise normalization. -/
theorem actualRRPrimeSingletonCanonicalSection_contraction :
    (sheafTensorRightUnitIso Iq).inv ≫
      sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom) ≫ (eval).hom =
        immersionIdealInclusion iq := by
  have hsq : sq = (sectionGreenSingleton% actualRRPrimeSingletonCanonicalSection)
      C hregular hdim q := rfl
  let V : C.X → C.X.Opens := fun t => (cI).U t ⊓ cancelU t
  have hV : (⨆ t, V t) = ⊤ := by
    apply top_unique
    intro t _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, (cI).mem t,
      (commonFrames Iq Pq hIq
        ((sectionGreenLines% actualRRPrimePositive_locallyRankOne)
          C hregular hdim q)).mem t,
      (localFrames_of_locallyRankOne One (locallyRankOne_unit C.X) t).choose_spec.1⟩
  have hlocal (t : C.X) (W : C.X.Opens) (hW : W ≤ V t) (z : Γ(Iq, W)) :
      Scheme.Modules.Hom.app ((sheafTensorRightUnitIso Iq).inv ≫
        sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom) ≫ (eval).hom) W z =
          Scheme.Modules.Hom.app (immersionIdealInclusion iq) W z := by
    have hWt : W ≤ (cI).U t := hW.trans inf_le_left
    have hWc : W ≤ cancelU t := hW.trans inf_le_right
    have hinv : Scheme.Modules.Hom.app (sheafTensorRightUnitIso Iq).inv W z =
        sheafTensorSection Iq One W (z ⊗ₜ[Γ(C.X, W)] (1 : Γ(C.X, W))) := by
      apply (ConcreteCategory.bijective_of_isIso
        (Scheme.Modules.Hom.app (sheafTensorRightUnitIso Iq).hom W)).1
      rw [(sectionGreenZero% positiveZeroRightUnit_tmul), one_smul]
      exact congrArg (fun a => Scheme.Modules.Hom.app a W z) (sheafTensorRightUnitIso Iq).inv_hom_id
    change Scheme.Modules.Hom.app (eval).hom W
      (Scheme.Modules.Hom.app (sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom)) W
        (Scheme.Modules.Hom.app (sheafTensorRightUnitIso Iq).inv W z)) = _
    rw [hinv, sheafTensorSection_map]
    change Scheme.Modules.Hom.app (eval).hom W (sheafTensorSection Iq Pq W
      (z ⊗ₜ[Γ(C.X, W)] Scheme.Modules.Hom.app (word).hom W
        (Scheme.Modules.Hom.app (sq) W (1 : Γ(C.X, W))))) = _
    rw [hsq, (sectionGreenInverse% actualRRPrimeNegativePositiveIso_section_coordinates)
      C hregular hdim q t W hWt,
      (sectionGreenZero% positiveZeroWord_coordinate)
        C hregular hdim q t t W hWt hWc]
    have hz : z = (((cI).B t).e W hWt z) • (((cI).B t).e W hWt).symm 1 := by
      apply (((cI).B t).e W hWt).injective
      simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    conv_rhs => rw [hz, Scheme.Modules.Hom.app_smul]
    rfl
  apply Scheme.Modules.hom_ext
  intro W
  ext z
  refine TopCat.Sheaf.eq_of_locally_eq'
    ⟨(show C.X.Modules from One).presheaf, (show C.X.Modules from One).isSheaf⟩
    (fun t => W ⊓ V t) W (fun _ => homOfLE inf_le_left)
    (ArithCoh.Geom.chartMap_cover V hV W) _ _ (fun t => ?_)
  rw [moduleHom_res, moduleHom_res]
  exact hlocal t (W ⊓ V t) inf_le_right _
end CanonicalContraction


section OriginalIdealFunctional
variable (q : ((sectionGreenLines% actualRRPrime) C)) (σ : K →+* ℂ) (x : ComplexRationalPoint C σ)
local notation "Iq" => (sectionGreenLines% actualRRPrimeNegative) C q
local notation "iq" => (sectionGreenLines% actualRRPrimeImmersion) C q
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local instance : IsClosedImmersion iq := (sectionGreenLines% actualRRPrimeImmersion_isClosedImmersion) C q
/-- The literal fibre functional of the original ideal inclusion. -/
def actualRRPrimeIdealPointFunctional :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    GeometricComplexPointFibre ((PB).obj Iq) x.val →ₗ[ℂ] ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
    ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ x)).toLinearMap.comp
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback x.val).map ((PB).map (immersionIdealInclusion iq)))).hom

variable (U : C.X.Opens) (hU : IsAffineOpen U)
  (e : ((sectionGreenLines% actualRRPrimeNegative) C q).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The retained native ideal basis was obtained from THIS arithmetic frame.
Its scalar is therefore the literal inclusion of the original frame vector. -/
private theorem actualRRPrimeNativeFrame_coefficient :
    originalPointFunctionalLocalCoefficient Iq (immersionIdealInclusion iq) U e =
      ((sectionGreenGenerator% actualRRHorizontalAffine_originalNativeBasis)
        C q U e ()).val := by
  rw [originalPointFunctionalLocalCoefficient_restrict]
  let eR := (sectionGreenGenerator% actualRRHorizontalAffine_originalRestrictedFrame) C q U e
  let eT := (Scheme.Modules.restrictFunctor (⊤ : U.toScheme.Opens).ι).mapIso eR ≪≫
    Scheme.Modules.restrictUnitIso (⊤ : U.toScheme.Opens).ι
  let c := (lineCoordinatesOfRestrictionIso eT).e ⊤ le_rfl
  have hc : c (eR.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))) = 1 :=
    sectionGreen_lineCoordinates_unit _ eR
  have hci : c.symm 1 = eR.inv.app ⊤ (1 : Γ(U.toScheme, ⊤)) := by
    apply c.injective
    rw [c.apply_symm_apply, hc]
  have hR : eR.inv ≫ immersionIdealInclusion (iq ∣_ U) =
      e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (immersionIdealInclusion iq) ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom := by
    dsimp only [eR]
    run_tac do
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalAffine_originalRestrictedFrame)
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
    rw [ArithCoh.Archimedean.ThetaFamily.originalClosedIdealIso_inv_inclusion,
      ArithCoh.Archimedean.ThetaFamily.originalOpenCartesianIdealIso_inclusion]
    simp only [Functor.mapIso_hom]
    rw [← CategoryTheory.Functor.map_comp_assoc,
      ArithCoh.Archimedean.ThetaFamily.originalClosedIdealIso_inclusion]
  rw [← hR]
  run_tac do
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalAffine_originalNativeBasis)
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
  simp only [originalImmersionIdeal_nativeBasisOfLineFrame, Basis.map_apply,
    Basis.singleton_apply, LinearEquiv.trans_apply]
  change (immersionIdealInclusion (iq ∣_ U)).app ⊤ (eR.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))) =
    ((immersionIdealSectionsIso (iq ∣_ U) ⊤).hom (c.symm 1)).val
  rw [hci]
  have hnative := ConcreteCategory.congr_hom
    (immersionIdealSectionsIso_inv_inclusion (iq ∣_ U) ⊤)
    ((immersionIdealSectionsIso (iq ∣_ U) ⊤).hom (eR.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))))
  rw [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] at hnative
  exact hnative

variable (hq : (C.f q.1).asIdeal = ⊥)
local notation "Eq" => (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
local instance : IsIntegral (Eq).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
local instance : IsAffine U.toScheme := hU
local instance : Algebra (𝓞 K) Γ(U.toScheme, ⊤) := (U.ι ≫ C.f).sectionsAlgebra ⊤
local instance : Field (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_field C Eq
local instance : FiniteDimensional K (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_finite C Eq
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_separable C Eq
local notation "S" => Γ(U.toScheme, ⊤)
local notation "u" => (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion u := (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The selected off-support scalar is the ORIGINAL ideal inclusion on the
actual fibre. This is the data-level normalization needed by the inverse
coordinate; no Green value occurs in this equality. -/
private theorem actualRRPrimeAwayCoordinate_inclusion :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsIntegral (Eq).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Field (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_field C Eq
    letI : FiniteDimensional K (primeHorizontalGenericField C Eq) :=
      primeHorizontalGenericField_finite C Eq
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C Eq) :=
      primeHorizontalGenericField_separable C Eq
    letI : IsAffine U.toScheme := hU
    letI : IsOpenImmersion u :=
      (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
    ∀ (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
      (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C Eq),
        (primeHorizontalOriginalPoint C Eq σ b).val default ∉ (u ''ᵁ W.1))
      (hxW : Set.range x.val ⊆ (u ''ᵁ W.1 : Set (complexFibre C σ)))
      (v : GeometricComplexPointFibre ((PB).obj Iq) x.val),
    (sectionGreenSelected% actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart)
      C hregular hdim q hq σ U hU e x W hAway hxW v =
        actualRRPrimeIdealPointFunctional C q σ x v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsIntegral (Eq).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
  letI : Field (primeHorizontalGenericField C Eq) := primeHorizontalGenericField_field C Eq
  letI : FiniteDimensional K (primeHorizontalGenericField C Eq) :=
    primeHorizontalGenericField_finite C Eq
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C Eq) :=
    primeHorizontalGenericField_separable C Eq
  letI : IsAffine U.toScheme := hU
  letI : IsOpenImmersion u :=
    (sectionGreenChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
  intro W hAway hxW v
  run_tac do
    let rr := `ArithCoh.Faltings.RiemannRochConstruction
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore
      `FaltingsRRActualHorizontalSelectedAwayCoordinate
      (rr ++ `actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart))
    let id1 := Lean.mkIdent (Lean.mkPrivateNameCore
      `FaltingsRRActualHorizontalArithmeticAwayGreen
      (rr ++ `actualRRHorizontalAffine_originalArithmeticPointCoordinatesAt))
    let id2 := Lean.mkIdent (Lean.mkPrivateNameCore
      `FaltingsRRActualHorizontalArithmeticGreenFibre
      (rr ++ `actualRRArithmeticFibreCoordinate_receiver))
    let id3 := Lean.mkIdent (Lean.mkPrivateNameCore
      `FaltingsRRActualFiniteSignedPointGreenNorm (rr ++ `actualRRUnitPointGreenDatum))
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      dsimp only [$id0:ident, $id1:ident, $id2:ident, actualRRPrimeIdealPointFunctional, $id3:ident]))
  refine (sectionGreen_awayCoordinate_generic _ _ _ _ _ _ _ _ _ _ ?_ v).trans rfl
  rw [actualRRPrimeNativeFrame_coefficient (C := C) (q := q) (U := U) (e := e)]
  exact sectionGreen_chartEvaluation _ _ W x.val hxW _ (IsOpenImmersion.lift_fac _ _ _) _
end OriginalIdealFunctional


section CanonicalPositivePoint
variable (q : ((sectionGreenLines% actualRRPrime) C)) (σ : K →+* ℂ) (x : ComplexRationalPoint C σ)
local notation "Iq" => (sectionGreenLines% actualRRPrimeNegative) C q
local notation "Pq" => (sectionGreenLines% actualRRPrimePositive) C hregular hdim q
local notation "hIq" => (sectionGreenLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q
local notation "hPq" => (sectionGreenLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q
local notation "sq" => (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q
local notation "word" => (sectionGreenZero% positiveZeroWordIso) C hregular hdim q
local notation "eval" => (sectionGreenLines% actualRRPrimeNegativePositiveIso) C hregular hdim q
local notation "F" => Scheme.Modules.pullback (complexFibreι C σ) ⋙
  Scheme.Modules.pullback x.val ⋙ moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "eU" => ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
  ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ x))

/-- The coordinate forced by the ORIGINAL inverse pairing sends the actual
canonical positive section to one, when the negative coordinate is its
literal ideal inclusion. The displayed premise is discharged below from
the already selected arithmetic chart, never exposed by the degree theorem. -/
private theorem actualRRPrimePositiveSection_coordinate
    (eI : GeometricComplexPointFibre (complexLine C σ Iq) x.val ≃ₗ[ℂ] ℂ)
    (hI : ∀ v, eI v = actualRRPrimeIdealPointFunctional C q σ x v) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (sectionGreenTensor% actualRRPrimePositivePointCoordinates) C σ x hregular hdim q eI
      ((F).map (sq ≫ (word).hom) ((eU).symm 1)) = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eP := Classical.choice (ArithCoh.Archimedean.ComplexPointInsertion.geometricFibre_nonempty_linearEquiv ((Scheme.Modules.pullback (complexFibreι C σ)).obj Pq)
    (pullback_locallyRankOne (complexFibreι C σ) Pq hPq) x.val)
  let T := (sectionGreenTensor% actualRRArithmeticTensorFibreEquiv) C σ x Iq Pq hIq hPq eI eP
  let T₀ := (sectionGreenTensor% actualRRArithmeticTensorFibreEquiv) C σ x Iq One hIq
    (locallyRankOne_unit C.X) eI eU
  let v := (F).map (sheafTensorRightUnitIso Iq).inv (eI.symm 1)
  have hv : T₀ v = eI.symm 1 ⊗ₜ[ℂ] (eU).symm 1 := by
    apply ((TensorProduct.congr eI eU).trans (TensorProduct.lid ℂ ℂ)).injective
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]
    simp only [T₀]
    run_tac do
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRArithmeticTensorFibreEquiv)
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    rw [LinearEquiv.trans_apply]
    change ((TensorProduct.congr eI eU).trans (TensorProduct.lid ℂ ℂ))
      (((TensorProduct.congr eI eU).trans (TensorProduct.lid ℂ ℂ)).symm _) = 1
    rw [LinearEquiv.apply_symm_apply]
    run_tac do
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRUnitPointGreenDatum)
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    rw [actualRRLiteralTensorPointCoordinates_rightUnit]
    exact (congrArg eI (Iso.inv_hom_id_apply ((F).mapIso (sheafTensorRightUnitIso Iq))
      (eI.symm 1))).trans (eI.apply_symm_apply 1)
  have hn := actualRRArithmeticTensorFibre_natural C σ x Iq One Iq Pq hIq
    (locallyRankOne_unit C.X) hIq hPq eI eU eI eP (𝟙 Iq) (sq ≫ (word).hom) v
  change T ((F).map (sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom)) v) =
    TensorProduct.map ((F).map (𝟙 Iq)).hom ((F).map (sq ≫ (word).hom)).hom (T₀ v) at hn
  rw [hv, TensorProduct.map_tmul, CategoryTheory.Functor.map_id, ModuleCat.id_apply] at hn
  have hc := congrArg (fun a => eU ((F).map a (eI.symm 1)))
    (actualRRPrimeSingletonCanonicalSection_contraction C hregular hdim q)
  have hc' : eU ((F).map (eval).hom
      ((F).map (sheafTensorMap (𝟙 Iq) (sq ≫ (word).hom)) v)) = 1 := by
    have hvalue : eU ((F).map (immersionIdealInclusion
        ((sectionGreenLines% actualRRPrimeImmersion) C q)) (eI.symm 1)) = 1 := by
      change actualRRPrimeIdealPointFunctional C q σ x (eI.symm 1) = 1
      rw [← hI, LinearEquiv.apply_symm_apply]
    dsimp only at hc
    have hc2 := hc.trans hvalue
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply, v] using hc2
  run_tac do
    let rr := `ArithCoh.Faltings.RiemannRochConstruction
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
      (rr ++ `actualRRPrimePositivePointCoordinates))
    let id1 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
      (rr ++ `actualRRPrimePointEvaluation))
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident, $id1:ident]))
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply]
  have key := (LinearEquiv.symm_apply_eq T).mpr hn.symm
  erw [key]
  refine Eq.trans ?_ hc'
  run_tac do
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRUnitPointGreenDatum)
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
  exact sectionGreen_unitEval_comp _ _ _ _
end CanonicalPositivePoint

section ActualHorizontalSection
variable (p q : ((sectionGreenLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q) (σ : K →+* ℂ)
local notation "E" => (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "x[" j "]" => primeHorizontalOriginalPoint C E σ j
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "dI[" j "]" => (sectionGreenMetric% actualRRPrimeNegativePointGreenDatum)
  C hregular hdim σ hSmooth P A hConnected q x[j]
local notation "Dq" => finitePrime Prime (InfinitePlace K) q
local notation "dN[" j "]" => (sectionGreenMetric% actualRRFiniteSheafListPointGreenDatum)
  C hregular hdim σ hSmooth P A hConnected Dq.1 Dq.1.support.toList x[j]

include hpq in
private theorem actualRRHorizontalSection_negativeCoordinate (j : J)
    (v : GeometricComplexPointFibre (complexLine C σ
      ((sectionGreenLines% actualRRPrimeNegative) C q)) x[j].val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (sectionGreenMetric% ActualRRPointGreenDatum.coordinate) (dI[j]) v = actualRRPrimeIdealPointFunctional C q σ x[j] v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  by_cases hq : (C.f q.1).asIdeal = ⊥
  · let Q := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
    letI : IsIntegral Q.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Field (primeHorizontalGenericField C Q) := primeHorizontalGenericField_field C Q
    letI : FiniteDimensional K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_finite C Q
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_separable C Q
    have hAway (b : primeHorizontalPointIndex K (primeHorizontalGenericField C Q)) :
        primeHorizontalOriginalPoint C Q σ b ≠ x[j] :=
      (actualRRDistinctHorizontalPrimePoints_ne C hregular hdim p q hp hq hpq σ j b).symm
    have hnone : ¬ ∃ k : Fin (primeHorizontalOrderedPoints C Q σ).length,
        (primeHorizontalOrderedPoints C Q σ)[k] = x[j] := by
      rintro ⟨k, hk⟩
      obtain ⟨b, hb⟩ := List.mem_ofFn.mp (List.get_mem (primeHorizontalOrderedPoints C Q σ) k)
      exact hAway _ (hb.trans hk)
    run_tac do
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeNegativePointGreenDatum)
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    rw [dif_pos hq]
    run_tac do
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalNegativePointGreenDatum)
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    split
    · rename_i h
      exact absurd h (by rintro ⟨k, hk⟩; exact hnone ⟨k, hk⟩)
    · run_tac do
        let id0 := Lean.mkIdent (Lean.mkPrivateNameCore
          `FaltingsRRActualHorizontalSelectedAwayCoordinate
          `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalOriginalPrimeAwayCoordinates)
        Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
      apply actualRRPrimeAwayCoordinate_inclusion
  · run_tac do
      let rr := `ArithCoh.Faltings.RiemannRochConstruction
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        (rr ++ `actualRRPrimeNegativePointGreenDatum))
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    rw [dif_neg hq]
    run_tac do
      let rr := `ArithCoh.Faltings.RiemannRochConstruction
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        (rr ++ `actualRRVerticalNegativePointGreenDatum))
      let id1 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        (rr ++ `actualRRUnitPointGreenDatum))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        dsimp only [$id0:ident, $id1:ident, actualRRPrimeIdealPointFunctional]))
    refine sectionGreen_unitEval_hom _ _ _ _ ?_ v
    rfl

/-- Generic singleton-coefficient step: for the coefficient `z = 1` the
literal integer prime datum is the positive datum tensored with the unit,
and the singleton transport `eqToHom` is the identity. -/
private theorem sectionGreen_singletonCoefficient (pt : ComplexRationalPoint C σ)
    (z : ℤ) (hz : z = 1)
    (s' : One ⟶ sheafTensor (sheafTensor
      ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One) One)
    (h : sheafTensor (sheafTensor
      ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One) One =
      sheafTensor ((sectionGreenLines% actualRRIntegerPrimeSheaf) C hregular hdim q z) One)
    (v : GeometricComplexPointFibre (complexLine C σ One) pt.val) :
    (sectionGreenScalar% actualRRLiteralTensorPointCoordinates_receiver)
      (complexFibreι C σ) pt.val
      ((sectionGreenLines% actualRRIntegerPrimeSheaf) C hregular hdim q z) One
      ((sectionGreenLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim q z)
      (locallyRankOne_unit C.X)
      ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
        ((sectionGreenMetric% actualRRIntegerPrimePointGreenDatum)
          C hregular hdim σ hSmooth P A hConnected q z pt))
      ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
        ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ pt))
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback pt.val).map
          ((Scheme.Modules.pullback (complexFibreι C σ)).map (s' ≫ eqToHom h)))).hom v) =
    (sectionGreenScalar% actualRRLiteralTensorPointCoordinates_receiver)
      (complexFibreι C σ) pt.val
      (sheafTensor ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One) One
      (sheafTensor_locallyRankOne _ _
        ((sectionGreenLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)
        (locallyRankOne_unit C.X))
      (locallyRankOne_unit C.X)
      ((sectionGreenScalar% actualRRLiteralTensorPointCoordinates_receiver)
        (complexFibreι C σ) pt.val
        ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One
        ((sectionGreenLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)
        (locallyRankOne_unit C.X)
        ((sectionGreenTensor% actualRRPrimePositivePointCoordinates) C σ pt hregular hdim q
          ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
            ((sectionGreenMetric% actualRRPrimeNegativePointGreenDatum)
              C hregular hdim σ hSmooth P A hConnected q pt)))
        ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
          ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ pt)))
      ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
        ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ pt))
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback pt.val).map
          ((Scheme.Modules.pullback (complexFibreι C σ)).map s'))).hom v) := by
  subst hz
  rw [show eqToHom h = 𝟙 _ from rfl, Category.comp_id]
  rfl

/-- Generic singleton-list step: a list equal to `[q]` with coefficient one. -/
private theorem sectionGreen_singletonList (pt : ComplexRationalPoint C σ)
    (d : Prime →₀ ℤ) (ps : List Prime) (hps : ps = [q]) (hd : d q = 1)
    (s : One ⟶ (sectionGreenLines% actualRRFiniteSheafList) C hregular hdim d ps)
    (s' : One ⟶ sheafTensor (sheafTensor
      ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One) One)
    (hs : ∃ h, s = s' ≫ eqToHom h)
    (v : GeometricComplexPointFibre (complexLine C σ One) pt.val) :
    (sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
      ((sectionGreenMetric% actualRRFiniteSheafListPointGreenDatum)
        C hregular hdim σ hSmooth P A hConnected d ps pt)
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback pt.val).map
          ((Scheme.Modules.pullback (complexFibreι C σ)).map s))).hom v) =
    (sectionGreenScalar% actualRRLiteralTensorPointCoordinates_receiver)
      (complexFibreι C σ) pt.val
      (sheafTensor ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One) One
      (sheafTensor_locallyRankOne _ _
        ((sectionGreenLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)
        (locallyRankOne_unit C.X))
      (locallyRankOne_unit C.X)
      ((sectionGreenScalar% actualRRLiteralTensorPointCoordinates_receiver)
        (complexFibreι C σ) pt.val
        ((sectionGreenLines% actualRRPrimePositive) C hregular hdim q) One
        ((sectionGreenLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)
        (locallyRankOne_unit C.X)
        ((sectionGreenTensor% actualRRPrimePositivePointCoordinates) C σ pt hregular hdim q
          ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
            ((sectionGreenMetric% actualRRPrimeNegativePointGreenDatum)
              C hregular hdim σ hSmooth P A hConnected q pt)))
        ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
          ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ pt)))
      ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate)
        ((sectionGreenMetric% actualRRUnitPointGreenDatum) C σ pt))
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback pt.val).map
          ((Scheme.Modules.pullback (complexFibreι C σ)).map s'))).hom v) := by
  subst hps
  obtain ⟨h, rfl⟩ := hs
  exact sectionGreen_singletonCoefficient C hregular hdim q σ hSmooth P A hConnected
    pt (d q) hd s' h v

include hpq in
/-- This is the actual positive singleton coordinate, retaining its power
unit and its list unit. No vector or metric is chosen by this statement. -/
theorem actualRRHorizontalPrimeSection_coordinate (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (sectionGreenMetric% ActualRRPointGreenDatum.coordinate) (dN[j])
      (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let F := Scheme.Modules.pullback (complexFibreι C σ) ⋙
    Scheme.Modules.pullback x[j].val ⋙ moduleSpecΓFunctor (R := CommRingCat.of ℂ)
  let Pq := (sectionGreenLines% actualRRPrimePositive) C hregular hdim q
  let s' : One ⟶ sheafTensor (sheafTensor Pq One) One :=
    ((sectionGreenCancel% actualRRPositiveCancellation) C hregular hdim q
      One (locallyRankOne_unit C.X)).inv ≫
    (insertionSequence ((sectionGreenLines% actualRRPrimeImmersion) C q)
      (sheafTensor Pq One)).f ≫
    (sheafTensorRightUnitIso (sheafTensor Pq One)).inv
  have hps : (Dq).1.support.toList = [q] := by
    simp [finitePrime, includeFinite, Finsupp.support_single_ne_zero]
  have hd : (Dq).1 q = 1 := by simp [finitePrime, includeFinite]
  have h0 : sheafTensor (sheafTensor Pq One) One =
      (sectionGreenLines% actualRRDivisorSheaf) C hregular hdim Dq := by
    rw [sectionGreenLines% actualRRDivisorSheaf.eq_1, hps,
      sectionGreenLines% actualRRFiniteSheafList.eq_2,
      sectionGreenLines% actualRRFiniteSheafList.eq_1, hd]
    rfl
  have hs : ∃ h, (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q =
      s' ≫ eqToHom h := by
    refine ⟨h0, ?_⟩
    rw [sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection.eq_1,
      show ((sectionGreenOriginal% actualRRPrimeSingletonWordIso) C hregular hdim q).inv =
        eqToHom h0 from rfl]
    simp only [Category.assoc, s', Pq]
  have hm : (sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q ≫
      ((sectionGreenZero% positiveZeroWordIso) C hregular hdim q).hom =
      s' ≫ (sheafTensorRightUnitIso (sheafTensor Pq One)).hom ≫
      (sheafTensorRightUnitIso Pq).hom := by
    rw [sectionGreenOriginal% actualRRPrimeSingletonCanonicalSection.eq_1,
      show ((sectionGreenOriginal% actualRRPrimeSingletonWordIso) C hregular hdim q).inv =
        eqToHom h0 from rfl,
      sectionGreenZero% positiveZeroWordIso.eq_1, Iso.trans_hom,
      show ((sectionGreenSingleton% actualRRPrimeSingletonWordIso) C hregular hdim q).hom =
        eqToHom h0.symm from rfl]
    simp only [Iso.trans_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, s', Pq]
  have hpos := actualRRPrimePositiveSection_coordinate C hregular hdim q σ x[j]
    ((sectionGreenMetric% ActualRRPointGreenDatum.coordinate) (dI[j])) (actualRRHorizontalSection_negativeCoordinate
      C hregular hdim p q hp hpq σ hSmooth P A hConnected j)
  dsimp only [actualRRHorizontalPrimeSectionFibreVector, actualRRHorizontalPrimeSectionFibreMap]
  refine (sectionGreen_singletonList C hregular hdim q σ hSmooth P A hConnected x[j]
    (Dq).1 (Dq).1.support.toList hps hd _ s' hs _).trans ?_
  run_tac do
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRUnitPointGreenDatum)
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
  rw [actualRRLiteralTensorPointCoordinates_rightUnit,
    actualRRLiteralTensorPointCoordinates_rightUnit]
  refine Eq.trans ?_ hpos
  congr 1
  rw [hm]
  simp only [F, Functor.comp_map, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl


include hpq in
/-- The actual section norm is the retained negative-prime Green coefficient:
all original off-support factors for a horizontal prime, and one for a vertical
prime. In particular the canonical arithmetic determinant is NOT inserted here. -/
theorem actualRRHorizontalPrimeSection_fibre_norm (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
      Dq.1 Dq.1.support.toList x[j]
      (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) =
        (sectionGreenMetric% ActualRRPointGreenDatum.coefficient) (dI[j]) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← actualRRHorizontalPrimeSectionMetricScalar_norm
    C hregular hdim p q hp σ hSmooth P A hConnected j]
  unfold actualRRHorizontalPrimeSectionMetricScalar
  rw [actualRRHorizontalPrimeSection_coordinate C hregular hdim p q hp hpq σ
    hSmooth P A hConnected j]
  have hc : (sectionGreenMetric% ActualRRPointGreenDatum.coefficient) (dN[j]) =
      ((sectionGreenMetric% ActualRRPointGreenDatum.coefficient) (dI[j]))⁻¹ := by
    have hps : (Dq).1.support.toList = [q] := by
      simp [finitePrime, includeFinite, Finsupp.support_single_ne_zero]
    have hdq : (Dq).1 q = 1 := by simp [finitePrime, includeFinite]
    rw [hps]
    run_tac do
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafListPointGreenDatum)
      let id1 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRTensorPointGreenDatum)
      let id2 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRUnitPointGreenDatum)
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident, $id1:ident, $id2:ident]))
    rw [hdq]
    run_tac do
      let rr := `ArithCoh.Faltings.RiemannRochConstruction
      let m := `FaltingsRRActualFiniteSignedPointGreenNorm
      let f := fun n => Lean.mkIdent (Lean.mkPrivateNameCore m (rr ++ n))
      let a := f `actualRRIntegerPrimePointGreenDatum
      let b := f `actualRRPrimePowerPointGreenDatum
      let c := f `actualRRTensorPointGreenDatum
      let d := f `actualRRUnitPointGreenDatum
      let e := f `actualRRPrimePositivePointGreenDatum
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        dsimp only [$a:ident, $b:ident, $c:ident, $d:ident, $e:ident]))
    rw [mul_one, mul_one]
  rw [hc, Complex.ofReal_inv, one_div, inv_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((sectionGreenMetric% ActualRRPointGreenDatum.coefficient_pos) (dI[j]))]
end ActualHorizontalSection


section GreenLogReadback
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (p q : ((sectionGreenLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q)
local notation "E" => (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C p
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "Dq" => finitePrime Prime (InfinitePlace K) q

/-- Only the existing List.ofFn enumeration is read back; no new order is chosen. -/
private theorem originalHorizontalSupport_sum
    (T : RelEffCartierDivisor C.f) [IsIntegral T.D] (σ : K →+* ℂ)
    (f : ComplexRationalPoint C σ → ℝ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Field (primeHorizontalGenericField C T) := primeHorizontalGenericField_field C T
    letI : FiniteDimensional K (primeHorizontalGenericField C T) := primeHorizontalGenericField_finite C T
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C T) := primeHorizontalGenericField_separable C T
    letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C T)) := Fintype.ofFinite _
    (∑ j : primeHorizontalPointIndex K (primeHorizontalGenericField C T),
      f (primeHorizontalOriginalPoint C T σ j)) =
      ((primeHorizontalOrderedPoints C T σ).map f).sum := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C T) := primeHorizontalGenericField_field C T
  letI : FiniteDimensional K (primeHorizontalGenericField C T) := primeHorizontalGenericField_finite C T
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C T) := primeHorizontalGenericField_separable C T
  let JJ := primeHorizontalPointIndex K (primeHorizontalGenericField C T)
  letI : Fintype JJ := Fintype.ofFinite JJ
  simp only [primeHorizontalOrderedPoints, List.map_ofFn, List.sum_ofFn]
  exact ((Fintype.equivFin JJ).symm.sum_comp (fun j => f (primeHorizontalOriginalPoint C T σ j))).symm

include hpq in
/-- The SAME actual singleton section norms give minus the I04 Green sum.
Off-diagonal disjointness was proved from the full meeting, and reciprocity
is used only to place the original two arguments in I04's stated order. -/
theorem actualRRHorizontalPrimeSection_log_norm_sum (w : InfinitePlace K) :
    letI : Algebra K ℂ := w.embedding.toAlgebra
    letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
      Fintype.ofFinite _
    (∑ j : primeHorizontalPointIndex K (primeHorizontalGenericField C E), Real.log
      (actualRRFiniteSheafListPointNorm C hregular hdim w.embedding hSmooth
        (P w) (A w) (hConnected w) Dq.1 Dq.1.support.toList
        (primeHorizontalOriginalPoint C E w.embedding j)
        (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp w.embedding j))) =
      -actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  simp_rw [actualRRHorizontalPrimeSection_fibre_norm
    C hregular hdim p q hp hpq w.embedding hSmooth (P w) (A w) (hConnected w)]
  by_cases hq : (C.f q.1).asIdeal = ⊥
  · let Q := (sectionGreenLines% actualRRHorizontalCartier) C hregular hdim q hq
    letI : IsIntegral Q.D := (sectionGreenLines% actualRRPrimeClosure_isIntegral) C q
    letI : Field (primeHorizontalGenericField C Q) := primeHorizontalGenericField_field C Q
    letI : FiniteDimensional K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_finite C Q
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C Q) := primeHorizontalGenericField_separable C Q
    let JQ := primeHorizontalPointIndex K (primeHorizontalGenericField C Q)
    letI : Fintype JQ := Fintype.ofFinite JQ
    have hpoint (j : primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :
        Real.log ((sectionGreenMetric% ActualRRPointGreenDatum.coefficient)
          ((sectionGreenMetric% actualRRPrimeNegativePointGreenDatum)
          C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q
          (primeHorizontalOriginalPoint C E w.embedding j))) =
        -((primeHorizontalOrderedPoints C Q w.embedding).map (fun y =>
          (complexFibreNormalizedLogPotential C w.embedding hSmooth (P w) (A w)
            (hConnected w) (primeHorizontalOriginalPoint C E w.embedding j) y).re)).sum := by
      let x := primeHorizontalOriginalPoint C E w.embedding j
      have hne (b : JQ) : x ≠ primeHorizontalOriginalPoint C Q w.embedding b :=
        actualRRDistinctHorizontalPrimePoints_ne C hregular hdim p q hp hq hpq w.embedding j b
      have hnone : ¬ ∃ k : Fin (primeHorizontalOrderedPoints C Q w.embedding).length,
          (primeHorizontalOrderedPoints C Q w.embedding)[k] = x := by
        rintro ⟨k, hk⟩
        obtain ⟨b, hb⟩ := List.mem_ofFn.mp
          (List.get_mem (primeHorizontalOrderedPoints C Q w.embedding) k)
        exact hne _ (hk.symm.trans hb.symm)
      run_tac do
        let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
          `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeNegativePointGreenDatum)
        Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
      rw [dif_pos hq]
      run_tac do
        let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
          `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalNegativePointGreenDatum)
        Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
      split
      · rename_i h
        exact absurd h (by rintro ⟨k, hk⟩; exact hnone ⟨k, hk⟩)
      run_tac do
        let id0 := Lean.mkIdent (Lean.mkPrivateNameCore
          `FaltingsRRActualHorizontalArithmeticAwayGreen
          `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalAffine_allOriginalGreenProduct)
        let id1 := Lean.mkIdent (Lean.mkPrivateNameCore
          `FaltingsRRActualHorizontalPointGreenFrame
          `ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalOrderedPoint)
        Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident, $id1:ident]))
      simp only [List.get_eq_getElem]
      have hlog (k : Fin (primeHorizontalOrderedPoints C Q w.embedding).length) :
          Real.log (complexFibreMultiplicativeGreen C w.embedding hSmooth
            (P w) (A w) (hConnected w) (primeHorizontalOrderedPoints C Q w.embedding)[k] x) =
          -(complexFibreNormalizedLogPotential C w.embedding hSmooth (P w) (A w)
            (hConnected w) x (primeHorizontalOrderedPoints C Q w.embedding)[k]).re := by
        have hk : x ≠ (primeHorizontalOrderedPoints C Q w.embedding)[k] := by
          intro hx
          exact hnone ⟨k, hx.symm⟩
        rw [complexFibreMultiplicativeGreen_apply_of_ne C w.embedding hSmooth
          (P w) (A w) (hConnected w) _ x hk, Real.log_exp,
          complexFibreNormalizedLogPotential_reciprocity C w.embedding hSmooth
            (P w) (A w) (hConnected w) _ x hk.symm]
      rw [Real.log_prod]
      swap
      · intro k _
        exact (complexFibreMultiplicativeGreen_pos C w.embedding hSmooth
          (P w) (A w) (hConnected w) _ x (fun hx => hnone ⟨k, hx.symm⟩)).ne'
      refine (Finset.sum_congr rfl (fun k _ => hlog k)).trans ?_
      rw [Finset.sum_neg_distrib]
      congr 1
      conv_rhs => rw [← List.ofFn_getElem (l := primeHorizontalOrderedPoints C Q w.embedding)]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    simp_rw [hpoint]
    rw [Finset.sum_neg_distrib]
    rw [originalHorizontalSupport_sum C E w.embedding (fun x =>
      ((primeHorizontalOrderedPoints C Q w.embedding).map fun y =>
        (complexFibreNormalizedLogPotential C w.embedding hSmooth (P w) (A w)
          (hConnected w) x y).re).sum)]
    simp only [actualRRPrimeGreenIntersection, dif_pos hp, dif_pos hq]
    rfl
  · run_tac do
      let rr := `ArithCoh.Faltings.RiemannRochConstruction
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        (rr ++ `actualRRPrimeNegativePointGreenDatum))
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    simp only [dif_neg hq]
    run_tac do
      let rr := `ArithCoh.Faltings.RiemannRochConstruction
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
        (rr ++ `actualRRVerticalNegativePointGreenDatum))
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$id0:ident]))
    simp only [Real.log_one, Finset.sum_const_zero, actualRRPrimeGreenIntersection, dif_pos hp,
      dif_neg hq, neg_zero]
end GreenLogReadback
end ArithCoh.Faltings.RiemannRochConstruction
