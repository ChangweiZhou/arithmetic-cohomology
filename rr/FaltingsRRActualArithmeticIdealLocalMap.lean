import FaltingsRRActualCanonicalGreenResidueVector
import RequestProject.RelativeCanonical.LocalFramePullbackSection
import RequestProject.RelativeCanonical.PullbackUnitEndomorphism
import RequestProject.SerreLambda.ExtPullbackUnitIsoCoherence

/-!
SOURCE ONLY, UNCOMPILED. The sheaf map beneath the already selected original
arithmetic ideal fibre map. The only frame is the original e, and the only
Cartier equation is its already transported tA. The final application repeats
literally the choice made by actualRRCanonicalSelectedArithmeticIdealPointEquiv.
No conormal map, new Green equation, new ideal, or compatibility premise occurs.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Faltings.Calculus
open scoped Classical TensorProduct
local macro "idealLocalLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "idealLocalGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "idealLocalChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "idealLocalFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "idealLocalGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "idealLocalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Unit-module maps are determined by the image of the actual global unit.
This is used only to compare the two literal local inclusion maps below. -/
private theorem actualRRLocalUnitMap_ext {X : Scheme.{0}}
    (a b : SheafOfModules.unit X.ringCatSheaf ⟶
      SheafOfModules.unit X.ringCatSheaf)
    (h : a.app ⊤ 1 = b.app ⊤ 1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    a = b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Scheme.Modules.hom_ext
  intro V
  ext r
  have ha := ConcreteCategory.congr_hom
    (a.val.naturality (homOfLE (le_top : V ≤ ⊤)).op) (1 : Γ(X, ⊤))
  have hb := ConcreteCategory.congr_hom
    (b.val.naturality (homOfLE (le_top : V ≤ ⊤)).op) (1 : Γ(X, ⊤))
  have hV : a.app V 1 = b.app V 1 := by
    simpa only [map_one] using
      ha.trans ((congrArg (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) h).trans hb.symm)
  calc
    a.app V r = r • a.app V 1 := by simpa using (a.val.app (op V)).hom.map_smul r 1
    _ = r • b.app V 1 := congrArg (r • ·) hV
    _ = b.app V r := by simpa using ((b.val.app (op V)).hom.map_smul r 1).symm

/-- Literal section readback of the already existing rank-one restriction
coordinates; the singleton coproduct projection cancels its singleton iso. -/
private theorem actualRRLineFrameCoordinates_apply {X : Scheme.{0}} (F : X.Modules)
    (U : X.Opens) (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (lineCoordinatesOfRestrictionIso e).e U le_rfl s =
      (U.ι.appIso ⊤).inv (e.hom.app ⊤
        (F.presheaf.map (eqToHom (by simp)).op s)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold lineCoordinatesOfRestrictionIso moduleRankFrameOfRestrictionIso
    moduleRankFrameOfOverIso
  rw [overFrameCoordinates_apply]
  simp only [overFreeIsoOfRestrictIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, freeSheafProjection, freeOneIso]
  simp [Scheme.Modules.overFunctorEquiv, Scheme.Modules.overEquiv,
    Scheme.Opens.ι_appIso, freeSheafProjection, Category.assoc]

/-- Pullback of an actual local frame through a specified commutative square.
This is the same composition appearing in the point-coordinate definition,
now before passing to the point. -/
def actualRRLocalArithmeticFrame {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : X.Modules) (U : X.Opens)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : Y.Opens) (vU : V.toScheme ⟶ U.toScheme)
    (hvU : vU ≫ U.ι = V.ι ≫ f) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((Scheme.Modules.pullback f).obj F).restrict V.ι ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫
    (Scheme.Modules.pullbackComp V.ι f).app F ≪≫
    (Scheme.Modules.pullbackCongr hvU.symm).app F ≪≫
    (Scheme.Modules.pullbackComp vU U.ι).symm.app F ≪≫
    (Scheme.Modules.pullback vU).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F ≪≫ e) ≪≫
    pullbackUnitIso vU

/-- Point pullback of that same local frame. Only composition, its actual
adjunction unit, and pullback-unit coherence enter this identity. -/
private theorem actualRRLocalArithmeticFrame_point {X Y : Scheme.{0}}
    (f : Y ⟶ X) (F : X.Modules) (U : X.Opens)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : Y.Opens) (vU : V.toScheme ⟶ U.toScheme) (hvU : vU ≫ U.ι = V.ι ≫ f)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (qV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (hqV : qV ≫ V.ι = q) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pointPullbackFrameIso ((Scheme.Modules.pullback f).obj F) q V qV hqV
      (actualRRLocalArithmeticFrame f F U e V vU hvU)).hom =
    (Scheme.Modules.pullbackComp q f).hom.app F ≫
      (pointPullbackFrameIso F (q ≫ f) U (qV ≫ vU)
        (by rw [Category.assoc, hvU, ← Category.assoc, hqV]) e).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).injective
  simp only [pointPullbackFrameIso, actualRRLocalArithmeticFrame,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Adjunction.homEquiv_unit, Category.assoc]
  simp only [← Category.assoc, originalPullbackComp_unit,
    originalRestrictPullback_unit_inv, pullbackUnitIso_comp_inv,
    pullbackUnitIso_congr, Iso.hom_inv_id_app, Category.id_comp,
    Functor.map_id, Category.comp_id]
  simp [hvU, hqV, Category.assoc]

/-- The actual point pullback of a local sheaf isomorphism. The comparison
with ambient point fibres consists only of the original restriction and
pullback-composition isomorphisms. -/
def actualRRLocalIdealFibreIso {Y : Scheme.{0}} (F J : Y.Modules)
    (V : Y.Opens) (a : F.restrict V.ι ≅ J.restrict V.ι)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (qV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (hqV : qV ≫ V.ι = q) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    GeometricComplexPointFibre F q ≃ₗ[ℂ] GeometricComplexPointFibre J q :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullbackCongr hqV.symm).app F ≪≫
      (Scheme.Modules.pullbackComp qV V.ι).symm.app F ≪≫
      (Scheme.Modules.pullback qV).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app F ≪≫ a ≪≫
          (Scheme.Modules.restrictFunctorIsoPullback V.ι).app J) ≪≫
      (Scheme.Modules.pullbackComp qV V.ι).app J ≪≫
      (Scheme.Modules.pullbackCongr hqV).app J)).toLinearEquiv

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (idealLocalLines% actualRRPrime) C) (U : C.X.Opens)
  (e : (immersionIdealSheaf ((idealLocalLines% actualRRPrimeImmersion) C p)).restrict U.ι ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf)
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U) (σ : K →+* ℂ)
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
local notation "i" => (idealLocalLines% actualRRPrimeImmersion) C p
local notation "I" => (idealLocalLines% actualRRPrimeNegative) C p
local notation "S" => U.toScheme.presheaf.obj (op ⊤)
local notation "E" => (idealLocalLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsClosedImmersion i := (idealLocalLines% actualRRPrimeImmersion_isClosedImmersion) C p
local instance : IsAffine U.toScheme := hU
local instance : Algebra (𝓞 K) S := (U.ι ≫ C.f).sectionsAlgebra ⊤
local instance : IsIntegral (E).D := (idealLocalLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra Algebra.TensorProduct.rightAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "u" => (idealLocalChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion u := (idealLocalChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
local notation "s" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
local notation "t" => ((idealLocalGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e ()).val
local notation "Y" => complexFibre C σ
local notation "F" => (Scheme.Modules.pullback (complexFibreι C σ)).obj I
local notation "q[" j "]" => (primeHorizontalOrderedPoints C E σ)[j.val]
variable (j : Fin (primeHorizontalOrderedPoints C ((idealLocalLines% actualRRHorizontalCartier) C hregular hdim p hp) σ).length)
  (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (op ⊤))))).affineOpens)
local notation "V" => (u ''ᵁ W.1)
local notation "VA" => (show (Y).affineOpens from ⟨V, W.2.image_of_isOpenImmersion u⟩)
local notation "tA" => ((u).appIso W.1).inv
  (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
    (homOfLE (le_top : W.1 ≤ ⊤)).op)
      ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s t)))

/-- The same tensor chart, lifted on its actual image open. -/
def actualRRHorizontalAffine_arithmeticOpenLift :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (V).toScheme ⟶ U.toScheme :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  IsOpenImmersion.lift u (V).ι (by
      simpa using Set.image_subset_range u W.1) ≫
    Spec.map (CommRingCat.ofHom s) ≫ U.toScheme.isoSpec.inv

theorem actualRRHorizontalAffine_arithmeticOpenLift_fac :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRHorizontalAffine_arithmeticOpenLift C U hU σ W ≫ U.ι =
      (V).ι ≫ complexFibreι C σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRHorizontalAffine_arithmeticOpenLift]
  simp only [Category.assoc,
    ← idealLocalChart% actualRRHorizontalAffine_originalTensorChart_first C U hU σ,
    ← Category.assoc, IsOpenImmersion.lift_fac]

/-- Original arithmetic frame pulled to the SAME image open. -/
def actualRRHorizontalAffine_arithmeticLocalFrame :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (F).restrict (V).ι ≅ SheafOfModules.unit (V).toScheme.ringCatSheaf :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  actualRRLocalArithmeticFrame (complexFibreι C σ) I U e V
    (actualRRHorizontalAffine_arithmeticOpenLift C U hU σ W)
    (actualRRHorizontalAffine_arithmeticOpenLift_fac C U hU σ W)

local notation "tAtop" => ((V).ι.appIso ⊤).hom
  ((Y).presheaf.map (homOfLE ((V).ι_image_le ⊤)).op tA)
local notation "aA" => actualRRHorizontalAffine_arithmeticLocalFrame C p U e hU σ W
local notation "aι" => (Scheme.Modules.pullback (complexFibreι C σ)).map
  (immersionIdealInclusion i) ≫ (pullbackUnitIso (complexFibreι C σ)).hom

/-- The native arithmetic basis is the inverse of e applied to the actual
unit, and its coefficient is the literal ideal inclusion. This is a readback
of original-generator04, not a principal equation chosen again. -/
private theorem actualRRHorizontalAffine_nativeFrame_one :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (immersionIdealInclusion i) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom).app ⊤ 1 = t := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eR := (idealLocalGenerator% actualRRHorizontalAffine_originalRestrictedFrame) C p U e
  let eT := (Scheme.Modules.restrictFunctor (⊤ : U.toScheme.Opens).ι).mapIso eR ≪≫
    Scheme.Modules.restrictUnitIso (⊤ : U.toScheme.Opens).ι
  let c := (lineCoordinatesOfRestrictionIso eT).e ⊤ le_rfl
  have hc : c (eR.inv.app ⊤ 1) = 1 := by
    rw [actualRRLineFrameCoordinates_apply]
    simp [eT, Category.assoc]
  have hci : c.symm 1 = eR.inv.app ⊤ 1 := by
    apply c.injective
    rw [c.apply_symm_apply, hc]
  have hR : eR.inv ≫ immersionIdealInclusion (i ∣_ U) =
      e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (immersionIdealInclusion i) ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom := by
    dsimp only [eR, idealLocalGenerator% actualRRHorizontalAffine_originalRestrictedFrame]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]
    rw [originalClosedIdealIso_inv_inclusion,
      originalOpenCartesianIdealIso_inclusion]
    rw [← Category.assoc, ← Functor.map_comp, originalClosedIdealIso_inclusion]
  rw [← hR]
  change (immersionIdealInclusion (i ∣_ U)).app ⊤ (eR.inv.app ⊤ 1) = _
  change _ = ((immersionIdealSectionsIso (i ∣_ U) ⊤).hom (c.symm 1)).val
  rw [hci]
  have hnative := ConcreteCategory.congr_hom
    (immersionIdealSectionsIso_inv_inclusion (i ∣_ U) ⊤)
    ((immersionIdealSectionsIso (i ∣_ U) ⊤).hom (eR.inv.app ⊤ 1))
  simpa only [Iso.hom_inv_id_apply] using hnative

/-- The pulled frame inclusion coefficient is exactly tA, including the
original ΓSpec, restriction and image-open maps. -/
private theorem actualRRHorizontalAffine_arithmeticLocalFrame_one :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((aA).inv ≫ (Scheme.Modules.restrictFunctor (V).ι).map aι ≫
      (Scheme.Modules.restrictUnitIso (V).ι).hom).app ⊤ 1 = tAtop := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let vU := actualRRHorizontalAffine_arithmeticOpenLift C U hU σ W
  let a := e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map
    (immersionIdealInclusion i) ≫ (Scheme.Modules.restrictUnitIso U.ι).hom
  have hb := pullbackUnitEndomorphism_apply_one vU a ⊤
  rw [actualRRHorizontalAffine_nativeFrame_one C p U e] at hb
  have hcoef : vU.app ⊤ t = tAtop := by
    dsimp [vU, actualRRHorizontalAffine_arithmeticOpenLift]
    rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app]
    simp only [Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.appIso_inv_app,
      IsOpenImmersion.lift_fac]
    rfl
  rw [hcoef] at hb
  simpa only [actualRRHorizontalAffine_arithmeticLocalFrame,
    actualRRLocalArithmeticFrame, pullbackUnitEndomorphism, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    pullbackUnitIso_comp, pullbackUnitIso_congr,
    NatTrans.naturality_assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app,
    Category.id_comp, Category.comp_id] using hb

variable
  (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C ((idealLocalLines% actualRRHorizontalCartier) C hregular hdim p hp)),
    primeHorizontalOriginalPoint C ((idealLocalLines% actualRRHorizontalCartier) C hregular hdim p hp) σ b ≠ q[j] →
      (primeHorizontalOriginalPoint C ((idealLocalLines% actualRRHorizontalCartier) C hregular hdim p hp) σ b).val default ∉ ((((idealLocalChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ) ''ᵁ W.1)))
  (hqW : Set.range (q[j]).val ⊆ (((((idealLocalChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ) ''ᵁ W.1)) : Set (complexFibre C σ)))
  (htA : ((((idealLocalChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ).appIso W.1).inv
      (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (op ⊤))))).presheaf.map
      (homOfLE (le_top : W.1 ≤ ⊤)).op)
      ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (op ⊤))))).inv (((Algebra.TensorProduct.includeRight.toRingHom : (U.toScheme.presheaf.obj (op ⊤)) →+* ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (op ⊤)))) (((idealLocalGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e ()).val))))) ∈ nonZeroDivisors Γ((complexFibre C σ), ((((idealLocalChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ) ''ᵁ W.1))))
local notation "hspan" => (idealLocalFibre% actualRRHorizontalAffine_originalOrderedPoint_span)
  (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
  (σ := σ) (hregular := hregular) j W hAway
local notation "J" => (q[j]).val.ker.toModules
local notation "aP" => cartierRestrictionUnitIso (q[j]).val.ker VA tA htA hspan

/-- Requested literal local sheaf map: restrict/PB the original e, then
invert the actual Cartier frame of the already fixed tA. -/
def actualRRHorizontalAffine_originalArithmeticIdealIso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (F).restrict (V).ι ≅ (J).restrict (V).ι :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  aA ≪≫ (aP).symm

/-- Its ORIGINAL inclusion square, before taking fibres or stalks. -/
theorem actualRRHorizontalAffine_originalArithmeticIdealIso_inclusion :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (actualRRHorizontalAffine_originalArithmeticIdealIso
      C p U e hdim hp hU σ hregular j W hAway htA).hom ≫
        (Scheme.Modules.restrictFunctor (V).ι).map (q[j]).val.ker.toModulesι ≫
          (Scheme.Modules.restrictUnitIso (V).ι).hom =
    (Scheme.Modules.restrictFunctor (V).ι).map aι ≫
      (Scheme.Modules.restrictUnitIso (V).ι).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (cancel_epi (aA).inv).mp
  simp only [actualRRHorizontalAffine_originalArithmeticIdealIso,
    Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]
  apply actualRRLocalUnitMap_ext
  rw [actualRRHorizontalAffine_arithmeticLocalFrame_one]
  simp only [cartierRestrictionUnitIso]
  rw [sectionFrameRestrictionUnitIso_inv_apply]
  simp only [sectionFrameCoordinates, LinearEquiv.coe_ofBijective,
    LinearMap.toSpanSingleton_apply, map_one, one_smul]
  change ((V).ι.appIso ⊤).hom
    ((q[j]).val.ker.toModulesι.app ((V).ι ''ᵁ ⊤)
      ((q[j]).val.ker.toModules.presheaf.map
        (homOfLE ((V).ι_image_le ⊤)).op
        ((q[j]).val.ker.regularEquationSection VA tA hspan))) = _
  rw [Scheme.IdealSheafData.toModulesι_app_restrict,
    Scheme.IdealSheafData.toModulesι_regularEquationSection]

/-- The point pullback of the local map is EXACTLY the already used fibre
equivalence, not just another scalar-linear identification. -/
theorem actualRRHorizontalAffine_originalArithmeticIdealIso_fibre :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRLocalIdealFibreIso F J V
      (actualRRHorizontalAffine_originalArithmeticIdealIso
        C p U e hdim hp hU σ hregular j W hAway htA)
      (q[j]).val (cartierPointLift VA (q[j]).val hqW)
      (cartierPointLift_fac VA (q[j]).val hqW) =
    (idealLocalFibre% actualRRHorizontalAffine_originalArithmeticPointEquiv)
      (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp)
      (hU := hU) (σ := σ) (hregular := hregular) j W hAway hqW htA := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let qV := cartierPointLift VA (q[j]).val hqW
  let qS := IsOpenImmersion.lift u (q[j]).val
    (hqW.trans (Set.image_subset_range u W.1))
  have hqS : qV ≫ IsOpenImmersion.lift u (V).ι
      (by simpa using Set.image_subset_range u W.1) = qS := by
    apply (cancel_mono u).mp
    simp [qV, qS, Category.assoc, cartierPointLift_fac]
  have h := actualRRLocalArithmeticFrame_point (complexFibreι C σ) I U e V
    (actualRRHorizontalAffine_arithmeticOpenLift C U hU σ W)
    (actualRRHorizontalAffine_arithmeticOpenLift_fac C U hU σ W)
    (q[j]).val qV (cartierPointLift_fac VA (q[j]).val hqW)
  ext z
  simp only [idealLocalFibre% actualRRHorizontalAffine_originalArithmeticPointEquiv,
    idealLocalFibre% actualRRHorizontalAffine_originalArithmeticPointCoordinates,
    idealLocalFibre% actualRRArithmeticFibreCoordinate_receiver,
    actualRRLocalIdealFibreIso, actualRRHorizontalAffine_originalArithmeticIdealIso,
    geometricComplexPointFibreCoordinates, cartierGeometricPointCoordinates,
    LinearEquiv.trans_apply, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp]
  rw [← h]
  simp [pointPullbackFrameIso, actualRRHorizontalAffine_arithmeticLocalFrame,
    actualRRHorizontalAffine_arithmeticOpenLift, ← Category.assoc, hqS,
    Category.assoc]

/-- Same original map on stalks. This is merely the actual stalk functor
applied to the local sheaf isomorphism, followed by original restriction/stalk
comparisons. No stalk scalar is chosen. -/
def actualRRHorizontalAffine_originalArithmeticIdealStalkIso
    (x : (V).toScheme) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (F).presheaf.stalk ((V).ι x) ≅ (J).presheaf.stalk ((V).ι x) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.restrictStalkNatIso (V).ι x).symm.app F ≪≫
    (Scheme.Modules.toPresheaf (V).toScheme ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso
      (actualRRHorizontalAffine_originalArithmeticIdealIso
        C p U e hdim hp hU σ hregular j W hAway htA) ≪≫
    (Scheme.Modules.restrictStalkNatIso (V).ι x).app J

/-- Applying the actual stalk functor to the proved inclusion square. -/
theorem actualRRHorizontalAffine_originalArithmeticIdealStalkIso_inclusion
    (x : (V).toScheme) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (actualRRHorizontalAffine_originalArithmeticIdealStalkIso
      C p U e hdim hp hU σ hregular j W hAway htA x).hom ≫
      (TopCat.Presheaf.stalkFunctor _ ((V).ι x)).map
        ((Scheme.Modules.toPresheaf Y).map (q[j]).val.ker.toModulesι) =
    (TopCat.Presheaf.stalkFunctor _ ((V).ι x)).map
      ((Scheme.Modules.toPresheaf Y).map aι) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let st := Scheme.Modules.toPresheaf (V).toScheme ⋙ TopCat.Presheaf.stalkFunctor _ x
  have h := congrArg st.map
    (actualRRHorizontalAffine_originalArithmeticIdealIso_inclusion
      C p U e hdim hp hU σ hregular j W hAway htA)
  simp only [Functor.map_comp] at h
  apply (cancel_epi ((Scheme.Modules.restrictStalkNatIso (V).ι x).hom.app F)).mp
  simpa only [actualRRHorizontalAffine_originalArithmeticIdealStalkIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_app, Category.id_comp,
    NatTrans.naturality_assoc] using
      (cancel_mono (st.map (Scheme.Modules.restrictUnitIso (V).ι).hom)).mp h

end ArithCoh.Faltings.RiemannRochConstruction
