import FaltingsRRActualSelectedArithmeticIdealLocalMap
import Mathlib.AlgebraicGeometry.Stalk

/-!
SOURCE ONLY, UNCOMPILED. Honest module-valued stalk-section application of
exactly the selected arithmetic ideal isomorphism. Its carrier is Γ on
Spec O_X,x of the actual pullback. The old Ab-valued presheaf stalk map is
not reinterpreted as linear. Restriction of scalars along the actual ambient
stalk map is explicit; no comparison with ambient P/Q augmentation is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "selectedIdealLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedIdealGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedIdealUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedIdealChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (selectedIdealLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (selectedIdealLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (selectedIdealLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "Y" => complexFibre C₀ w.embedding
local notation "I" => (selectedIdealLines% actualRRPrimeNegative) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "F" => (PB).obj I
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((selectedIdealLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "q" => (primeHorizontalOrderedPoints C₀ E w.embedding)[j.val]
local notation "J" => (q).val.ker.toModules
local notation "aι" => (PB).map (immersionIdealInclusion (E).ι) ≫
  (pullbackUnitIso (complexFibreι C₀ w.embedding)).hom

local notation "D" => actualRRCanonicalSelectedArithmeticIdealLocalData
  C hregular hdim hSmooth w P A hConnected p hp j
local notation "x" => (q).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "R" => (Y).presheaf.stalk x
local notation "s" => (Y).fromSpecStalk x
local notation "v" => D.1.fromSpecStalkOfMem x (D.2.2 ⟨_,rfl⟩)
local notation "PBs" => Scheme.Modules.pullback s
local notation "PBv" => Scheme.Modules.pullback v

/-- Original pullback along Spec(stalk) factors through the SAME selected
open. This is a natural isomorphism of actual module-valued functors. -/
private def actualRRSelectedIdealStalkRestriction :
    PBs ≅ Scheme.Modules.restrictFunctor D.1.ι ⋙ PBv :=
  Scheme.Modules.pullbackCongr (Scheme.Opens.fromSpecStalkOfMem_ι
    D.1 x (D.2.2 ⟨_,rfl⟩)).symm ≪≫
    (Scheme.Modules.pullbackComp v D.1.ι).symm ≪≫
    isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback D.1.ι).symm PBv

local notation "η" => actualRRSelectedIdealStalkRestriction
  C hregular hdim hSmooth w P A hConnected p hp j

/-- SAME selected local ideal map, now pulled back over the actual curve
stalk ring. No stalk module structure is inferred from an Ab-valued map. -/
def actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso :
    (PBs).obj F ≅ (PBs).obj J :=
  (η).app F ≪≫ (PBv).mapIso D.2.1 ≪≫ ((η).app J).symm

/-- Literal inclusion square over Spec of the actual curve stalk. -/
theorem actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso_inclusion :
    (actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso
      C hregular hdim hSmooth w P A hConnected p hp j).hom ≫
      (PBs).map (q).val.ker.toModulesι = (PBs).map aι := by
  have hLocal : D.2.1.hom ≫
      (Scheme.Modules.restrictFunctor D.1.ι).map (q).val.ker.toModulesι =
      (Scheme.Modules.restrictFunctor D.1.ι).map aι := by
    apply (cancel_mono (Scheme.Modules.restrictUnitIso D.1.ι).hom).1
    exact actualRRCanonicalSelectedArithmeticIdealLocalData_inclusion
      C hregular hdim hSmooth w P A hConnected p hp j
  apply (cancel_mono ((η).app (SheafOfModules.unit (Y).ringCatSheaf)).hom).1
  change (((η).app F).hom ≫ (PBv).map D.2.1.hom ≫ ((η).app J).inv) ≫
      (PBs).map (q).val.ker.toModulesι ≫ ((η).app (SheafOfModules.unit (Y).ringCatSheaf)).hom =
    (PBs).map aι ≫ ((η).app (SheafOfModules.unit (Y).ringCatSheaf)).hom
  rw [(η).hom.naturality (q).val.ker.toModulesι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, hLocal]
  exact ((η).hom.naturality aι).symm

/-- The honest R-linear section map of that same isomorphism. Its source
and target are actual Spec(stalk) pullback sections, not Ab stalks. -/
def actualRRCanonicalSelectedArithmeticIdealStalkModuleIso :
    (moduleSpecΓFunctor (R := R)).obj ((PBs).obj F) ≅
      (moduleSpecΓFunctor (R := R)).obj ((PBs).obj J) :=
  (moduleSpecΓFunctor (R := R)).mapIso
    (actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso
      C hregular hdim hSmooth w P A hConnected p hp j)

/-- R-linear original inclusion square, obtained by the actual Gamma
functor, not by asserting scalar-linearity of the old Ab stalk square. -/
theorem actualRRCanonicalSelectedArithmeticIdealStalkModuleIso_inclusion :
    (actualRRCanonicalSelectedArithmeticIdealStalkModuleIso
      C hregular hdim hSmooth w P A hConnected p hp j).hom ≫
      (moduleSpecΓFunctor (R := R)).map ((PBs).map (q).val.ker.toModulesι) =
    (moduleSpecΓFunctor (R := R)).map ((PBs).map aι) := by
  rw [actualRRCanonicalSelectedArithmeticIdealStalkModuleIso, Functor.mapIso_hom,
    ← Functor.map_comp]
  exact congrArg ((moduleSpecΓFunctor (R := R)).map)
    (actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso_inclusion
      C hregular hdim hSmooth w P A hConnected p hp j)

local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "B" => (complexProjectiveAmbient C₀ w.embedding).presheaf.stalk (iσ x)
local notation "ρ" => ((iσ).stalkMap x).hom

/-- B-linearity means explicit restriction of scalars through the actual
closed-immersion stalk map B→R. This does not identify either carrier with
the independently constructed ambient P/Q augmentation target. -/
def actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso :
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := R)).obj ((PBs).obj F)) ≅
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := R)).obj ((PBs).obj J)) :=
  (ModuleCat.restrictScalars ρ).mapIso
    (actualRRCanonicalSelectedArithmeticIdealStalkModuleIso
      C hregular hdim hSmooth w P A hConnected p hp j)

/-- The SAME inclusion square after honest B-scalar restriction. -/
theorem actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso_inclusion :
    (actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso
      C hregular hdim hSmooth w P A hConnected p hp j).hom ≫
      (ModuleCat.restrictScalars ρ).map
        ((moduleSpecΓFunctor (R := R)).map ((PBs).map (q).val.ker.toModulesι)) =
    (ModuleCat.restrictScalars ρ).map
      ((moduleSpecΓFunctor (R := R)).map ((PBs).map aι)) := by
  rw [actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso, Functor.mapIso_hom,
    ← Functor.map_comp]
  exact congrArg ((ModuleCat.restrictScalars ρ).map)
    (actualRRCanonicalSelectedArithmeticIdealStalkModuleIso_inclusion
      C hregular hdim hSmooth w P A hConnected p hp j)

end ArithCoh.Faltings.RiemannRochConstruction

