import FaltingsRRActualAmbientStalkCoefficientComparison
import FaltingsRRActualFrozenPointEquationChange

/-!
SOURCE ONLY, UNCOMPILED. Terminal application to the SAME selected arithmetic
ideal map and SAME ordered point. The old ambient P/Q coefficient modules
are connected to the genuine point ideal over Spec of the curve stalk.
Both original pullback-unit maps are retained. No ambient-stalk-to-curve
morphism, replacement frame, or independently normalized augmentation occurs.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Faltings.RRPointOriginalApplication
open scoped Classical TensorProduct
local macro "ambient36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "selectedAmbientLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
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
  (p : (selectedAmbientLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (selectedAmbientLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (selectedAmbientLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "Y" => complexFibre C₀ w.embedding
local notation "I" => (selectedAmbientLines% actualRRPrimeNegative) C₀ p
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((selectedAmbientLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "k" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "q" => primeHorizontalOriginalPoint C₀ E w.embedding k
local notation "J" => (q).val.ker.toModules
local notation "x" => (q).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "R" => (Y).presheaf.stalk x
local notation "s" => (Y).fromSpecStalk x
local notation "PBs" => Scheme.Modules.pullback s
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "B" => (complexProjectiveAmbient C₀ w.embedding).presheaf.stalk (iσ x)
local notation "ρ" => ((iσ).stalkMap x).hom
local notation "GX" => arithmeticSerrePushforward C₀ O (locallyRankOne_unit C.X)
local notation "GI" => arithmeticSerrePushforward C₀ (immersionIdealSheaf (E).ι) (E).cartier
local notation "aι" => (PB).map (immersionIdealInclusion (E).ι) ≫
  (pullbackUnitIso (complexFibreι C₀ w.embedding)).hom

/-- Keep all coefficient rings at the literal original Data36 point. Only
the already constructed selected map is transported along the proved
ordered-point equality; no heterogeneous ModuleCat isomorphism is asserted. -/
private def actualRRSelectedIdealAtOriginalPoint :
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := R)).obj ((PBs).obj ((PB).obj I))) ≅
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := R)).obj ((PBs).obj J)) := by
  simpa only [actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j] using
    actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso
      C hregular hdim hSmooth w P A hConnected p hp j

private theorem actualRRSelectedIdealAtOriginalPoint_inclusion :
    (actualRRSelectedIdealAtOriginalPoint
      C hregular hdim hSmooth w P A hConnected p hp j).hom ≫
      (ModuleCat.restrictScalars ρ).map
        ((moduleSpecΓFunctor (R := R)).map ((PBs).map (q).val.ker.toModulesι)) =
    (ModuleCat.restrictScalars ρ).map
      ((moduleSpecΓFunctor (R := R)).map ((PBs).map aι)) := by
  simpa only [actualRRSelectedIdealAtOriginalPoint,
    actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j] using
    actualRRCanonicalSelectedArithmeticIdealAmbientStalkModuleIso_inclusion
      C hregular hdim hSmooth w P A hConnected p hp j

/-- Actual original unit coefficient, with BOTH original pullback units,
ending in the unit sheaf on Spec of the actual curve stalk. -/
def actualRRCanonicalSelectedAmbientUnitCoefficientIso :
    (ambient36% originalPointStalkGeometricSections) C E w.embedding k GX ≅
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := R)).obj (SheafOfModules.unit (Spec R).ringCatSheaf)) :=
  originalPointStalkCoefficientComparison C E w.embedding k O
      (locallyRankOne_unit C.X) ≪≫
    (ModuleCat.restrictScalars ρ).mapIso
      ((moduleSpecΓFunctor (R := R)).mapIso
        ((PBs).mapIso (pullbackUnitIso (complexFibreι C₀ w.embedding)) ≪≫ pullbackUnitIso s))

/-- Actual original ideal coefficient, followed by exactly the selected
local ideal map pulled back to Spec of the curve stalk. -/
def actualRRCanonicalSelectedAmbientIdealCoefficientIso :
    (ambient36% originalPointStalkGeometricSections) C E w.embedding k GI ≅
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := R)).obj ((PBs).obj J)) :=
  originalPointStalkCoefficientComparison C E w.embedding k
      (immersionIdealSheaf (E).ι) (E).cartier ≪≫
    actualRRSelectedIdealAtOriginalPoint
      C hregular hdim hSmooth w P A hConnected p hp j

/-- The ambient Data36 ideal inclusion becomes the genuine selected point
ideal inclusion, including the final unit normalization. No square is supplied. -/
theorem actualRRCanonicalSelectedAmbientCoefficient_inclusion :
    (ambient36% originalPointStalkGeometricSectionMap) C E w.embedding k
        ((Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)) ≫
      (actualRRCanonicalSelectedAmbientUnitCoefficientIso
        C hregular hdim w p hp j).hom =
    (actualRRCanonicalSelectedAmbientIdealCoefficientIso
      C hregular hdim hSmooth w P A hConnected p hp j).hom ≫
      (ModuleCat.restrictScalars ρ).map
        ((moduleSpecΓFunctor (R := R)).map
          ((PBs).map (q).val.ker.toModulesι ≫ (pullbackUnitIso s).hom)) := by
  have hcmp := originalPointStalkCoefficientComparison_inclusion C E w.embedding k
  have hsel := actualRRSelectedIdealAtOriginalPoint_inclusion
    C hregular hdim hSmooth w P A hConnected p hp j
  dsimp only [actualRRCanonicalSelectedAmbientUnitCoefficientIso,
    actualRRCanonicalSelectedAmbientIdealCoefficientIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hcmp]
  simp only [Functor.map_comp, Functor.mapIso_hom, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, ← hsel]
  simp only [Functor.map_comp, Category.assoc]

/-- Original P augmentation now valued in the actual curve-stalk unit.
The source resolution and its scalar extension are unchanged Data36 objects. -/
def actualRRCanonicalSelectedAmbientUnitAugmentation :=
  (ambient36% originalPointStalkUnitGeometricAugmentation) C E w.embedding k ≫
    (actualRRCanonicalSelectedAmbientUnitCoefficientIso C hregular hdim w p hp j).hom

/-- Original Q augmentation now valued in the SAME selected point ideal. -/
def actualRRCanonicalSelectedAmbientIdealAugmentation :=
  (ambient36% originalPointStalkIdealGeometricAugmentation) C E w.embedding k ≫
    (actualRRCanonicalSelectedAmbientIdealCoefficientIso
      C hregular hdim hSmooth w P A hConnected p hp j).hom

/-- Actual P/Q right map commutes with the genuine selected point-ideal
inclusion. This is the complete ambient-B receiver for the original cone. -/
theorem actualRRCanonicalSelectedAmbientAugmentation_right :
    (ModuleCat.extendScalars ((ambient36% originalPointStalkScalar) C E w.embedding k)).map
      (((ambient36% originalPointAffineRight) C E w.embedding k).f 0) ≫
        actualRRCanonicalSelectedAmbientUnitAugmentation C hregular hdim w p hp j =
    actualRRCanonicalSelectedAmbientIdealAugmentation
        C hregular hdim hSmooth w P A hConnected p hp j ≫
      (ModuleCat.restrictScalars ρ).map
        ((moduleSpecΓFunctor (R := R)).map
          ((PBs).map (q).val.ker.toModulesι ≫ (pullbackUnitIso s).hom)) := by
  dsimp only [actualRRCanonicalSelectedAmbientUnitAugmentation,
    actualRRCanonicalSelectedAmbientIdealAugmentation]
  rw [← Category.assoc, ambient36% originalPointStalkGeometricAugmentation_right,
    Category.assoc, actualRRCanonicalSelectedAmbientCoefficient_inclusion]
  simp only [Category.assoc]

end ArithCoh.Faltings.RiemannRochConstruction
