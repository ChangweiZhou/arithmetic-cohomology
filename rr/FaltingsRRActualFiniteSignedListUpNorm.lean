import FaltingsRRActualFiniteSignedUpCallbackReadback
import FaltingsRRActualFiniteSignedSuffixPointCore
import FaltingsRRActualFiniteSignedNormCore
import FaltingsRRActualFiniteSignedPointGreenNorm
import FaltingsOriginalKappaLambdaAssembly
import FaltingsRRActualPrimePositiveCancellation
import FaltingsRRActualVerticalFoldHead
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Faltings.OriginalPrimeOrderedNormFamily
import OriginalPointUpPositivity
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric
import RequestProject.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! The original H0/H1 bridge is imported from its complete original-row owner
FaltingsOriginalKappaLambdaAssembly. No arbitrary norm on O(D), insertion isometry, or compatibility
square is an input, and no unproved local replacement is declared here.

Point-fibre metrics are the original Green tensor/inverse construction in
FaltingsRRActualFiniteSignedPointGreenNorm. Determinant norms below start with
one norm on lambda(O_X), and use the existing pointUpNorm/pointDownNorm and
original sheaf-induced determinant maps on the fixed signed tensor fold.
No Green order/cancellation theorem is reproved here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
-- Definition-unfold whitelists need identifier syntax, not the term macro above.
-- Resolve exactly the same imported private names, as in the accepted delta owner.
local macro "originalPointUpReceiverValue" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPointUpNorm_receiver)
  `(tactic| simp only [$id:ident])
local macro "originalListFinSuccessorCompute" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalListFinSuccessor)
  `(tactic| simp only [$id:ident, Fin.val_castSucc, Fin.val_succ,
    eq_mp_eq_cast, eq_mpr_eq_cast, cast_eq, id_eq])
local macro "originalListNormSuccessorAt" h:ident : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalListNormSuccessor)
  `(tactic| dsimp only [$id:ident] at $h:ident)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)

/- Original-module private interfaces retained for all existing consumers.
The imported core keeps the same data and proof expressions. Its pull norm is
reducible so explicit simp-unfolds through this original private name retain
the same literal function. -/
private abbrev actualRRNormPacket (N : (complexFibre C σ).Modules) :=
  FiniteSignedNormCore.actualRRNormPacket C σ N

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Apply the existing off-support tensor Green core to the literal suffix.
The requested point is excluded from the suffix, so no pole is discarded. -/
private abbrev actualRRDistinctSuffixPointCore
    (N : (complexFibre C σ).Modules)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val)) :
    (ss : List (ComplexRationalPoint C σ)) →
    (q : ComplexRationalPoint C σ) → (q ∉ ss) →
      InnerProductSpace.Core ℂ
        (GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N ss) q.val) :=
  FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore
    C σ hSmooth P A hConnected N cN

namespace FiniteSignedOrderedUpNorm

section PointUpReceiverReadback

-- Keep the existing norm opaque while exposing only its stored subtype wrapper.
attribute [local irreducible] pointUpNorm

/-- The original callback preserves positivity on an arbitrary input.
Only the existing equality-cast and original point-up positivity are used;
no recursively constructed norm occurs in this declaration. -/
private theorem actualRRListFinSuccessor_pos
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i).val → ℝ)
    (hκ : ∀ i x, x ≠ 0 → 0 < κ i x)
    (i : Fin ss.length)
    (ξ : {ν : pointLambda C σ
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss i.castSucc.val) → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x})
    (hξ : ∀ x, x ≠ 0 → 0 < ξ.val x) :
    ∀ x, x ≠ 0 → 0 <
      ((orderedNorm% primeHorizontalListFinSuccessor) C σ hSmooth N hN ss κ i ξ).val x := by
  let p := (orderedNorm% primeHorizontalListSuffixPoint) C σ ss i
  let M := (orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1)
  let hM := (orderedNorm% primeHorizontalListSuffix_locallyRankOne)
    C σ hSmooth N hN ss (i.val + 1)
  letI : FiniteDimensional ℂ (pointH C σ M 0) :=
    (orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 0
  letI : FiniteDimensional ℂ (pointH C σ M 1) :=
    (orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 1
  let ξ' := (orderedNorm% primeHorizontalListInputNorm) C σ N ss i ξ
  have hξ' : ∀ x, x ≠ 0 → 0 < ξ'.val x :=
    actualRRNormEqMp_pos C σ
      ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss i.val)
      (twistDown p.val M)
      ((orderedNorm% primeHorizontalListSuffix_eq) C σ N ss i) ξ hξ
  have hvalue := actualRRListFinSuccessor_val C σ hSmooth N hN ss κ i ξ
  intro x hx
  exact Eq.mpr (congrArg (fun y : ℝ => 0 < y) (congrFun hvalue x))
    (originalPointUpNorm_positive C σ p M hM ξ'.val (κ i) hξ' (hκ i) x hx)

/-- Positivity of exactly the original abstract-list Fin.induction, obtained
by one application of the pure dependent-induction property theorem to its
unchanged InitialNorm and FinSuccessor. -/
theorem actualRRListUpNorm_pos
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (η : actualRRNormPacket C σ (iteratedKernel (complexFibreMap C σ) N ss))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i).val → ℝ)
    (hκ : ∀ i x, x ≠ 0 → 0 < κ i x) :
    ∀ j x, x ≠ 0 → 0 <
      ((orderedNorm% primeHorizontalListUpNorm) C σ hSmooth N hN ss
        η.val η.property.1 κ j).val x := by
  exact actualRRFinInduction_property
    (M := fun j : Fin (ss.length + 1) =>
      {ν : pointLambda C σ
          ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss j.val) → ℝ //
        ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x})
    (fun _ ξ => ∀ x, x ≠ 0 → 0 < ξ.val x)
    ((orderedNorm% primeHorizontalListInitialNorm) C σ N ss η.val η.property.1)
    ((orderedNorm% primeHorizontalListFinSuccessor) C σ hSmooth N hN ss κ)
    (actualRRNormEqMp_pos C σ
      (iteratedKernel (complexFibreMap C σ) N ss)
      ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss 0)
      (congrArg (iteratedKernel (complexFibreMap C σ) N) (List.drop_zero (l := ss)).symm)
      ⟨η.val, η.property.1⟩ η.property.2)
    (fun i ξ hξ => actualRRListFinSuccessor_pos C σ hSmooth N hN ss κ hκ i ξ hξ)

end PointUpReceiverReadback

#print axioms actualRRListFinSuccessor_pos
#print axioms actualRRListUpNorm_pos
end FiniteSignedOrderedUpNorm
end ArithCoh.Faltings.RiemannRochConstruction
