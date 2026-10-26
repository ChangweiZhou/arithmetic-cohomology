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

namespace ArithCoh.Faltings.RiemannRochConstruction.FiniteSignedOrderedUpNorm

/-- A property of the existing dependent Fin.induction, proved with its
carriers and callback abstract, before inserting any geometric module. -/
theorem actualRRFinInduction_property
    {n : ℕ} {M : Fin (n + 1) → Sort _}
    (P : (j : Fin (n + 1)) → M j → Prop)
    (zero : M 0)
    (step : ∀ i : Fin n, M i.castSucc → M i.succ)
    (hzero : P 0 zero)
    (hstep : ∀ i ξ, P i.castSucc ξ → P i.succ (step i ξ)) :
    ∀ j, P j (Fin.induction zero step j) := by
  refine Fin.induction ?_ ?_
  · simpa only [Fin.induction_zero] using hzero
  · intro i hi
    simpa only [Fin.induction_succ] using
      hstep i (Fin.induction zero step i.castSucc) hi

end ArithCoh.Faltings.RiemannRochConstruction.FiniteSignedOrderedUpNorm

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

/-- The same equality-transport positivity argument used by the original
consumer, closed on abstract line carriers before any suffix is substituted. -/
theorem actualRRNormEqMp_pos
    (Q R : (complexFibre C σ).Modules) (e : Q = R)
    (η : {ν : pointLambda C σ Q → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x})
    (hη : ∀ x, x ≠ 0 → 0 < η.val x) :
    ∀ x, x ≠ 0 → 0 <
      (Eq.mp (congrArg
        (fun M : (complexFibre C σ).Modules =>
          {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) y, ν (c • y) = ‖c‖ * ν y})
        e) η).val x := by
  cases e
  exact hη

section PointUpReceiverReadback

-- Keep the existing norm opaque while exposing only its stored subtype wrapper.
attribute [local irreducible] pointUpNorm

/-- Read only the literal subtype value of the existing point-up receiver,
with its carrier and its two finite-dimensional proofs kept abstract. -/
private theorem actualRRPointUpReceiver_val
    (p : ComplexRationalPoint C σ) (M : (complexFibre C σ).Modules)
    (hM : LocallyRankOne M)
    (d0 : FiniteDimensional ℂ (pointH C σ M 0))
    (d1 : FiniteDimensional ℂ (pointH C σ M 1))
    (ξ : {ν : pointLambda C σ (twistDown p.val M) → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x})
    (κ : GeometricComplexPointFibre M p.val → ℝ) :
    letI : FiniteDimensional ℂ (pointH C σ M 0) := d0
    letI : FiniteDimensional ℂ (pointH C σ M 1) := d1
    ((orderedNorm% primeHorizontalOrderedPointUpNorm_receiver)
      C σ p M hM d0 d1 ξ κ).val = pointUpNorm C σ p M hM ξ.val κ := by
  originalPointUpReceiverValue

/-- Erase only the two numerical Fin-index transports of the original
callback. The input is arbitrary, so no recursive family is reduced here;
the norm-successor implementation remains opaque. -/
private theorem actualRRListFinSuccessor_eq
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i).val → ℝ)
    (i : Fin ss.length)
    (ξ : {ν : pointLambda C σ
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss i.castSucc.val) → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x}) :
    (orderedNorm% primeHorizontalListFinSuccessor) C σ hSmooth N hN ss κ i ξ =
      (orderedNorm% primeHorizontalListNormSuccessor) C σ hSmooth N hN ss i ξ (κ i) := by
  originalListFinSuccessorCompute

/-- Compute the existing callback on an arbitrary input, before substituting
any recursively constructed norm. Its original finite/rank/input-cast data
are unchanged, and the pointUpNorm implementation remains locally opaque. -/
theorem actualRRListFinSuccessor_val
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i).val → ℝ)
    (i : Fin ss.length)
    (ξ : {ν : pointLambda C σ
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss i.castSucc.val) → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x}) :
    letI : FiniteDimensional ℂ (pointH C σ
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1)) 0) :=
      (orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 0
    letI : FiniteDimensional ℂ (pointH C σ
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1)) 1) :=
      (orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 1
    ((orderedNorm% primeHorizontalListFinSuccessor)
      C σ hSmooth N hN ss κ i ξ).val =
      pointUpNorm C σ
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i)
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffix_locallyRankOne)
          C σ hSmooth N hN ss (i.val + 1))
        ((orderedNorm% primeHorizontalListInputNorm) C σ N ss i ξ).val (κ i) := by
  let p := (orderedNorm% primeHorizontalListSuffixPoint) C σ ss i
  let M := (orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1)
  let hM := (orderedNorm% primeHorizontalListSuffix_locallyRankOne)
    C σ hSmooth N hN ss (i.val + 1)
  letI : FiniteDimensional ℂ (pointH C σ M 0) :=
    (orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 0
  letI : FiniteDimensional ℂ (pointH C σ M 1) :=
    (orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 1
  let ξ' := (orderedNorm% primeHorizontalListInputNorm) C σ N ss i ξ
  have hcallback := actualRRListFinSuccessor_eq C σ hSmooth N hN ss κ i ξ
  originalListNormSuccessorAt hcallback
  have hreceiver := actualRRPointUpReceiver_val C σ p M hM
    ((orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 0)
    ((orderedNorm% primeHorizontalListSuffix_finite) C σ hSmooth N hN ss (i.val + 1) 1)
    ξ' (κ i)
  exact (congrArg
    (fun ζ : {ν : pointLambda C σ M → ℝ //
      ∀ (c : ℂ) y, ν (c • y) = ‖c‖ * ν y} => ζ.val) hcallback).trans hreceiver

end PointUpReceiverReadback

#print axioms actualRRFinInduction_property
#print axioms actualRRNormEqMp_pos
#print axioms actualRRPointUpReceiver_val
#print axioms actualRRListFinSuccessor_eq
#print axioms actualRRListFinSuccessor_val
end FiniteSignedOrderedUpNorm
end ArithCoh.Faltings.RiemannRochConstruction
