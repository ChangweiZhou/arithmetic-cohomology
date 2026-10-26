import FaltingsRRActualFiniteSignedListUpNorm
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

/-- The existing actual-prime positivity consumer is one specialization of
that very recursion, not a different family or an extra positivity input. -/
theorem actualRROrderedUpNorm_pos
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (η : actualRRNormPacket C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)))
    (κ : ∀ i : Fin (primeHorizontalOrderedPoints C E σ).length,
      GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N
        ((primeHorizontalOrderedPoints C E σ).drop (i.val + 1)))
        ((primeHorizontalOrderedPoints C E σ)[i.val]).val → ℝ)
    (hκ : ∀ i x, x ≠ 0 → 0 < κ i x) :
    ∀ j x, x ≠ 0 → 0 <
      (primeHorizontalOrderedUpNorm C E σ hSmooth N hN η.val η.property.1 κ j).val x :=
  actualRRListUpNorm_pos C σ hSmooth N hN (primeHorizontalOrderedPoints C E σ) η κ hκ

@[reducible] def actualRROrderedUpNorm
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (η : actualRRNormPacket C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ))) :
    actualRRNormPacket C σ N := by
  let ss := primeHorizontalOrderedPoints C E σ
  have hss := (orderedIso% primeHorizontalOrderedPoints_nodup) C E σ
  let κ := fun i : Fin ss.length => coreNorm
    (actualRRDistinctSuffixPointCore C σ hSmooth P A hConnected N cN
      (ss.drop (i.val + 1)) ss[i.val] (by
        intro hm
        obtain ⟨j, hj, hji⟩ := List.mem_drop_iff_getElem.mp hm
        have hij : i.val + 1 + j = i.val := (List.Nodup.getElem_inj_iff hss).mp hji
        omega))
  let up := primeHorizontalOrderedUpNorm C E σ hSmooth N hN η.val η.property.1 κ
  let last : Fin (ss.length + 1) := ⟨ss.length, Nat.lt_succ_self _⟩
  have hlast : iteratedKernel (complexFibreMap C σ) N (ss.drop last.val) = N := by
    simp only [last, List.drop_length, iteratedKernel]
  let result : actualRRNormPacket C σ
      (iteratedKernel (complexFibreMap C σ) N (ss.drop last.val)) :=
    ⟨(up last).val, (up last).property,
      actualRROrderedUpNorm_pos C σ hSmooth E N hN η κ
        (fun i => ActualDoubleDownNorm.coreNorm_pos _) last⟩
  exact Eq.mp (congrArg (actualRRNormPacket C σ) hlast) result

#print axioms actualRRNormEqMp_pos
#print axioms actualRRListUpNorm_pos
#print axioms actualRROrderedUpNorm_pos
#print axioms actualRROrderedUpNorm
end FiniteSignedOrderedUpNorm
end ArithCoh.Faltings.RiemannRochConstruction
