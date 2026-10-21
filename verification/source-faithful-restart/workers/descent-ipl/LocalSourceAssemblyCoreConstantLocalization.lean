import LocalSourceAssemblyOriginalFunctionClosure
import ActualOriginalThetaNativeConstants

/-! Restrict the SAME original whole-core closure localization to its actual
algebraic constants, then factor through the ALREADY CONSTRUCTED native p-adic
constant embedding. Algebraicity forces the factorization; no new independent
constant localization, arithmetic-projection bundle, or root choice is input.
The elementary factorization proof is the original saved LocalizationConstants
proof, on the current actual source types (that old file has stale interfaces).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreConstantLocalization

open Iut.Anabelian NumberField IntermediateField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers ActualOriginalAllLogDiagramVerticesCoric
open ActualOriginalThetaNativeConstants LocalSourceAssemblyOriginalFunctionClosure

section Factorization
variable {F C P M : Type*} [Field F] [Field C] [Field P] [Field M]
  [Algebra F C] [Algebra F P] [Algebra F M]
  [Algebra.IsAlgebraic F C] [IsAlgClosed P]

private def factorConstants (c : P →ₐ[F] M) (g : C →ₐ[F] M) : C →ₐ[F] P := by
  let hs : ∀ x : C, ((minpoly F x).map (algebraMap F c.fieldRange)).Splits := fun x => by
    have hc : c.equivFieldRange.toRingEquiv.toRingHom.comp (algebraMap F P) =
        algebraMap F c.fieldRange := RingHom.ext fun a => c.equivFieldRange.commutes a
    simpa only [Polynomial.map_map, hc] using
      (IsAlgClosed.splits ((minpoly F x).map (algebraMap F P))).map c.equivFieldRange.toRingHom
  let g' := (IntermediateField.algHomEquivAlgHomOfSplits M c.fieldRange hs).symm g
  exact c.equivFieldRange.symm.toAlgHom.comp g'

private theorem factorConstants_value (c : P →ₐ[F] M) (g : C →ₐ[F] M) (x : C) :
    c (factorConstants c g x) = g x := by
  let hs : ∀ x : C, ((minpoly F x).map (algebraMap F c.fieldRange)).Splits := fun x => by
    have hc : c.equivFieldRange.toRingEquiv.toRingHom.comp (algebraMap F P) =
        algebraMap F c.fieldRange := RingHom.ext fun a => c.equivFieldRange.commutes a
    simpa only [Polynomial.map_map, hc] using
      (IsAlgClosed.splits ((minpoly F x).map (algebraMap F P))).map c.equivFieldRange.toRingHom
  let g' := (IntermediateField.algHomEquivAlgHomOfSplits M c.fieldRange hs).symm g
  exact congrArg Subtype.val (c.equivFieldRange.apply_symm_apply (g' x))

end Factorization

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "F" => WholeField D
local notation "C" => AlgebraicConstants h27 D S
local notation "P" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
local notation "M" => FunctionClosure h27 D w

/-- Restriction of the ONE original whole function-closure map, before quotients. -/
def globalConstantValue : C →+* M :=
  (sourceClosureValue h27 D S w).comp (algebraMap C (Closure h27 D S))

private theorem globalConstantValue_constants (a : F) :
    globalConstantValue h27 D S w (algebraMap F C a) =
      functionFieldBase h27 D w (finiteValue D w a) := by
  change sourceClosureValue h27 D S w
    (algebraMap C (Closure h27 D S) (algebraMap F C a)) = _
  rw [← IsScalarTower.algebraMap_apply F C (Closure h27 D S), sourceClosureValue_constants]

private abbrev nativeAlgebra : Algebra F P :=
  (ActualOriginalAllLogDiagramVerticesFields.closureValue D w).toAlgebra
private abbrev functionAlgebra : Algebra F M :=
  ((nativeConstants h27 D w).comp
    (ActualOriginalAllLogDiagramVerticesFields.closureValue D w)).toAlgebra

private def nativeConstantEmbedding :
    letI : Algebra F P := nativeAlgebra h27 D w
    letI : Algebra F M := functionAlgebra h27 D w
    P →ₐ[F] M := by
  letI : Algebra F P := nativeAlgebra h27 D w
  letI : Algebra F M := functionAlgebra h27 D w
  exact { nativeConstants h27 D w with commutes' := fun _ => rfl }

private def globalConstantEmbedding :
    letI : Algebra F M := functionAlgebra h27 D w
    C →ₐ[F] M := by
  letI : Algebra F M := functionAlgebra h27 D w
  refine { toRingHom := globalConstantValue h27 D S w, commutes' := ?_ }
  intro a
  change globalConstantValue h27 D S w (algebraMap F C a) =
    nativeConstants h27 D w
      (ActualOriginalAllLogDiagramVerticesFields.closureValue D w a)
  rw [globalConstantValue_constants]
  exact (nativeConstants_preserves h27 D w (finiteValue D w a)).symm

/-- The resulting constant map is FORCED by the same whole-core localization
and fixed native constant embedding, not chosen separately per root or label. -/
def constantLocalization : C →+* P := by
  letI : Algebra F P := nativeAlgebra h27 D w
  letI : Algebra F M := functionAlgebra h27 D w
  exact (factorConstants (nativeConstantEmbedding h27 D w)
    (globalConstantEmbedding h27 D S w)).toRingHom

/-- The full original square, in the literal source function closure. -/
theorem constantLocalization_value (a : C) :
    nativeConstants h27 D w (constantLocalization h27 D S w a) =
      globalConstantValue h27 D S w a := by
  letI : Algebra F P := nativeAlgebra h27 D w
  letI : Algebra F M := functionAlgebra h27 D w
  exact factorConstants_value (nativeConstantEmbedding h27 D w)
    (globalConstantEmbedding h27 D S w) a

theorem constantLocalization_whole (a : F) :
    constantLocalization h27 D S w (algebraMap F C a) =
      ActualOriginalAllLogDiagramVerticesFields.closureValue D w a := by
  letI : Algebra F P := nativeAlgebra h27 D w
  letI : Algebra F M := functionAlgebra h27 D w
  exact (factorConstants (nativeConstantEmbedding h27 D w)
    (globalConstantEmbedding h27 D S w)).commutes a

/-- All original constant radical markings retain their equations, jointly. -/
theorem constantLocalization_root (n : ℕ) (a : C) (x : F)
    (ha : a ^ n = algebraMap F C x) :
    constantLocalization h27 D S w a ^ n =
      ActualOriginalAllLogDiagramVerticesFields.closureValue D w x := by
  rw [← map_pow, ha, constantLocalization_whole]

def unitLocalization : Cˣ →* Pˣ := Units.map (constantLocalization h27 D S w)

end Iut.SourceFaithful.LocalSourceAssemblyCoreConstantLocalization

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreConstantLocalization.constantLocalization_value
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreConstantLocalization.constantLocalization_whole
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreConstantLocalization.constantLocalization_root
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreConstantLocalization.unitLocalization
