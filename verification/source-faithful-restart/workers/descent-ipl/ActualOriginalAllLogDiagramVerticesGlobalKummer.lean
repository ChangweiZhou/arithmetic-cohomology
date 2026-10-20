import SourceThetaDataCarrier
import ActualOriginalAllLogDiagramVerticesCoric
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Exact earlier global core/constant-field Kummer interface

IUT I Example5.1(i), pp123–124; II4.7(i),(iii)/4.8. The arithmetic projection
is an EXPLICIT earlier source input on the genuine pointed core cover group,
with its action pinned on EVERY actual rational-function-field automorphism.
It is not an arbitrary group named pi1, and does not assume a q comparison.
The native WHOLE Fmod field/unit embedding and its fixedness are derived.

No inhabitant of this reconstruction input is asserted. The joint labeled
localization/actual Lambda/log diagram is not part of the input or concluded.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesGlobalKummer
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore ActualOriginalAllLogDiagramVerticesCoreCovers
open ActualOriginalAllLogDiagramVerticesCoric
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (S : CoreDescent h27 D)

abbrev ConstantGalois := AlgebraicConstants h27 D S ≃ₐ[WholeField D] AlgebraicConstants h27 D S

instance constantsTorsionFree :
    Module.IsTorsionFree (WholeField D) (AlgebraicConstants h27 D S) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap (WholeField D) (AlgebraicConstants h27 D S)).injective

instance constantsNormal : Normal (WholeField D) (AlgebraicConstants h27 D S) := by
  letI : IsAlgClosure (WholeField D) (AlgebraicConstants h27 D S) :=
    algebraicClosure.isAlgClosure (WholeField D) (Closure h27 D S)
  exact IsAlgClosure.normal _ _

/-- The rational field automorphisms really restrict to the algebraic constants. -/
def restrictBase : RationalGalois h27 D S →*
    (Closure h27 D S ≃ₐ[WholeField D] Closure h27 D S) where
  toFun sigma := sigma.restrictScalars (WholeField D)
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

/-- Native constant-field action, derived by actual restriction to the normal subfield. -/
def rationalConstantAction : RationalGalois h27 D S →* ConstantGalois h27 D S :=
  (AlgEquiv.restrictNormalHom (AlgebraicConstants h27 D S)).comp (restrictBase h27 D S)

@[simp] theorem rationalConstantAction_value (sigma : RationalGalois h27 D S)
    (a : AlgebraicConstants h27 D S) :
    (rationalConstantAction h27 D S sigma a : Closure h27 D S) = sigma (a : Closure h27 D S) :=
by
  change algebraMap (AlgebraicConstants h27 D S) (Closure h27 D S)
      ((sigma.restrictScalars (WholeField D)).restrictNormal (AlgebraicConstants h27 D S) a) =
    (sigma.restrictScalars (WholeField D))
      (algebraMap (AlgebraicConstants h27 D S) (Closure h27 D S) a)
  exact (sigma.restrictScalars (WholeField D)).restrictNormal_commutes _ a

/-- Exact earlier global arithmetic-restriction input. Its whole rational square is pinned. -/
def GlobalArithmeticProjection :=
  {r : CorePi1 h27 D S →* ConstantGalois h27 D S //
    Continuous r ∧ r.comp (rationalToCore h27 D S) = rationalConstantAction h27 D S}

variable (A : GlobalArithmeticProjection h27 D S)

/-- The source input acts by the actual function-field action on EVERY constant value. -/
theorem projection_rational_value (sigma : RationalGalois h27 D S)
    (a : AlgebraicConstants h27 D S) :
    (A.val (rationalToCore h27 D S sigma) a : Closure h27 D S) = sigma a := by
  have h := DFunLike.congr_fun A.property.2 sigma
  change A.val (rationalToCore h27 D S sigma) = rationalConstantAction h27 D S sigma at h
  rw [h,rationalConstantAction_value]

/-- This input is unique once the genuine rational-to-core comparison is known onto.
The onto statement is an earlier Galois-category theorem, not a comparison bound. -/
theorem projection_unique (hquot : Function.Surjective (rationalToCore h27 D S))
    (B : GlobalArithmeticProjection h27 D S) : A.val = B.val := by
  apply MonoidHom.ext
  intro g
  obtain ⟨sigma,rfl⟩ := hquot g
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  rw [projection_rational_value h27 D S A,projection_rational_value h27 D S B]

/-- Native WHOLE global field, inside the algebraic constants of THIS actual core. -/
def wholeFieldEmbedding : WholeField D →+* AlgebraicConstants h27 D S := algebraMap _ _

theorem wholeFieldEmbedding_injective : Function.Injective (wholeFieldEmbedding h27 D S) :=
  (wholeFieldEmbedding h27 D S).injective

@[simp] theorem wholeField_fixed (g : CorePi1 h27 D S) (a : WholeField D) :
    A.val g (wholeFieldEmbedding h27 D S a) = wholeFieldEmbedding h27 D S a :=
  (A.val g).commutes a

def wholeUnitEmbedding : (WholeField D)ˣ →* (AlgebraicConstants h27 D S)ˣ :=
  Units.map (wholeFieldEmbedding h27 D S)

/-- The action is the actual field-automorphism action, with no imposed triviality. -/
def unitAction : CorePi1 h27 D S →* MulAut (AlgebraicConstants h27 D S)ˣ where
  toFun g := Units.mapEquiv (A.val g).toMulEquiv
  map_one' := MulEquiv.ext fun x => Units.ext (by
    change A.val 1 (x : AlgebraicConstants h27 D S) = x
    rw [map_one]; rfl)
  map_mul' g k := MulEquiv.ext fun x => Units.ext (by
    change A.val (g*k) (x : AlgebraicConstants h27 D S) = A.val g (A.val k x)
    rw [map_mul]; rfl)

@[simp] theorem wholeUnits_fixed (g : CorePi1 h27 D S) (a : (WholeField D)ˣ) :
    unitAction h27 D S A g (wholeUnitEmbedding h27 D S a) = wholeUnitEmbedding h27 D S a := by
  apply Units.ext
  exact wholeField_fixed h27 D S A g (a : WholeField D)
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesGlobalKummer
