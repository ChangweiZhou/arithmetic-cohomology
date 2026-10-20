import CollapsedHull
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Tactic.NormNum

/-!
# A structural test of the fixed-gluing reconstruction route

This is a schematic category-theoretic experiment, not an implementation of
IUT's categories or an assertion that its upstream theorems have these types.
`C` may stand for formal objects after the prescribed indeterminacies. Nothing
requires an actual algorithm output with exactly the native q-degree.

The distinction tested here is between reconstructing a theta object and
recovering the native q object in the *same formal category*. The latter is a
precise sufficient hypothesis for transporting the fixed gluing. It has not
been proved for genuine IUT objects. The finite example at the end diagnoses
a weaker abstract statement only; it is not a counterexample to IUT or ABC.
-/

namespace IutPaperRoute

open CategoryTheory

universe u v u' v' u'' v''

section Structural

variable {C : Type u} [Category.{v} C]
variable {B : Type u'} [Category.{v'} B]

/-- The original gluing is fixed. Recovery is up to isomorphism in the formal
category, and the reconstruction functor carries that particular gluing. -/
def recoveredGluing (F : C ⥤ B) (R : B ⥤ C) {theta q : C}
    (glue : F.obj theta ≅ F.obj q)
    (thetaRecovery : R.obj (F.obj theta) ≅ theta)
    (qRecovery : R.obj (F.obj q) ≅ q) : theta ≅ q :=
  thetaRecovery.symm ≪≫ R.mapIso glue ≪≫ qRecovery

/-- A functorial inverse on the entire formal category supplies both endpoint
recoveries. Applying a theta-only inverse to a native q object is not licensed
unless that object belongs to this same domain and this component is supplied. -/
def recoveredGluingOfUnit (F : C ⥤ B) (R : B ⥤ C)
    (recovery : F ⋙ R ≅ 𝟭 C) {theta q : C}
    (glue : F.obj theta ≅ F.obj q) : theta ≅ q :=
  recoveredGluing F R glue (recovery.app theta) (recovery.app q)

/-- Membership in a formal family is unchanged on replacing an object by an
isomorphic object. This is a predicate on objects, not a chosen representative. -/
def IsoSaturated (A : Set C) : Prop :=
  ∀ {X Y : C}, X ∈ A → (X ≅ Y) → Y ∈ A

/-- A structural bridge: if reconstruction really recovers the native q object,
then any iso-saturated reconstructed family containing theta also contains q. -/
theorem fixed_gluing_family_contains_q (F : C ⥤ B) (R : B ⥤ C)
    {theta q : C} {A : Set C} (hA : IsoSaturated A) (htheta : theta ∈ A)
    (glue : F.obj theta ≅ F.obj q)
    (thetaRecovery : R.obj (F.obj theta) ≅ theta)
    (qRecovery : R.obj (F.obj q) ≅ q) : q ∈ A :=
  hA htheta (recoveredGluing F R glue thetaRecovery qRecovery)

/-- The weak fibre agrees with the isomorphism class of a reconstruction only
when the relevant native recovery component is available. -/
theorem weak_fibre_iff_reconstructed_iso (F : C ⥤ B) (R : B ⥤ C)
    (b : B) (X : C) (weakRecovery : F.obj (R.obj b) ≅ b)
    (nativeRecovery : R.obj (F.obj X) ≅ X) :
    Nonempty (F.obj X ≅ b) ↔ Nonempty (X ≅ R.obj b) := by
  constructor
  · rintro ⟨glue⟩
    exact ⟨nativeRecovery.symm ≪≫ R.mapIso glue⟩
  · rintro ⟨strongIso⟩
    exact ⟨F.mapIso strongIso ≪≫ weakRecovery⟩

/-- A coarse degree reading is defined only at the formal endpoint. Its values
are collapsed hull classes, not the raw native theta and q pilot volumes. -/
structure CoarseReadout (bound : ℝ) where
  value : C → Collapse (Set.Iic bound)
  iso_eq : ∀ {X Y : C}, (X ≅ Y) → value X = value Y

/-- Conditional numerical consequence of a *structural* recovery theorem.
No equality of the original theta and q native log-volumes is assumed.
No actual algorithm output with degree `qDegree` is assumed. -/
theorem comparison_of_fixed_gluing_recovery (F : C ⥤ B) (R : B ⥤ C)
    {theta q : C} (bound qDegree : ℝ) (readout : CoarseReadout (C := C) bound)
    (glue : F.obj theta ≅ F.obj q)
    (thetaRecovery : R.obj (F.obj theta) ≅ theta)
    (qRecovery : R.obj (F.obj q) ≅ q)
    (hThetaHull : readout.value theta = degreeClass bound bound)
    (hQNative : readout.value q = degreeClass bound qDegree) :
    qDegree ≤ bound := by
  apply (pilot_class_iff_bound bound qDegree).mp
  rw [← hQNative, ← hThetaHull]
  exact (readout.iso_eq (recoveredGluing F R glue thetaRecovery qRecovery)).symm

/-- Descent is needed *before* using the fixed prime-strip gluing. A Theta-link
in `B` is not presumed to lift to an isomorphism of the richer inputs `P`.
The natural isomorphism has exactly the categorical shape of descent in the
source's section 3.9; the genuine functors and this isomorphism remain inputs. -/
def descendedFixedGluing {P : Type u''} [Category.{v''} P]
    (forget : P ⥤ B) (original : P ⥤ C) (descended : B ⥤ C)
    (descent : original ≅ forget ⋙ descended) (p : P) {b : B}
    (glue : forget.obj p ≅ b) : original.obj p ≅ descended.obj b :=
  descent.app p ≪≫ descended.mapIso glue

/-- A closer structural blueprint: descend the theta construction to weak
input, use the original fixed gluing there, then recover the native q object
in the formal endpoint category. No lifting of the Theta-link to the richer
input groupoid is required. The native recovery is not established here. -/
theorem comparison_of_descent_and_native_recovery
    {P : Type u''} [Category.{v''} P]
    (forget : P ⥤ B) (original : P ⥤ C) (descended : B ⥤ C)
    (descent : original ≅ forget ⋙ descended) (p : P) {b : B} {q : C}
    (glue : forget.obj p ≅ b) (nativeRecovery : descended.obj b ≅ q)
    (bound qDegree : ℝ) (readout : CoarseReadout (C := C) bound)
    (hThetaHull : readout.value (original.obj p) = degreeClass bound bound)
    (hQNative : readout.value q = degreeClass bound qDegree) :
    qDegree ≤ bound := by
  apply (pilot_class_iff_bound bound qDegree).mp
  rw [← hQNative, ← hThetaHull]
  exact (readout.iso_eq
    (descendedFixedGluing forget original descended descent p glue ≪≫ nativeRecovery)).symm

end Structural

namespace OneSidedDiagnostic

/-! The strong category has two distinguishable objects; forgetting remembers
only one weak object. Reconstruction picks theta. This is deliberately too
coarse to model IUT geometry, but satisfies the stated weaker logical tests. -/

abbrev Strong := Discrete Bool
abbrev Weak := Discrete Unit

def theta : Strong := ⟨true⟩
def q : Strong := ⟨false⟩
def weak : Weak := ⟨()⟩

def forget : Strong ⥤ Weak := Discrete.functor (fun _ => weak)
def reconstruct : Weak ⥤ Strong := Discrete.functor (fun _ => theta)

def fixedGlue : forget.obj theta ≅ forget.obj q := Iso.refl weak
def weakRecovery : forget.obj (reconstruct.obj weak) ≅ weak := Iso.refl weak
def thetaRecovery : reconstruct.obj (forget.obj theta) ≅ theta := Iso.refl theta

def family : Set Strong := {X | X.as = true}

theorem theta_mem : theta ∈ family := rfl

theorem family_isoSaturated : IsoSaturated family := by
  intro X Y hX e
  change X.as = true at hX
  change Y.as = true
  exact (Discrete.eq_of_hom e.hom).symm.trans hX

theorem q_not_mem : q ∉ family := by
  simp [family, q]

theorem no_native_q_recovery :
    ¬ Nonempty (reconstruct.obj (forget.obj q) ≅ q) := by
  rintro ⟨e⟩
  have h := Discrete.eq_of_hom e.hom
  change true = false at h
  cases h

/-- Repeating a bounded family at every vertical label is shift invariant.
This alone does not imply that it contains the independently marked q. -/
theorem vertical_shift_invariant (m : ℤ) :
    (fun _ : ℤ => family) (m + 1) = (fun _ : ℤ => family) m := rfl

def degree (X : Strong) : ℝ := if X.as then -2 else -1

theorem family_degree_bound {X : Strong} (hX : X ∈ family) : degree X ≤ -2 := by
  change X.as = true at hX
  simp [degree, hX]

theorem native_q_exceeds_bound : ¬ degree q ≤ -2 := by
  norm_num [degree, q]

/-- A compiled countermodel to the *weakened abstract* reconstruction schema.
This does not assert that the genuine source theorems satisfy only that schema. -/
theorem one_sided_recovery_is_insufficient :
    Nonempty (forget.obj theta ≅ forget.obj q) ∧
    Nonempty (forget.obj (reconstruct.obj weak) ≅ weak) ∧
    Nonempty (reconstruct.obj (forget.obj theta) ≅ theta) ∧
    IsoSaturated family ∧ theta ∈ family ∧ q ∉ family ∧
    ¬ Nonempty (reconstruct.obj (forget.obj q) ≅ q) :=
  ⟨⟨fixedGlue⟩, ⟨weakRecovery⟩, ⟨thetaRecovery⟩,
    family_isoSaturated, theta_mem, q_not_mem, no_native_q_recovery⟩

end OneSidedDiagnostic

end IutPaperRoute
