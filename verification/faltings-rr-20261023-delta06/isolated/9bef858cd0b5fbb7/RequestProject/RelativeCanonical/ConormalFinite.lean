module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Finiteness.Basic

/-! Finiteness of the actual conormal module of a finitely generated ideal.
Regularity will supply freeness separately; this theorem does not confuse the two. -/
@[expose] public section
noncomputable section
namespace ArithCoh.RelativeCanonical
variable {B : Type*} [CommRing B]

theorem conormal_finite_of_fg (I : Ideal B) (hI : I.FG) :
    Module.Finite (B ⧸ I) I.Cotangent := by
  haveI : Module.Finite B I := Module.Finite.iff_fg.mpr hI
  haveI : Module.Finite B I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  exact Module.Finite.of_restrictScalars_finite B (B ⧸ I) I.Cotangent

end ArithCoh.RelativeCanonical
