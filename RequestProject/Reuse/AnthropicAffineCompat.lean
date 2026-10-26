module

/-
Copyright (c) 2021, 2024 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib LICENSE.
Two compatibility lemmas for the licensed Anthropic proof extraction.
Their statements come from Mathlib commit db584cd6d46c92f209a44c0f1c829460d327499d,
AlgebraicGeometry/Morphisms/Affine.lean and AlgebraicGeometry/Restrict.lean.
Modified 2026-10-09: use the existing Lean4.28 affine-diagram preservation and
restriction arrow isomorphism directly. No new scheme geometry is assumed.
-/
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public section

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

lemma isPushout_appTop_of_isPullback
    {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (h : IsPullback fst snd f g) :
    IsPushout f.appTop g.appTop fst.appTop snd.appTop := by
  letI : ∀ j, IsAffine ((cospan f g).obj j) := fun j => by
    cases j with
    | none => change IsAffine Z; infer_instance
    | some j =>
      cases j with
      | left => change IsAffine X; infer_instance
      | right => change IsAffine Y; infer_instance
  exact (IsPullback.map Scheme.Γ.rightOp h).unop.flip

lemma Scheme.Hom.resLE_app_top
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V e).app ⊤ = U.topIso.hom ≫ f.appLE U V e ≫ V.topIso.inv := by
  rw [← cancel_mono V.topIso.hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    (arrowResLEAppIso f U V e).hom.w.symm

end AlgebraicGeometry
