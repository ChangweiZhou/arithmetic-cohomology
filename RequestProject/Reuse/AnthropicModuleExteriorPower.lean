/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from Definitions/Def_AlgebraicGeometry_ModulesDet.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 7b27ea33b176eb2fb41789c6636758cdfb2dfb89.
Modified 2026-10-09: narrowed imports to the selected local source closure.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
module

public import RequestProject.Reuse.AnthropicPresheafExteriorPower
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u})

noncomputable abbrev presheafExteriorPower (n : ℕ) : X.PresheafOfModules ⥤ X.PresheafOfModules :=
  _root_.PresheafOfModules.exteriorPowerFunctor X.sheaf.val n

noncomputable def exteriorPower (n : ℕ) : X.Modules ⥤ X.Modules :=
  Modules.toPresheafOfModules X ⋙ presheafExteriorPower X n ⋙
    _root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)

variable {X} in

noncomputable abbrev det (n : ℕ) (M : X.Modules) : X.Modules := (exteriorPower X n).obj M

variable {X} in
@[simp] lemma exteriorPower_obj (n : ℕ) (M : X.Modules) :
    (exteriorPower X n).obj M =
      (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
        ((presheafExteriorPower X n).obj M.val) := rfl

end AlgebraicGeometry.Scheme.Modules

