import RequestProject.RelativeCanonical.SectionFrameIso
import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
import RequestProject.TwistGeneration.ChartMapCore

/-!
# Coordinates normalized by the ACTUAL generating section of a line sheaf

The older lineCoordinatesOfRestrictionIso construction passes through
an equivalence with free sheaves, making it difficult to compare the
actual scalar coordinate of the genuine Cartier equation.

This independent construction takes an ACTUAL generator s of a
module sheaf F on an open U, plus the proved IsFrameOn s U.
Its coordinate at W⊆U is *definitionally the unique scalar r*
such that s_W multiplied by r equals the given section.
The necessary restriction law follows from the actual naturality
of F and is not supplied as a field by the caller.

Consequently the inverse scalar coordinate of 1 is the ORIGINAL
restricted generator s_W, on every (not necessarily affine) open W.
The transition coefficient between two such frames is characterized
by an exact equality of actual sheaf sections:
  g_pq • s_p|W = s_q|W.
This avoids the formerly open normalization comparison between
arbitrary free-rank coordinate functors and literal Cartier ideals.

These lemmas are generic, but their application in the Faltings
branch will be to the TRUE original section ideals and product.
Source-only; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (F : X.Modules)
    (U : X.Opens) (s : Γ(F,U))
    (hs : Scheme.Modules.IsFrameOn s U)

/-- The actual scalar coordinates furnished by a generating section.
No abstract basis or restriction isomorphism is introduced here. -/
def generatingSectionTrivialOn : ModuleTrivialOn F U where
  e W hW := (sectionFrameCoordinates F U s hs W hW).symm
  res W W' hW h x := by
    let e := sectionFrameCoordinates F U s hs W hW
    let e' := sectionFrameCoordinates F U s hs W' (h.trans hW)
    apply e'.injective
    change e' (e'.symm (F.presheaf.map (homOfLE h).op x)) = _
    rw [e'.apply_symm_apply]
    change (F.presheaf.map (homOfLE h).op x) =
      (resO h (e.symm x)) •
        F.presheaf.map (homOfLE (h.trans hW)).op s
    have hrestr :
        F.presheaf.map (homOfLE h).op
          (F.presheaf.map (homOfLE hW).op s) =
        F.presheaf.map (homOfLE (h.trans hW)).op s := by
      rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
      rfl
    rw [← hrestr]
    change F.presheaf.map (homOfLE h).op x =
      X.presheaf.map (homOfLE h).op (e.symm x) •
        F.presheaf.map (homOfLE h).op
          (F.presheaf.map (homOfLE hW).op s)
    rw [← F.map_smul]
    change F.presheaf.map (homOfLE h).op x =
      F.presheaf.map (homOfLE h).op (e (e.symm x))
    rw [e.apply_symm_apply]

/-- Scalar 1 in the generator-normalized frame is the ORIGINAL
restricted generating section, not a basis chosen elsewhere. -/
theorem generatingSectionTrivialOn_symm_one
    (W : X.Opens) (hW : W ≤ U) :
    ((generatingSectionTrivialOn F U s hs).e W hW).symm 1 =
      F.presheaf.map (homOfLE hW).op s := by
  change sectionFrameCoordinates F U s hs W hW 1 =
    F.presheaf.map (homOfLE hW).op s
  change (1 : Γ(X,W)) • F.presheaf.map (homOfLE hW).op s = _
  rw [one_smul]

/-- The transition between TWO actual generating-section
frames multiplies the first restricted generator into
the second restricted generator, on EVERY common subopen.
This is the literal normalization required for Cartier
multiplication; no affine-localization assumption. -/
theorem generatingSectionTransition_mul_generator
    {V : X.Opens} (t : Γ(F,V))
    (ht : Scheme.Modules.IsFrameOn t V)
    (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    lineTransition
      (generatingSectionTrivialOn F U s hs)
      (generatingSectionTrivialOn F V t ht) W hWU hWV •
      F.presheaf.map (homOfLE hWU).op s =
      F.presheaf.map (homOfLE hWV).op t := by
  let ep := sectionFrameCoordinates F U s hs W hWU
  let eq := sectionFrameCoordinates F V t ht W hWV
  change (ep.symm (eq (1 : Γ(X,W)))) •
    F.presheaf.map (homOfLE hWU).op s =
    F.presheaf.map (homOfLE hWV).op t
  calc
    (ep.symm (eq (1 : Γ(X,W)))) •
        F.presheaf.map (homOfLE hWU).op s =
        ep (ep.symm (eq 1)) := rfl
    _ = eq 1 := ep.apply_symm_apply _
    _ = F.presheaf.map (homOfLE hWV).op t := by
      change (1 : Γ(X,W)) • F.presheaf.map (homOfLE hWV).op t = _
      rw [one_smul]

end ArithCoh.RelativeCanonical
