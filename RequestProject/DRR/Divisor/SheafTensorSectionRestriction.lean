module

public import RequestProject.DRR.Divisor.NestedTensorLocalSections

/-!
# Restriction naturality of genuine sheafified tensor-unit sections

The local-to-global stage of the double-Cartier kernel comparison must
restrict arbitrary sections of actual sheafTensor objects to smaller
line-bundle trivializing opens. These restrictions are NOT identities
on raw presheaf tensor products: they pass through the actual unit of
the sheafification adjunction.

This module extracts the original restriction-naturality square for
the genuine `sheafTensorSection` from the naturality of that SAME unit,
and the ordinary restriction square for an actual O_X-sheaf morphism.
It does not assume tensor-section surjectivity on an arbitrary open
(the repository only proves the required surjectivity LOCALLY).

These are independent mathematical steps toward the global
`originalNestedIdealAction_exchange_pure` sheaf descent, not
a conditional CUBE theorem or a free comparison scalar.

Lean source candidate, with NO compilation or axiom audit performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- Restricting the image of an ORIGINAL pure tensor under the genuine
sheafTensor unit equals the image of its two actual restricted sections.
The proof is the NATURALITY SQUARE of the original sheafification unit,
not a global tensor-section surjectivity assertion. -/
theorem sheafTensorSection_restrict
    (F G : X.Modules) {V W : X.Opens} (hVW : V ≤ W)
    (x : Γ(F, W)) (y : Γ(G, W)) :
    (sheafTensor F G).presheaf.map (homOfLE hVW).op
      (sheafTensorSection F G W
        (x ⊗ₜ[Γ(X,W)] y)) =
    sheafTensorSection F G V
      ((F.presheaf.map (homOfLE hVW).op x) ⊗ₜ[Γ(X,V)]
        (G.presheaf.map (homOfLE hVW).op y)) := by
  let P := PresheafOfModules.Monoidal.tensorObj
    (R := X.presheaf) F.val G.val
  let eta := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).unit.app P
  have h := congrArg (fun f => f (x ⊗ₜ[Γ(X,W)] y))
    (eta.naturality (homOfLE hVW).op)
  simpa only [ConcreteCategory.comp_apply,
    PresheafOfModules.Monoidal.tensorObj_map_tmul] using h.symm

/-- Actual sheaf-module morphisms commute with original restriction
of original module sections. This lemma is used on BOTH sides of the
intended global double-kernel inclusion square. -/
theorem originalModuleHom_restrict
    {F G : X.Modules} (f : F ⟶ G)
    {V W : X.Opens} (hVW : V ≤ W) (x : Γ(F,W)) :
    G.presheaf.map (homOfLE hVW).op (f.app W x) =
      f.app V (F.presheaf.map (homOfLE hVW).op x) := by
  have h := congrArg (fun a => a x)
    (f.val.naturality (homOfLE hVW).op)
  simpa only [ConcreteCategory.comp_apply] using h.symm

end ArithCoh.DRR.Divisor
