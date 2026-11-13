module

public import RequestProject.Archimedean.ComplexFibrePointLineTransitions

/-!
# Transport of line frames along sheaf isomorphisms

Reduction of item (2) of `ForwardDeligneDualAssembly` to one sheaf isomorphism: any
isomorphism `e : F ≅ G` of module sheaves carries actual frames of `G` to actual frames of
`F` (`transportFrame`) with literally the same regular transitions
(`lineTransition_transportFrame`), hence, on X_σ, the same evaluated transitions
(`complexLineTransitionAt_transportFrame`). So an isomorphism
`complexLine C σ (omegaAdj C) ≅ (complexFibreMap C σ).kaehler` would transport the
coordinate-differential frames of `ComplexFibreCotangentSheafFrames` (whose evaluated
transitions are the chart derivatives) to frames of `complexLine (omegaAdj C)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Geom

namespace ArithCoh.Jorgenson.DeligneDualLine

section Transport

variable {X : Scheme.{0}} {F G : X.Modules}

/-- The section-level linear equivalence of a sheaf isomorphism. -/
def isoSections (e : F ≅ G) (W : X.Opens) : Γ(F, W) ≃ₗ[Γ(X, W)] Γ(G, W) :=
  ((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso e).toLinearEquiv

theorem isoSections_apply (e : F ≅ G) (W : X.Opens) (s : Γ(F, W)) :
    isoSections e W s = e.hom.app W s := rfl

/-- Frames of `G` transported to frames of `F` along `e : F ≅ G`. -/
def transportFrame (e : F ≅ G) {U : X.Opens} (A : ModuleTrivialOn G U) :
    ModuleTrivialOn F U where
  e W hW := (isoSections e W).trans (A.e W hW)
  res W W' hW h s := by
    change A.e W' _ (e.hom.app W' (F.presheaf.map (homOfLE h).op s)) =
      resO h (A.e W hW (e.hom.app W s))
    rw [← A.res W W' hW h]
    congr 1
    exact ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE h).op) s

/-- Transport preserves the regular transitions literally. -/
theorem lineTransition_transportFrame (e : F ≅ G) {U V : X.Opens} (A : ModuleTrivialOn G U)
    (B : ModuleTrivialOn G V) (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) :
    lineTransition (transportFrame e A) (transportFrame e B) W hU hV =
      lineTransition A B W hU hV := by
  unfold lineTransition transportFrame
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end Transport

section Fibre

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- On X_σ, transport preserves the evaluated transitions. -/
theorem complexLineTransitionAt_transportFrame {L : C.X.Modules}
    {G : (complexFibre C σ).Modules} (e : complexLine C σ L ≅ G)
    {U V : (complexFibre C σ).Opens} (A : ModuleTrivialOn G U) (B : ModuleTrivialOn G V)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) (hB : p.val default ∈ V) :
    complexLineTransitionAt C σ (transportFrame e A) (transportFrame e B) p hA hB =
      AffineSchemePoint.evaluatedLineTransition (complexFibreMap C σ) A B (U ⊓ V)
        inf_le_left inf_le_right (complexRationalPointLift C σ (U ⊓ V) p ⟨hA, hB⟩) := by
  unfold complexLineTransitionAt AffineSchemePoint.evaluatedLineTransition
  rw [lineTransition_transportFrame]

end Fibre

end ArithCoh.Jorgenson.DeligneDualLine
