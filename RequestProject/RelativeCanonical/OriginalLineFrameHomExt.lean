import RequestProject.RelativeCanonical.PullbackUnit

/-! Global sections detect maps out of an actually trivialized line. This
uses its given unit frame, not an additional module-rank-frame premise. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace ArithCoh.RelativeCanonical

/-- A morphism out of the structure module is determined by its value on
one in the global section ring. -/
theorem unitHom_ext_top_one {X : Scheme.{0}} {N : X.Modules}
    {p q : SheafOfModules.unit X.ringCatSheaf ⟶ N}
    (h : Scheme.Modules.Hom.app p ⊤ (1 : Γ(X, ⊤)) = Scheme.Modules.Hom.app q ⊤ (1 : Γ(X, ⊤))) : p = q := by
  apply N.unitHomEquiv.injective
  apply Subtype.ext
  funext V
  let i : op (⊤ : X.Opens) ⟶ V :=
    (homOfLE (show V.unop ≤ ⊤ from le_top)).op
  have hp := (N.unitHomEquiv p).property i
  have hq := (N.unitHomEquiv q).property i
  have htop : (N.unitHomEquiv p).val (op ⊤) =
      (N.unitHomEquiv q).val (op ⊤) := h
  exact hp.symm.trans
    ((congrArg ((N.val.presheaf ⋙ forget _).map i) htop).trans hq)

/-- Equality on global sections detects morphisms from a line equipped
with an actual structure-module frame. -/
theorem lineFrame_hom_ext_top {X : Scheme.{0}} {M N : X.Modules}
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf) {p q : M ⟶ N}
    (h : ∀ s : Γ(M, ⊤), Scheme.Modules.Hom.app p ⊤ s = Scheme.Modules.Hom.app q ⊤ s) : p = q := by
  apply (cancel_epi e.inv).mp
  apply unitHom_ext_top_one
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
    h (Scheme.Modules.Hom.app e.inv ⊤ (1 : Γ(X, ⊤)))

end ArithCoh.RelativeCanonical
