import RequestProject.RelativeCanonical.AffineFreeFrameCoordinates

/-! Literal affine scalar coordinates of an actual tilde morphism. -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable (R : CommRingCat.{0})

/-- An actual scalar-module morphism acts on global structure sections by
its literal module map, under the canonical `ΓSpecIso`. -/
theorem tilde_scalar_map_top
    (q : ModuleCat.of R R ⟶ ModuleCat.of R R) (s : Γ(Spec R, ⊤)) :
    ((tilde.functor R).map q).app ⊤ s =
      (Scheme.ΓSpecIso R).inv (q ((Scheme.ΓSpecIso R).hom s)) := by
  have hq := congrArg (fun z => z ((Scheme.ΓSpecIso R).hom s))
    (tilde.toOpen_map_app q ⊤)
  change ((tilde.functor R).map q).app ⊤
      ((Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom s)) =
    (Scheme.ΓSpecIso R).inv (q ((Scheme.ΓSpecIso R).hom s)) at hq
  simpa only [Iso.hom_inv_id_apply] using hq

/-- The same normalization with the canonical affine coordinate on both
sides, so no choice of scalar transport remains. -/
theorem tilde_scalar_map_top_affine
    (q : ModuleCat.of R R ⟶ ModuleCat.of R R) (s : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso R).hom (((tilde.functor R).map q).app ⊤ s) =
      q ((Scheme.ΓSpecIso R).hom s) := by
  rw [tilde_scalar_map_top, Iso.inv_hom_id_apply]

end ArithCoh.RelativeCanonical
