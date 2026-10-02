module

public import RequestProject.TwistGeneration.ProjectiveCoefficientSheaf

/-! The ordinary tensor presheaf itself is a sheaf for finite projective coefficients. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))
  (F : X.Modules) (P : Type) [AddCommGroup P] [Module R P]

/-- The ordinary presheaf `W ↦ P ⊗_R Γ(W,F)`, with tensorized actual restrictions. -/
def projectiveTensorPresheaf : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj W := AddCommGrpCat.of (P ⊗[R] RSec (baseAction φ F) W.unop)
  map i := AddCommGrpCat.ofHom ((rres (baseAction φ F) i.unop.le).lTensor P).toAddMonoidHom
  map_id W := by
    ext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p s =>
      change p ⊗ₜ[R] (rres (baseAction φ F) le_rfl s) = p ⊗ₜ[R] s
      rw [rres_apply, sres_refl]
    | add a b ha hb => simp only [map_add, ha, hb]
  map_comp i j := by
    ext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p s =>
      change p ⊗ₜ[R] (rres (baseAction φ F) _ s) =
        p ⊗ₜ[R] (rres (baseAction φ F) _ (rres (baseAction φ F) _ s))
      simp only [rres_apply, sres_sres]
    | add a b ha hb => simp only [map_add, ha, hb]

variable [Module.Finite R P] [Module.Projective R P]

/-- The actual tensor presheaf is naturally isomorphic to the actual coefficient sheaf. -/
def projectiveTensorPresheafIso : projectiveTensorPresheaf φ F P ≅
    (modAb (projectiveCoefficient φ F P)).val :=
  NatIso.ofComponents
    (fun W => (projectiveCoefficientTensorSections φ F P W.unop).toAddEquiv.toAddCommGrpIso)
    (fun i => by
      ext t
      exact (projectiveCoefficientTensorSections_restrict φ F P i.unop.le t).symm)

/-- Finite projectivity proves sheafness of the tensor presheaf; it is not assumed. -/
theorem projectiveTensorPresheaf_isSheaf : (projectiveTensorPresheaf φ F P).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (projectiveTensorPresheafIso φ F P).symm
    (modAb (projectiveCoefficient φ F P)).cond

end ArithCoh.TwistGeneration
