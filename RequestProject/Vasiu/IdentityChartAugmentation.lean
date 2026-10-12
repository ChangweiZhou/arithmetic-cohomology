import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import RequestProject.Vasiu.SplitAugmentationConormal

/-! # The actual augmentation on an affine chart of a section

The structure map is `p.appLE`. The augmentation is the actual section map
on functions, followed by restriction along the specified equality of opens.
Their composite is the identity because the geometric section is a section.

For a quasi-compact section the augmentation kernel is the actual ideal
sheaf on the affine chart. The split conormal comparison therefore applies
to that ideal, with the literal formula `[x] ↦ 1 ⊗ dx`.
-/

noncomputable section
universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace VasiuICM.IdentityChart

variable {X S : Scheme.{u}}
  (p : X ⟶ S) (e : S ⟶ X) (he : e ≫ p = 𝟙 S)
  (U : X.affineOpens) (V : S.affineOpens)
  (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hpre : e ⁻¹ᵁ U.1 = V.1)

/-- The actual ring map from the affine base into the affine section chart. -/
def structureMap : Γ(S, V.1) →+* Γ(X, U.1) :=
  (p.appLE V.1 U.1 hUV).hom

/-- The coefficient algebra is induced by the actual structure morphism. -/
def coefficientAlgebra : Algebra Γ(S, V.1) Γ(X, U.1) :=
  (structureMap p U V hUV).toAlgebra

/-- The actual section map, with its target identified using `hpre`. -/
def augmentationRingHom : Γ(X, U.1) →+* Γ(S, V.1) :=
  (e.app U.1 ≫ S.presheaf.map (eqToHom hpre.symm).op).hom

include he in
theorem augmentationRingHom_structureMap (b : Γ(S, V.1)) :
    augmentationRingHom e U V hpre (structureMap p U V hUV b) = b := by
  have hmap : ∀ i : (op V.1 : (S.Opens)ᵒᵖ) ⟶ op V.1,
      S.presheaf.map i = 𝟙 _ := fun i => by
    rw [Subsingleton.elim i (𝟙 _), S.presheaf.map_id]
  have hcomp : p.appLE V.1 U.1 hUV ≫ e.app U.1 ≫
      S.presheaf.map (eqToHom hpre.symm).op = 𝟙 _ := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE_assoc,
      Scheme.Hom.appLE, Scheme.Hom.congr_app he, Scheme.Hom.id_app]
    simp only [Category.assoc, ← Functor.map_comp]
    exact hmap _
  simpa [structureMap, augmentationRingHom] using congr(($hcomp).hom b)

/-- The actual augmentation as an algebra map; its compatibility is proved
from the section equation, rather than supplied as a chart hypothesis. -/
def augmentation :
    letI := coefficientAlgebra p U V hUV
    Γ(X, U.1) →ₐ[Γ(S, V.1)] Γ(S, V.1) := by
  letI := coefficientAlgebra p U V hUV
  refine { augmentationRingHom e U V hpre with commutes' := ?_ }
  intro b
  exact augmentationRingHom_structureMap p e he U V hUV hpre b

theorem augmentation_toRingHom :
    letI := coefficientAlgebra p U V hUV
    (augmentation p e he U V hUV hpre).toRingHom =
      augmentationRingHom e U V hpre := rfl

/-- Restricting along the equality of opens does not alter the actual kernel. -/
theorem augmentationRingHom_ker [QuasiCompact e] :
    RingHom.ker (augmentationRingHom e U V hpre) = e.ker.ideal U := by
  rw [Scheme.Hom.ker_apply]
  ext x
  simp only [RingHom.mem_ker]
  change augmentationRingHom e U V hpre x = 0 ↔ (e.app U.1).hom x = 0
  simp only [augmentationRingHom, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (S.presheaf.map (eqToHom hpre.symm).op)).1]

theorem augmentation_ker [QuasiCompact e] :
    letI := coefficientAlgebra p U V hUV
    RingHom.ker (augmentation p e he U V hUV hpre).toRingHom = e.ker.ideal U := by
  letI := coefficientAlgebra p U V hUV
  exact augmentationRingHom_ker e U V hpre

/-- The canonical conormal map on the actual affine section rings. -/
def conormalMap :
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    (RingHom.ker (augmentationRingHom e U V hpre)).Cotangent →ₗ[Γ(S, V.1)]
      Γ(S, V.1) ⊗[Γ(X, U.1)] Ω[Γ(X, U.1)⁄Γ(S, V.1)] := by
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  exact splitAugmentationConormalMap (augmentation p e he U V hUV hpre)

/-- The canonical conormal equivalence specializes to the actual section. -/
def conormalEquiv :
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    (RingHom.ker (augmentationRingHom e U V hpre)).Cotangent ≃ₗ[Γ(S, V.1)]
      Γ(S, V.1) ⊗[Γ(X, U.1)] Ω[Γ(X, U.1)⁄Γ(S, V.1)] := by
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  exact splitAugmentationConormalEquiv (augmentation p e he U V hUV hpre)

@[simp]
theorem conormalMap_toCotangent
    (x : RingHom.ker (augmentationRingHom e U V hpre)) :
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    conormalMap p e he U V hUV hpre
        ((RingHom.ker (augmentationRingHom e U V hpre)).toCotangent x) =
      (1 : Γ(S, V.1)) ⊗ₜ[Γ(X, U.1)]
        KaehlerDifferential.D Γ(S, V.1) Γ(X, U.1) x.1 := by
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  rfl

@[simp]
theorem conormalEquiv_toCotangent
    (x : RingHom.ker (augmentationRingHom e U V hpre)) :
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    conormalEquiv p e he U V hUV hpre
        ((RingHom.ker (augmentationRingHom e U V hpre)).toCotangent x) =
      (1 : Γ(S, V.1)) ⊗ₜ[Γ(X, U.1)]
        KaehlerDifferential.D Γ(S, V.1) Γ(X, U.1) x.1 := by
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  rfl

include he in
/-- The comparison is attached to the actual ideal sheaf, with its values
specified on every conormal class. -/
theorem exists_idealConormalEquiv [QuasiCompact e] :
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    ∃ Φ : (e.ker.ideal U).Cotangent ≃ₗ[Γ(S, V.1)]
        Γ(S, V.1) ⊗[Γ(X, U.1)] Ω[Γ(X, U.1)⁄Γ(S, V.1)],
      ∀ x : e.ker.ideal U,
        Φ ((e.ker.ideal U).toCotangent x) =
          (1 : Γ(S, V.1)) ⊗ₜ[Γ(X, U.1)]
            KaehlerDifferential.D Γ(S, V.1) Γ(X, U.1) x.1 := by
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  rw [← augmentationRingHom_ker e U V hpre]
  exact ⟨conormalEquiv p e he U V hUV hpre,
    conormalEquiv_toCotangent p e he U V hUV hpre⟩

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.augmentation
#print axioms VasiuICM.IdentityChart.augmentation_ker
#print axioms VasiuICM.IdentityChart.conormalEquiv
#print axioms VasiuICM.IdentityChart.exists_idealConormalEquiv
