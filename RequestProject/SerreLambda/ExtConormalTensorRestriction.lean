module

public import RequestProject.SerreLambda.ExtIdealRestriction
public import RequestProject.RelativeCanonical.ConormalBaseChange

/-! The actual ambient restriction carries the actual embedding kernel into
the new kernel. On pure tensors, the existing tensor/conormal identification
commutes with the resulting actual Ideal.mapCotangent map. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- The actual ring restriction carries the actual embedding ideal into the
actual new embedding ideal, derived from the actual sheaf kernel square. -/
theorem immersionKernel_restriction_le {U V : Y.Opens} (h : V ≤ U) :
    RingHom.ker (i.app U).hom ≤
      (RingHom.ker (i.app V).hom).comap (Y.presheaf.map (homOfLE h).op).hom := by
  intro r hr
  let x : RingHom.ker (i.app U).hom := ⟨r, hr⟩
  let y := (idealSectionsIso i V).hom
    ((immersionIdealSheaf i).presheaf.map (homOfLE h).op ((idealSectionsIso i U).inv x))
  have hy : y.val = (Y.presheaf.map (homOfLE h).op).hom r :=
    idealSectionsIso_restriction_inv i h x
  change (Y.presheaf.map (homOfLE h).op).hom r ∈ RingHom.ker (i.app V).hom
  rw [← hy]
  exact y.property

section Rings
variable {B S : Type u} [CommRing B] [CommRing S]

/-- The existing quotient-tensor comparison intertwines actual coefficient
restriction and the actual conormal map on every pure tensor. -/
theorem quotientTensorConormal_restriction_tmul (ρ : B →+* S)
    (I : Ideal B) (J : Ideal S) (hIJ : I ≤ J.comap ρ) (a : B) (x : I) :
    letI := ρ.toAlgebra
    quotientTensorConormalEquiv J
        (Ideal.Quotient.mk J (ρ a) ⊗ₜ[S] (⟨ρ x.val, hIJ x.property⟩ : J)) =
      Ideal.mapCotangent I J (Algebra.ofId B S) hIJ
        (quotientTensorConormalEquiv I (Ideal.Quotient.mk I a ⊗ₜ[B] x)) := by
  letI := ρ.toAlgebra
  rw [quotientTensorConormalEquiv_generator, quotientTensorConormalEquiv_generator,
    Ideal.mapCotangent_toCotangent]
  congr 1
  apply Subtype.ext
  exact (ρ.map_mul a x.val).symm

end Rings

/-- Specialization to the actual ideals and actual restriction map of the
geometric chart, with its containment proved rather than supplied. -/
theorem immersionKernel_conormal_restriction_tmul {U V : Y.Opens} (h : V ≤ U)
    (a : Γ(Y, U)) (x : RingHom.ker (i.app U).hom) :
    let ρ := (Y.presheaf.map (homOfLE h).op).hom
    letI := ρ.toAlgebra
    quotientTensorConormalEquiv (RingHom.ker (i.app V).hom)
        (Ideal.Quotient.mk _ (ρ a) ⊗ₜ[Γ(Y, V)]
          (⟨ρ x.val, immersionKernel_restriction_le i h x.property⟩ : RingHom.ker (i.app V).hom)) =
      Ideal.mapCotangent (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom)
        (Algebra.ofId Γ(Y, U) Γ(Y, V)) (immersionKernel_restriction_le i h)
        (quotientTensorConormalEquiv (RingHom.ker (i.app U).hom)
          (Ideal.Quotient.mk _ a ⊗ₜ[Γ(Y, U)] x)) :=
  quotientTensorConormal_restriction_tmul _ _ _ (immersionKernel_restriction_le i h) a x

end ArithCoh.SerreLambda
