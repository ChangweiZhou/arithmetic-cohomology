module

public import RequestProject.SerreLambda.ExtConormalTensorRestriction
public import RequestProject.RelativeCanonical.AffineSourceConormal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual quotient and conormal restriction for the embedding kernels.
The quotient-to-source identifications commute with the original structure
sheaf maps. The conormal map is literally Ideal.mapCotangent. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)

/-- The actual ambient restriction descends to the actual kernel quotients. -/
def immersionQuotientRestriction :
    (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom) →+*
      (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) :=
  Ideal.Quotient.lift (RingHom.ker (i.app U).hom)
    ((Ideal.Quotient.mk (RingHom.ker (i.app V).hom)).comp
      (Y.presheaf.map (homOfLE h).op).hom)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (immersionKernel_restriction_le i h hx))

@[simp] theorem immersionQuotientRestriction_mk (r : Γ(Y, U)) :
    immersionQuotientRestriction i h (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ ((Y.presheaf.map (homOfLE h).op).hom r) := rfl

/-- The literal induced conormal map, with its quotient scalar action. -/
def immersionConormalRestriction :
    (RingHom.ker (i.app U).hom).Cotangent →ₛₗ[immersionQuotientRestriction i h]
      (RingHom.ker (i.app V).hom).Cotangent := by
  let ρ := (Y.presheaf.map (homOfLE h).op).hom
  letI := ρ.toAlgebra
  let c := Ideal.mapCotangent (RingHom.ker (i.app U).hom)
    (RingHom.ker (i.app V).hom) (Algebra.ofId Γ(Y, U) Γ(Y, V))
      (immersionKernel_restriction_le i h)
  refine { toFun := c, map_add' := c.map_add, map_smul' := ?_ }
  intro a x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change c (r • x) = r • c x
  exact c.map_smul r x

/-- No coordinate choice enters the underlying map of conormal modules. -/
theorem immersionConormalRestriction_eq_mapCotangent :
    letI := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra
    ⇑(immersionConormalRestriction i h) =
      ⇑(Ideal.mapCotangent (RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app V).hom) (Algebra.ofId Γ(Y, U) Γ(Y, V))
          (immersionKernel_restriction_le i h)) := rfl

variable [IsClosedImmersion i] (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The existing quotient/source-ring identifications commute with actual
restriction on the inverse-image opens. -/
theorem affineQuotientEquiv_restriction
    (a : Γ(Y, U) ⧸ RingHom.ker (i.app U).hom) :
    affineQuotientEquiv (i.app V) (i.app_surjective V hV)
        (immersionQuotientRestriction i h a) =
      (X.presheaf.map (homOfLE (i.preimage_mono h)).op).hom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU) a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [immersionQuotientRestriction_mk, affineQuotientEquiv,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact congrArg (fun k : Γ(Y, U) ⟶ Γ(X, i ⁻¹ᵁ V) => k r)
    (i.naturality (homOfLE h).op)

/-- The actual commutative square, packaged as an equality of ring maps. -/
theorem affineQuotientEquiv_restriction_hom :
    (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom.comp
        (immersionQuotientRestriction i h) =
      (X.presheaf.map (homOfLE (i.preimage_mono h)).op).hom.comp
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom := by
  ext a
  exact affineQuotientEquiv_restriction i h hU hV a

end ArithCoh.SerreLambda
