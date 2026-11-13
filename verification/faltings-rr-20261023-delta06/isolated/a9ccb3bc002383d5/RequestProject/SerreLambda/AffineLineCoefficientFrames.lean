module

public import RequestProject.ClosedImmersion.PushforwardSections
public import RequestProject.RelativeCanonical.LineCoordinates
public import RequestProject.SerreLambda.ExtConormalSourceRestriction
public import RequestProject.PNCohomology.CanonicalAdapter
public import RequestProject.RelativeCanonical.ProjectiveCanonicalLineCore

/-!
# Genuine coefficient frames on affine opens

The source frame is the actual pushforward-section identity, followed by the
coordinates of one genuine line-sheaf trivialization and the inverse of the
affine quotient/source-ring equivalence. Both its scalar action and its
restriction square use the original geometric maps.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Projective

section Source

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) {U : X.Opens}
  (t : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
  (V : Y.Opens) (hV : IsAffineOpen V) (hVU : i ⁻¹ᵁ V ≤ U)

/-- The original line frame gives a coordinate-ring-linear quotient coordinate
on the actual pushforward sections. -/
def sourceLineCoefficientEquiv :
    Γ((Scheme.Modules.pushforward i).obj L, V) ≃ₗ[Γ(Y, V)]
      (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) := by
  let e := (lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ V) hVU
  let q := affineQuotientEquiv (i.app V) (i.app_surjective V hV)
  refine {
    toAddEquiv := (ArithCoh.ClosedImmersion.sectionsEquiv i L V).trans
      (e.toAddEquiv.trans q.symm.toAddEquiv)
    map_smul' := ?_ }
  intro r s
  change q.symm (e ((i.app V r) • (show Γ(L, i ⁻¹ᵁ V) from s))) =
    r • q.symm (e (show Γ(L, i ⁻¹ᵁ V) from s))
  rw [e.map_smul]
  apply q.injective
  rw [q.apply_symm_apply]
  rw [Algebra.smul_def r, Ideal.Quotient.algebraMap_eq]
  change (i.app V r) * e (show Γ(L, i ⁻¹ᵁ V) from s) =
    q (Ideal.Quotient.mk _ r * q.symm (e (show Γ(L, i ⁻¹ᵁ V) from s)))
  rw [map_mul, q.apply_symm_apply]
  rw [show q (Ideal.Quotient.mk _ r) = i.app V r from
    RingHom.quotientKerEquivOfSurjective_apply_mk (i.app_surjective V hV) r]

/-- The genuine source coefficient frame, with the actual section module as
its domain and the actual closed-immersion kernel quotient as its codomain. -/
def sourceLineCoefficientFrame :
    ModuleCat.of Γ(Y, V) Γ((Scheme.Modules.pushforward i).obj L, V) ≅
      ModuleCat.of Γ(Y, V) (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) :=
  (sourceLineCoefficientEquiv i L t V hV hVU).toModuleIso

/-- The frame map is the specified three genuine geometric identifications. -/
@[simp] theorem sourceLineCoefficientFrame_apply
    (s : Γ((Scheme.Modules.pushforward i).obj L, V)) :
    (sourceLineCoefficientFrame i L t V hV hVU).hom s =
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).symm
        ((lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ V) hVU
          (ArithCoh.ClosedImmersion.sectionsEquiv i L V s)) := rfl

/-- Reconstructing the actual section uses the inverse of the very same frame. -/
@[simp] theorem sourceLineCoefficientFrame_inv_apply
    (a : Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) :
    (sourceLineCoefficientFrame i L t V hV hVU).inv a =
      (ArithCoh.ClosedImmersion.sectionsEquiv i L V).symm
        (((lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ V) hVU).symm
          (affineQuotientEquiv (i.app V) (i.app_surjective V hV) a)) := rfl

/-- Restricting actual pushforward sections commutes with the quotient
coefficient map. The smaller-open frame comes from the same original `t`. -/
theorem sourceLineCoefficientFrame_restrict {V' : Y.Opens}
    (hV' : IsAffineOpen V') (h : V' ≤ V)
    (s : Γ((Scheme.Modules.pushforward i).obj L, V)) :
    (sourceLineCoefficientFrame i L t V' hV' ((i.preimage_mono h).trans hVU)).hom
        (((Scheme.Modules.pushforward i).obj L).presheaf.map (homOfLE h).op s) =
      immersionQuotientRestriction i h ((sourceLineCoefficientFrame i L t V hV hVU).hom s) := by
  apply (affineQuotientEquiv (i.app V') (i.app_surjective V' hV')).injective
  rw [sourceLineCoefficientFrame_apply, RingEquiv.apply_symm_apply,
    affineQuotientEquiv_restriction i h hV hV', sourceLineCoefficientFrame_apply,
    RingEquiv.apply_symm_apply]
  exact (lineCoordinatesOfRestrictionIso t).res (i ⁻¹ᵁ V) (i ⁻¹ᵁ V')
    hVU (i.preimage_mono h) (ArithCoh.ClosedImmersion.sectionsEquiv i L V s)

end Source

section Omega

variable (R : Type) [CommRing R] (N : ℕ)
  (V : (space R N).Opens) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

/-- The canonical projective twist has its original standard-chart coefficient
frame, bundled over the actual ambient section ring. -/
def omegaCoefficientFrame :
    ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V) ≅
      ModuleCat.of Γ(space R N, V) Γ(space R N, V) :=
  (twistCoord (-((N : ℤ) + 1)) a ha).toModuleIso

@[simp] theorem omegaCoefficientFrame_apply (s : Γ(omegaPN R N, V)) :
    (omegaCoefficientFrame R N V a ha).hom s =
      twistCoord (-((N : ℤ) + 1)) a ha s := rfl

@[simp] theorem omegaCoefficientFrame_inv_apply (r : Γ(space R N, V)) :
    (omegaCoefficientFrame R N V a ha).inv r =
      (twistCoord (-((N : ℤ) + 1)) a ha).symm r := rfl

/-- The omega coefficient square is the existing actual twist restriction law. -/
theorem omegaCoefficientFrame_restrict {V' : (space R N).Opens} (h : V' ≤ V)
    (s : Γ(omegaPN R N, V)) :
    (omegaCoefficientFrame R N V' a (h.trans ha)).hom
        ((omegaPN R N).presheaf.map (homOfLE h).op s) =
      resO h ((omegaCoefficientFrame R N V a ha).hom s) :=
  twistCoord_res (-((N : ℤ) + 1)) a ha h s

end Omega

end ArithCoh.SerreLambda
