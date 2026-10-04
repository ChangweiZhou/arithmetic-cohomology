module

public import RequestProject.SerreLambda.AffineLineCoefficientFrames
public import RequestProject.SerreLambda.ExtFramedCoefficients

/-!
# Actual affine line and canonical coefficient frame changes

The source scalar is the actual transition of two genuine line frames,
transported through the original affine quotient equivalence. Its inverse
is the reverse transition. The canonical coefficient scalar is computed
in the original projective twist coordinates. Both give literal morphism
squares for the actual section modules and commute with restriction.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Projective

section Source

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) {U₀ U₁ : X.Opens}
  (t₀ : L.restrict U₀.ι ≅ SheafOfModules.unit U₀.toScheme.ringCatSheaf)
  (t₁ : L.restrict U₁.ι ≅ SheafOfModules.unit U₁.toScheme.ringCatSheaf)
  (V : Y.Opens) (hV : IsAffineOpen V)
  (h₀ : i ⁻¹ᵁ V ≤ U₀) (h₁ : i ⁻¹ᵁ V ≤ U₁)

/-- The genuine line transition as a unit of the actual affine kernel
quotient. Its inverse is furnished by the reverse coordinate transition. -/
def sourceLineTransitionUnit : (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)ˣ := by
  let A := lineCoordinatesOfRestrictionIso t₀
  let B := lineCoordinatesOfRestrictionIso t₁
  let q := affineQuotientEquiv (i.app V) (i.app_surjective V hV)
  refine {
    val := q.symm (lineTransition A B (i ⁻¹ᵁ V) h₀ h₁)
    inv := q.symm (lineTransition B A (i ⁻¹ᵁ V) h₁ h₀)
    val_inv := ?_
    inv_val := ?_ }
  · apply q.injective
    simp only [map_mul, RingEquiv.apply_symm_apply, map_one]
    simpa only [lineTransition, LinearEquiv.apply_symm_apply] using
      (lineTransition_apply A B (i ⁻¹ᵁ V) h₀ h₁
        ((A.e (i ⁻¹ᵁ V) h₀).symm 1)).symm
  · apply q.injective
    simp only [map_mul, RingEquiv.apply_symm_apply, map_one]
    simpa only [lineTransition, LinearEquiv.apply_symm_apply] using
      (lineTransition_apply B A (i ⁻¹ᵁ V) h₁ h₀
        ((B.e (i ⁻¹ᵁ V) h₁).symm 1)).symm

@[simp] theorem sourceLineTransitionUnit_coe :
    (sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁ :
        Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) =
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).symm
        (lineTransition (lineCoordinatesOfRestrictionIso t₀)
          (lineCoordinatesOfRestrictionIso t₁) (i ⁻¹ᵁ V) h₀ h₁) := rfl

@[simp] theorem sourceLineTransitionUnit_inv_coe :
    (((sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁)⁻¹ :
        (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)ˣ) :
        Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) =
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).symm
        (lineTransition (lineCoordinatesOfRestrictionIso t₁)
          (lineCoordinatesOfRestrictionIso t₀) (i ⁻¹ᵁ V) h₁ h₀) := rfl

/-- Reversing the original line frames gives the inverse quotient unit. -/
@[simp] theorem sourceLineTransitionUnit_symm :
    (sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁)⁻¹ =
      sourceLineTransitionUnit i L t₁ t₀ V hV h₁ h₀ := by
  apply Units.ext
  rfl

/-- The literal source coefficient morphism square for the actual sections. -/
theorem sourceLineCoefficientFrame_change :
    (sourceLineCoefficientFrame i L t₀ V hV h₀).hom =
      (sourceLineCoefficientFrame i L t₁ V hV h₁).hom ≫
        quotientScalarHom (RingHom.ker (i.app V).hom)
          (sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let A := lineCoordinatesOfRestrictionIso t₀
  let B := lineCoordinatesOfRestrictionIso t₁
  let q := affineQuotientEquiv (i.app V) (i.app_surjective V hV)
  change q.symm (A.e (i ⁻¹ᵁ V) h₀
      (ArithCoh.ClosedImmersion.sectionsEquiv i L V s)) =
    q.symm (lineTransition A B (i ⁻¹ᵁ V) h₀ h₁) *
      q.symm (B.e (i ⁻¹ᵁ V) h₁
        (ArithCoh.ClosedImmersion.sectionsEquiv i L V s))
  rw [← map_mul, lineTransition_apply A B (i ⁻¹ᵁ V) h₀ h₁]

/-- The quotient transition unit restricts through the actual kernel
quotient map; the smaller frames are restrictions of the same t₀ and t₁. -/
theorem sourceLineTransitionUnit_restrict {V' : Y.Opens}
    (hV' : IsAffineOpen V') (h : V' ≤ V) :
    Units.map (immersionQuotientRestriction i h).toMonoidHom
        (sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁) =
      sourceLineTransitionUnit i L t₀ t₁ V' hV'
        ((i.preimage_mono h).trans h₀) ((i.preimage_mono h).trans h₁) := by
  apply Units.ext
  change immersionQuotientRestriction i h
      ((affineQuotientEquiv (i.app V) (i.app_surjective V hV)).symm
        (lineTransition (lineCoordinatesOfRestrictionIso t₀)
          (lineCoordinatesOfRestrictionIso t₁) (i ⁻¹ᵁ V) h₀ h₁)) =
    (affineQuotientEquiv (i.app V') (i.app_surjective V' hV')).symm
      (lineTransition (lineCoordinatesOfRestrictionIso t₀)
        (lineCoordinatesOfRestrictionIso t₁) (i ⁻¹ᵁ V')
        ((i.preimage_mono h).trans h₀) ((i.preimage_mono h).trans h₁))
  apply (affineQuotientEquiv (i.app V') (i.app_surjective V' hV')).injective
  rw [affineQuotientEquiv_restriction i h hV hV',
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact lineTransition_res (lineCoordinatesOfRestrictionIso t₀)
    (lineCoordinatesOfRestrictionIso t₁) (i ⁻¹ᵁ V) (i ⁻¹ᵁ V')
    h₀ h₁ (i.preimage_mono h)

end Source

section Omega

/-- The elementary coordinate law for two linear identifications with the
scalar ring. It is applied below to the existing twist coordinates. -/
private theorem linearCoordinateChange {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (e₀ e₁ : M ≃ₗ[A] A) (s : M) :
    e₀ s = e₀ (e₁.symm 1) * e₁ s := by
  have hs : s = (e₁ s) • e₁.symm 1 := by
    apply e₁.injective
    simp
  calc
    e₀ s = e₀ ((e₁ s) • e₁.symm 1) := congrArg e₀ hs
    _ = e₁ s * e₀ (e₁.symm 1) := by rw [map_smul]; rfl
    _ = e₀ (e₁.symm 1) * e₁ s := mul_comm _ _

variable (R : Type) [CommRing R] (N : ℕ) (V : (space R N).Opens)
  (a b : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (hb : V ≤ stdOpen R N b)

/-- The actual transition between the standard-chart coordinates of omegaPN. -/
def omegaCoefficientTransition : Γ(space R N, V) :=
  twistCoord (-((N : ℤ) + 1)) a ha
    ((twistCoord (-((N : ℤ) + 1)) b hb).symm 1)

/-- The literal canonical coefficient morphism square in the ambient ring. -/
theorem omegaCoefficientFrame_change :
    (omegaCoefficientFrame R N V a ha).hom =
      (omegaCoefficientFrame R N V b hb).hom ≫
        (omegaCoefficientTransition R N V a b ha hb •
          𝟙 (ModuleCat.of ((space R N).presheaf.obj (op V))
            ((space R N).presheaf.obj (op V)))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change twistCoord (-((N : ℤ) + 1)) a ha s =
    twistCoord (-((N : ℤ) + 1)) a ha
        ((twistCoord (-((N : ℤ) + 1)) b hb).symm 1) *
      twistCoord (-((N : ℤ) + 1)) b hb s
  exact linearCoordinateChange _ _ s

/-- Restriction of the actual omega transition follows directly from the
existing standard-chart coordinate restriction law. -/
theorem omegaCoefficientTransition_restrict {V' : (space R N).Opens}
    (h : V' ≤ V) :
    resO h (omegaCoefficientTransition R N V a b ha hb) =
      omegaCoefficientTransition R N V' a b (h.trans ha) (h.trans hb) := by
  have hs : twistRes (-((N : ℤ) + 1)) h
      ((twistCoord (-((N : ℤ) + 1)) b hb).symm 1) =
    (twistCoord (-((N : ℤ) + 1)) b (h.trans hb)).symm 1 := by
    apply (twistCoord (-((N : ℤ) + 1)) b (h.trans hb)).injective
    rw [twistCoord_res (-((N : ℤ) + 1)) b hb h,
      LinearEquiv.apply_symm_apply, map_one,
      LinearEquiv.apply_symm_apply]
  unfold omegaCoefficientTransition
  rw [← twistCoord_res (-((N : ℤ) + 1)) a ha h, hs]

end Omega

end ArithCoh.SerreLambda
