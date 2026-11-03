module

public import RequestProject.Mumford.WeierstrassAffineDualizingSheaf
public import RequestProject.Mumford.WeierstrassDoubleLocalization

/-!
# CP1: the TWO original dualizing generators agree on the actual smooth overlap

The two original Weierstrass affine charts now carry independently
constructed TRUE adjunction lines and quasicoherent sheaves. These
remain invertible over singular fibres, unlike Omega of the curve.

On the actual smooth part of their projective overlap:
* the Z-chart oriented adjunction generator goes under its genuine
  plane residue/adjunction map to the original conventional
  Weierstrass differential omega_Z;
* the Y-chart adjunction generator goes under its independently
  constructed derivative-chart adjunction map to dx/G_z;
* the genuine localized projective-coordinate algebra equivalence
  and Kaehler differential map show that the images coincide on
  (B_{G_z})_z, the canonical common open.

This is a REAL normalization equality in the SAME Kaehler module,
not an assumed comparison of arbitrary line objects.
The remaining GLOBAL step is to transport the two actual ADJUNCTION
SHEAVES through the original projective open-immersion maps and
extend the line equivalence across possible singular points of the
projective overlap. That extension must be proved on the dualizing
lines themselves, not inferred from an unproved density argument.
No general-genus Mumford or determinant-cohomology theorem is claimed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open KaehlerDifferential

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

section SmoothSource

variable [Algebra.FormallySmooth R (affineRing a)]

/-- Independently restrict the original infinity-chart ADJUNCTION
generator through the genuine geometric conormal-to-differential
isomorphism and then through the genuine localization map. -/
noncomputable def infinityDualizingImageOnOverlap :
    Ω[infinityDerivativeThenZ a⁄R] :=
  KaehlerDifferential.map R R
    (infinityDerivativeOpen a) (infinityDerivativeThenZ a)
    (infinityAdjunctionToKaehler a
      (1 ⊗ₜ[infinityAffineRing a] infinityAdjunctionGenerator a))

/-- The geometric Y-chart dualizing generator is the SAME
independently normalized infinity Kähler frame. -/
theorem infinityDualizingImageOnOverlap_eq :
    infinityDualizingImageOnOverlap a =
      originalInfinityFrameOnDerivativeThenZ a := by
  unfold infinityDualizingImageOnOverlap originalInfinityFrameOnDerivativeThenZ
  rw [infinityAdjunctionGenerator_maps_to_dx_over_Gz]

/-- Comparison of the TWO ORIGINAL dualizing generators on their
common smooth open, after canonical change of localization order:

  normalized Z-adjunction generator = normalized Y-adjunction generator

as ACTUAL elements of Omega on the common original scheme chart.

The Z generator was shown in
affineDualizingGenerator_toWeierstrassDifferential to be exactly
omega_Z (including the important minus sign).
The Y generator was shown in
infinityAdjunctionGenerator_maps_to_dx_over_Gz to be exactly
the independent original dx/G_z frame.
No new comparison or frame is supplied as a premise. -/
theorem normalized_dualizing_generators_agree_on_smooth_overlap :
    affineHodgeOnDerivativeThenZ a =
      infinityDualizingImageOnOverlap a := by
  rw [infinityDualizingImageOnOverlap_eq]
  exact affineHodge_eq_originalInfinityFrame a

end SmoothSource
end ArithCoh.Mumford.WeierstrassChart
