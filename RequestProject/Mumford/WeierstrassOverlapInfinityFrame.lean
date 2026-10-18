module

public import RequestProject.Mumford.WeierstrassOverlapHodgeCompatibility

/-!
# CP1: equality of the actual two Kähler frames on the infinity overlap

The original Y-chart localization is B_z. Localize it once more at the
image of G_z, forming T = (B_z)_{G_z}. This ring is the ACTUAL common
open where both projective coordinates and the smooth infinity frame
are defined.

The Y-infinity normalized element of Ω[T/R] is constructed directly:
  η_Y = G_z⁻¹ d(u).
The pullback of the previously constructed, ORIGINAL affine Z-chart
Weierstrass differential ω_Z is mapped into the SAME Ω[T/R] via the
actual universal KaehlerDifferential.map.

The prior proved-conditional-on-smoothness identity
  G_z * transported(ω_Z) = d(u)    in Ω[B_z/R]
becomes an equality of the two ACTUAL Kähler elements on T, by
multiplying by the genuine inverse element
IsLocalization.Away.invSelf G_z. No abstract section comparison,
unknown scalar or Jacobian cancellation is assumed.

Identifying this iterated localization with the separate original
D(G_z) neighborhood, descending the equality through their
actual scheme intersection, and constructing the proper-curve Hodge
determinant still remain explicit work.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open KaehlerDifferential

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

/-- Genuine intersection of the original Z≠0 chart and the
regular-at-infinity derivative neighborhood of the original Y-chart. -/
abbrev infinityOverlapNeighborhood :=
  Localization.Away (yGz a)

/-- Actual Y-chart x coordinate and G_z in the iterated localization. -/
def infinityOverlapX : infinityOverlapNeighborhood a :=
  algebraMap (yOverlap a) (infinityOverlapNeighborhood a) (yX a)

def infinityOverlapGz : infinityOverlapNeighborhood a :=
  algebraMap (yOverlap a) (infinityOverlapNeighborhood a) (yGz a)

noncomputable def infinityOverlapGzInv : infinityOverlapNeighborhood a :=
  IsLocalization.Away.invSelf (yGz a)

theorem infinityOverlapGz_mul_inv :
    infinityOverlapGz a * infinityOverlapGzInv a = 1 :=
  IsLocalization.Away.mul_invSelf (yGz a)

/-- Distinguished regular infinity differential constructed in
the ACTUAL localized Kähler module, not a formal rank-one line. -/
noncomputable def genuineInfinityFrame : Ω[infinityOverlapNeighborhood a⁄R] :=
  infinityOverlapGzInv a •
    KaehlerDifferential.D R (infinityOverlapNeighborhood a)
      (infinityOverlapX a)

/-- Exactly the original Jacobian normalization: G_z*η_Y=du. -/
theorem genuineInfinityFrame_dx :
    infinityOverlapGz a • genuineInfinityFrame a =
      KaehlerDifferential.D R (infinityOverlapNeighborhood a)
        (infinityOverlapX a) := by
  unfold genuineInfinityFrame
  rw [smul_smul, infinityOverlapGz_mul_inv, one_smul]

section SmoothSource

variable [Algebra.FormallySmooth R (affineRing a)]

/-- Transport the SAME original smooth Z-chart differential through
the actual constructed Z/Y overlap ring to its derivative open. -/
noncomputable def genuineAffineFrameOnInfinity :
    Ω[infinityOverlapNeighborhood a⁄R] :=
  KaehlerDifferential.map R R (yOverlap a) (infinityOverlapNeighborhood a)
    (transportedWeierstrassDifferential a)

/-- The normalized differential equation after restricting the
ACTUAL overlap Kähler module to the derivative open. -/
theorem genuineAffineFrame_normalization :
    infinityOverlapGz a • genuineAffineFrameOnInfinity a =
      KaehlerDifferential.D R (infinityOverlapNeighborhood a)
        (infinityOverlapX a) := by
  have h := congrArg
    (KaehlerDifferential.map R R (yOverlap a) (infinityOverlapNeighborhood a))
    (transported_differential_infinity_normalized a)
  simpa only [map_smul, KaehlerDifferential.map_D,
    genuineAffineFrameOnInfinity, infinityOverlapX, infinityOverlapGz]
    using h

/-- **Actual normalized equality**, with no comparison scalar or
abstract Hodge-line map provided by the caller.

The image of the original affine Weierstrass differential equals
the explicit regular infinity differential on the ACTUAL iterated
localization (B_z)_{G_z}. This is one local chart-gluing square of
the proposed global genus-one Mumford/Hodge construction. -/
theorem originalAffineDifferential_eq_infinityFrame :
    genuineAffineFrameOnInfinity a = genuineInfinityFrame a := by
  have hunit :
      infinityOverlapGzInv a * infinityOverlapGz a = 1 := by
    rw [mul_comm, infinityOverlapGz_mul_inv]
  calc
    genuineAffineFrameOnInfinity a =
        (infinityOverlapGzInv a * infinityOverlapGz a) •
          genuineAffineFrameOnInfinity a := by
            rw [hunit, one_smul]
    _ = infinityOverlapGzInv a •
          (infinityOverlapGz a • genuineAffineFrameOnInfinity a) := by
            rw [smul_smul]
    _ = infinityOverlapGzInv a •
          KaehlerDifferential.D R (infinityOverlapNeighborhood a)
            (infinityOverlapX a) := by
            rw [genuineAffineFrame_normalization]
    _ = genuineInfinityFrame a := rfl

end SmoothSource
end ArithCoh.Mumford.WeierstrassChart
