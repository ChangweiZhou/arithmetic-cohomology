import RequestProject.Parshin.PicardToricIntegration.OldChartEquiv
import RequestProject.Parshin.PicardTerminalGeometry.UnitRecovery
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Actual finite morphisms of affine schemes and the generic unit-open equivalence.
These do not identify the affine schemes with charts of a global normalization. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open AlgebraicGeometry CategoryTheory
variable {B : Type*} [CommRing B]

def toricGenericEquiv (z q y s : B) (g : Bˣ) (hs : IsUnit s)
    (hb : z*q=s^3) (hy : y^3=z^2*(g:B)^3) : ToricAlgebra z q y s g ≃+* B :=
  (toricOldEquiv z q y s g).trans
    (PicardTerminalGeometry.normalizationEquivOfParameterUnit z q y s (g^3) hs hb
      (by simpa only [Units.val_pow_eq_pow_val] using hy))

def toricSpecMap (z q y s : B) (g : Bˣ) :
    Spec (CommRingCat.of (ToricAlgebra z q y s g)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (ToricAlgebra z q y s g)))

theorem toricSpecMap_finite (z q y s : B) (g : Bˣ) : IsFinite (toricSpecMap z q y s g) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr (toric_finite z q y s g)
end ArithCoh.Parshin.PicardToricIntegration
