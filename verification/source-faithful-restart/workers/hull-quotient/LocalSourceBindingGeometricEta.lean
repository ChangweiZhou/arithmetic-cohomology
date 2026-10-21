import LocalSourceBindingZeroNormalization

/-!
# Construct zero-normalized eta from the whole original geometric character

The input here has NO eta on H and NO point evaluation equations. It is a
coherent continuous equivariant character on the WHOLE actual geometric
kernel. The SAME marked arithmetic point splits H, so its group law extends
that geometric character to a zero-normalized cocycle on H. All positive-N
representatives are constructed jointly.

This weakens the input needed for class construction. Existence of the
canonical full geometric character and its original doubled-cover domain
is still required; DeltaTheta alone does not provide it. No canonical
source witness, native evaluation, or comparison bound is claimed here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace Iut.SourceFaithful.LocalSourceBindingGeometricEta

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualThetaRelativeRestriction ActualThetaNativeEvaluationBinding
open ActualInitialThetaGaussianPilot ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open LocalSourceBindingZeroNormalization

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))

/-- Conjugation is performed in the ORIGINAL H. Its geometric kernel is
normal because it is the kernel of the original arithmetic homomorphism. -/
def geometricConjugate (g : H) (x : CoverGeometric h27 D w A C H) :
    CoverGeometric h27 D w A C H :=
  ⟨g * x.1 * g⁻¹, by
    change coverArithmetic h27 D w A C H (g * x.1 * g⁻¹) = 1
    have hx : coverArithmetic h27 D w A C H x.1 = 1 := x.2
    rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]⟩

/-- Geometric character data only. Equivariance uses actual H-conjugation
and the original native Galois action, not an independently selected action. -/
structure GeometricEtaInput (N : ℕ) where
  value : CoverGeometric h27 D w A C H →* Mu h27 D w N
  continuous_value : Continuous value
  equivariant : ∀ (g : H) (x : CoverGeometric h27 D w A C H),
    value (geometricConjugate h27 D w A C H g x) =
      galoisMu h27 D w N (coverArithmetic h27 D w A C H g) (value x)

/-- Coherence is imposed only on the SAME actual geometric characters;
there is no already-constructed cover eta hidden in this record. -/
structure GeometricEtaSystem where
  geometric : ∀ N : ℕ+, GeometricEtaInput h27 D w A C H N
  compatible : ∀ (N k : ℕ+) (x : CoverGeometric h27 D w A C H),
    (((geometric (N*k)).value x).1)^(k : ℕ) = ((geometric N).value x).1

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w))
variable (S0 : OriginalPointResidue h27 D w htwo hw z 0)
variable (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
variable (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)

local notation "r₀" => zeroRetraction h27 D w A C H htwo hw z S0 gamma0 P0

/-- Exact geometric part of each original element, with its SAME marked
zero section subtracted on the right. -/
def geometricRemainder (g : H) : CoverGeometric h27 D w A C H :=
  ⟨g * (r₀ g)⁻¹, by
    change coverArithmetic h27 D w A C H (g * (r₀ g)⁻¹) = 1
    have hr : coverArithmetic h27 D w A C H (r₀ g) =
        coverArithmetic h27 D w A C H g :=
      zeroRetraction_arithmetic h27 D w A C H htwo hw z S0 gamma0 P0 g
    rw [map_mul, map_inv, hr, mul_inv_cancel]⟩

theorem geometricRemainder_continuous :
    Continuous (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0) :=
  (continuous_id.mul
    (zeroRetraction_continuous h27 D w A C H htwo hw z S0 gamma0 P0).inv).subtype_mk _

/-- The actual group law supplies the semidirect-product factorization;
no replacement presentation of H is introduced. -/
theorem geometricRemainder_factor (g : H) :
    (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 g).1 * r₀ g = g := by
  change (g * (r₀ g)⁻¹) * r₀ g = g
  group

theorem geometricRemainder_mul (g t : H) :
    geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 (g*t) =
      geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 g *
        geometricConjugate h27 D w A C H (r₀ g)
          (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 t) := by
  apply Subtype.ext
  change (g*t) * (r₀ (g*t))⁻¹ =
    (g * (r₀ g)⁻¹) * ((r₀ g) * (t * (r₀ t)⁻¹) * (r₀ g)⁻¹)
  rw [map_mul]
  group

theorem geometricRemainder_of_geometric (x : CoverGeometric h27 D w A C H) :
    geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 x.1 = x := by
  have hr : r₀ x.1 = 1 := by
    change P0.1 (coverArithmetic h27 D w A C H x.1) = 1
    have hx : coverArithmetic h27 D w A C H x.1 = 1 := x.2
    rw [hx, map_one]
  apply Subtype.ext
  change x.1 * (r₀ x.1)⁻¹ = x.1
  rw [hr, inv_one, mul_one]

theorem geometricRemainder_at_zero (sigma : GK h27 D w) :
    geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 (P0.1 sigma) = 1 := by
  have hr : r₀ (P0.1 sigma) = P0.1 sigma := by
    change P0.1 (coverArithmetic h27 D w A C H (P0.1 sigma)) = P0.1 sigma
    rw [show coverArithmetic h27 D w A C H (P0.1 sigma) = sigma from
      nativeCoverPoint_arithmetic h27 D w A C H htwo hw z 0 S0 gamma0 P0 sigma]
  apply Subtype.ext
  change P0.1 sigma * (r₀ (P0.1 sigma))⁻¹ = 1
  rw [hr, mul_inv_cancel]

/-- Construct the cocycle from geometric data and the genuine point. Every
arithmetic value is derived from the original group law and equivariance. -/
def etaFromGeometry (N : ℕ) (f : GeometricEtaInput h27 D w A C H N) :
    CoverMuCocycle h27 D w A C H N where
  value g := f.value (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 g)
  continuous_value := f.continuous_value.comp
    (geometricRemainder_continuous h27 D w A C H htwo hw z S0 gamma0 P0)
  cocycle g t := by
    rw [geometricRemainder_mul, map_mul, f.equivariant]
    have hr : coverArithmetic h27 D w A C H (r₀ g) =
        coverArithmetic h27 D w A C H g :=
      zeroRetraction_arithmetic h27 D w A C H htwo hw z S0 gamma0 P0 g
    rw [hr]
    exact mul_comm _ _

/-- The new eta has the prescribed WHOLE geometric restriction. -/
theorem etaFromGeometry_geometric (N : ℕ) (f : GeometricEtaInput h27 D w A C H N)
    (x : CoverGeometric h27 D w A C H) :
    (etaFromGeometry h27 D w A C H htwo hw z S0 gamma0 P0 N f).value x.1 = f.value x := by
  change f.value (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 x.1) = _
  rw [geometricRemainder_of_geometric]

theorem etaFromGeometry_zero (N : ℕ) (f : GeometricEtaInput h27 D w A C H N)
    (sigma : GK h27 D w) :
    (etaFromGeometry h27 D w A C H htwo hw z S0 gamma0 P0 N f).value (P0.1 sigma) = 1 := by
  change f.value (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 (P0.1 sigma)) = 1
  rw [geometricRemainder_at_zero, map_one]

/-- ONE coherent eta family is constructed on the literal original H.
No independent per-label or per-level extension is selected. -/
def etaSystemFromGeometry (F : GeometricEtaSystem h27 D w A C H) :
    CompatibleCoverEtaSystem h27 D w A C H where
  eta N := etaFromGeometry h27 D w A C H htwo hw z S0 gamma0 P0 N (F.geometric N)
  compatible N k g :=
    F.compatible N k (geometricRemainder h27 D w A C H htwo hw z S0 gamma0 P0 g)

end Iut.SourceFaithful.LocalSourceBindingGeometricEta

#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricConjugate
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.GeometricEtaInput
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.GeometricEtaSystem
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricRemainder
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricRemainder_continuous
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricRemainder_factor
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricRemainder_mul
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricRemainder_of_geometric
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.geometricRemainder_at_zero
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.etaFromGeometry
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.etaFromGeometry_geometric
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.etaFromGeometry_zero
#print axioms Iut.SourceFaithful.LocalSourceBindingGeometricEta.etaSystemFromGeometry
