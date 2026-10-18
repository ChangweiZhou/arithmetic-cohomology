module

public import RequestProject.DRR.Divisor.OriginalTwoOrderSplitQuotientTransition
public import RequestProject.DRR.Divisor.OriginalFiniteGeometricQuotientFiltration
public import RequestProject.DRR.InsertionMaps.Connecting
public import Mathlib.Algebra.Module.SnakeLemma

/-!
# DRR R28: the EXACT nonacyclic H0-surjectivity obstruction

R28 constructs an integral original geometric E/F↔F/E total-quotient
order-swap and proves that the two forced split-coordinate corrections
intertwine on ACTUAL ambient finite-model H0.

Why can't we cancel the finite ambient quotient map and conclude that
theta_EF and theta_FE are conjugate on ALL of H0(Q_EF)?

The genuine original double Cartier kernel may have nonzero H1.
For the actual two-term short exact sequence
   A -> B -> Q
the SNAKE connecting map
   δ : H0(Q) -> H1(A)
measures precisely the failure of H0(B)->H0(Q) to be surjective:

   range(H0(B)->H0(Q)) = ker δ.

We derive this as an ACTUAL statement over the original O_K:
use the PINNED Mathlib `SnakeLemma.exact_δ'_right` on the
ALREADY CONSTRUCTED `ExactTwoTerm` maps. This is not an
abstract required exactness axiom or a derived-rank shortcut.
It retains the complete integral cokernel H1(A), including torsion.

Specializing to the original finite projective E/F double
insertion tower gives the exact leaf obstruction at the
current theta comparison frontier. Unless the connecting
map is ZERO (not currently proved and not generally true),
no cancellation of the ambient H0 projection is allowed.

This is why the R28 theta relation is correctly stated only
on the image of the genuine original ambient H0 map. The
remaining leaf is to extend the two-order quotient-coordinate
comparison via the ACTUAL extension/off-diagonal block,
then compute its quotient determinant and Koszul sign.

SOURCE ONLY, NO Lean compilation or axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1}
  {dB : B0 →ₗ[R] B1}
  {dC : C0 →ₗ[R] C1}

/-- The image of the ACTUAL H0 map from the middle original
two-term complex is precisely the KERNEL of the original
integral Snake connecting map into H1 of the first complex.
No H1 vanishing or quotient projectivity is imposed. -/
theorem ExactTwoTerm.range_H0projection_eq_ker_connecting
    (E : ExactTwoTerm dA dB dC) :
    LinearMap.range (ExtensionModel.ambientProjection E).H0map =
      LinearMap.ker E.connecting := by
  have h : Function.Exact
      (ExtensionModel.ambientProjection E).H0map
      E.connecting :=
    SnakeLemma.exact_δ'_right
      dA dB dC
      E.row0.i E.row0.q E.row0.exact
      E.row1.i E.row1.q E.row1.exact
      E.square_i E.square_q
      (LinearMap.ker dC).subtype
      (LinearMap.exact_subtype_ker_map dC)
      (LinearMap.range dA).mkQ
      (LinearMap.exact_map_mkQ_range dA)
      E.row0.surjective E.row1.injective
      (ExtensionModel.ambientProjection E).H0map
      (by
        apply LinearMap.ext
        intro x
        rfl)
      Subtype.val_injective
  exact LinearMap.exact_iff.mp h

/-- Precise cancellation criterion, with the full original
integral H1 obstruction: H0 of the middle surjects onto
H0 of the quotient if and only if the actual Snake
connecting map is ZERO. It is not a general unconditional
surjectivity theorem. -/
theorem ExactTwoTerm.H0projection_surjective_iff_connecting_zero
    (E : ExactTwoTerm dA dB dC) :
    Function.Surjective (ExtensionModel.ambientProjection E).H0map ↔
      E.connecting = 0 := by
  constructor
  · intro hsurj
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.range
        (ExtensionModel.ambientProjection E).H0map := by
      obtain ⟨y, hy⟩ := hsurj x
      exact ⟨y, hy⟩
    rw [E.range_H0projection_eq_ker_connecting] at hx
    exact LinearMap.mem_ker.mp hx
  · intro hz
    intro x
    have hx : x ∈ LinearMap.ker E.connecting := by
      rw [hz]
      simp
    rw [← E.range_H0projection_eq_ker_connecting] at hx
    exact hx

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The EXACT original E/F finite tower obstruction: the
genuine map on H0 of the staged finite ambient N need not
surject to the total supported quotient because the original
nonacyclic double-kernel connecting class can be nonzero.
The equality is on actual integral O_K-linear maps. -/
theorem originalFiniteStageTotalH0_range_eq_connectingKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    LinearMap.range
      (originalFiniteStageTotalQuotientMap C E F N hN).H0map =
    LinearMap.ker
      (originalFiniteStageTotalExact C E F N hN).connecting := by
  simpa only [ExtensionModel.ambientProjection] using
    (originalFiniteStageTotalExact C E F N hN)
      |>.range_H0projection_eq_ker_connecting

/-- For the ORIGINAL geometric-corrected finite total quotient,
the same obstruction is carried through the ACTUAL forced
integral correction theta, not discarded by rationalization. -/
theorem originalFiniteGeometricTotalH0_range_eq_connectingKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    LinearMap.range
      (ExtensionModel.ambientProjection
        (originalFiniteStageGeometricTotalExact C E F N hN)).H0map =
    LinearMap.ker
      (originalFiniteStageGeometricTotalExact C E F N hN).connecting :=
  (originalFiniteStageGeometricTotalExact C E F N hN)
    |>.range_H0projection_eq_ker_connecting

end ArithCoh.DRR.Divisor
