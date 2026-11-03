module

public import RequestProject.Mumford.WeierstrassInfinityCover
public import RequestProject.Mumford.PrincipalConormalFrame
public import RequestProject.RelativeCanonical.DeterminantLocalFrame
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# The ORIGINAL Weierstrass infinity adjunction line, including singular fibres

An essential distinction in global Mumford is between the relative
dualizing invertible line omega and Kahler differentials, which may
have torsion at singular fibres. This file constructs the WHOLE
infinity-chart adjunction line, for any commutative base R and any
Weierstrass coefficients, without a smoothness assumption:

  J_Y = det_B (B tensor_{R[x,z]} Omega[R[x,z]/R])
          tensor_B Hom_B((G)/(G)^2,B),

where B=R[x,z]/(G) is the original infinity-chart coordinate ring.

The original polynomial G is a monic cubic in x over R[z]; hence G is
a non-zero-divisor over ARBITRARY commutative R. The existing
PrincipalConormalFrame constructs the ACTUAL conormal and normal-dual
frames, and the existing RelativeCanonical.determinantFrame constructs
the ACTUAL wedge determinant frame. Tensoring these gives a specific
B-linear equivalence J_Y ~= B, whose inverse evaluated at 1 is the
actual intrinsic adjunction generator.

Applying Mathlib's genuine tilde functor gives a locally free
rank-one coherent sheaf on the ORIGINAL affine infinity scheme Spec B,
and an actual isomorphism to its structure sheaf. It does NOT claim
that Omega[B/R] is invertible at singularities. No global Proj or
determinant-of-cohomology comparison is supplied as a hypothesis.

Next: identify this adjunction generator with dx/G_z on D(G_z),
then transport the already-constructed projective overlap equality
to the original proper curve and its Hodge determinant.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped TensorProduct
open MvPolynomial Polynomial
open AlgebraicGeometry CategoryTheory
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)
private abbrev F := infinityEquation a
private abbrev B := infinityAffineRing a

/-- The original cubic, expressed in the genuine R[x,z] ≃ (R[z])[x]
equivalence. No generic-fibre or discriminant assumptions. -/
theorem infinityEquation_xPoly :
    ArithCoh.Mumford.xPoly R (F a) =
      (Polynomial.X ^ 3 +
        (Polynomial.C
          (MvPolynomial.C a.a2 * MvPolynomial.X (0 : Fin 1)) * Polynomial.X ^ 2 +
          (Polynomial.C
            (MvPolynomial.C a.a4 * MvPolynomial.X (0 : Fin 1) ^ 2 -
              MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) * Polynomial.X +
            Polynomial.C
              (MvPolynomial.C a.a6 * MvPolynomial.X (0 : Fin 1) ^ 3 -
                MvPolynomial.X (0 : Fin 1) -
                MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1) ^ 2)))) := by
  unfold F infinityEquation
  simp only [map_add, map_sub, map_mul, map_pow,
    ArithCoh.Mumford.xPoly_X0,
    ArithCoh.Mumford.xPoly_X1,
    ArithCoh.Mumford.xPoly_C]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

/-- The actual original Y-chart cubic is monic in x over R[z],
even for nonreduced coefficient rings. -/
theorem infinityEquation_monic :
    (ArithCoh.Mumford.xPoly R (F a)).Monic := by
  rw [infinityEquation_xPoly]
  apply Polynomial.monic_X_pow_add
  have h2 : Polynomial.degree
      (Polynomial.C (MvPolynomial.C a.a2 * MvPolynomial.X (0 : Fin 1)) *
        Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) R)) ≤ 2 :=
    Polynomial.degree_C_mul_X_pow_le 2 _
  have h1 : Polynomial.degree
      (Polynomial.C
        (MvPolynomial.C a.a4 * MvPolynomial.X (0 : Fin 1) ^ 2 -
          MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) *
          Polynomial.X : Polynomial (MvPolynomial (Fin 1) R)) ≤ 1 :=
    Polynomial.degree_C_mul_X_le _
  have h0 : Polynomial.degree
      (Polynomial.C
        (MvPolynomial.C a.a6 * MvPolynomial.X (0 : Fin 1) ^ 3 -
          MvPolynomial.X (0 : Fin 1) -
          MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1) ^ 2) :
          Polynomial (MvPolynomial (Fin 1) R)) ≤ 0 :=
    Polynomial.degree_C_le
  calc
    Polynomial.degree
        (Polynomial.C (MvPolynomial.C a.a2 * MvPolynomial.X (0 : Fin 1)) *
          Polynomial.X ^ 2 +
          (Polynomial.C
            (MvPolynomial.C a.a4 * MvPolynomial.X (0 : Fin 1) ^ 2 -
              MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) *
            Polynomial.X +
            Polynomial.C
              (MvPolynomial.C a.a6 * MvPolynomial.X (0 : Fin 1) ^ 3 -
                MvPolynomial.X (0 : Fin 1) -
                MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1) ^ 2)) :
          Polynomial (MvPolynomial (Fin 1) R))
      ≤ max (Polynomial.degree
          (Polynomial.C (MvPolynomial.C a.a2 * MvPolynomial.X (0 : Fin 1)) *
            Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) R)))
          (Polynomial.degree
            (Polynomial.C
              (MvPolynomial.C a.a4 * MvPolynomial.X (0 : Fin 1) ^ 2 -
                MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) *
              Polynomial.X +
              Polynomial.C
                (MvPolynomial.C a.a6 * MvPolynomial.X (0 : Fin 1) ^ 3 -
                  MvPolynomial.X (0 : Fin 1) -
                  MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1) ^ 2) :
              Polynomial (MvPolynomial (Fin 1) R))) :=
        Polynomial.degree_add_le _ _
    _ ≤ max 2 (max 1 0) := by
      apply max_le_max h2
      calc
        Polynomial.degree _ ≤ max (Polynomial.degree _) (Polynomial.degree _) :=
          Polynomial.degree_add_le _ _
        _ ≤ max 1 0 := max_le_max h1 h0
    _ < 3 := by decide

/-- The defining cubic is a nonzero-divisor, on the ORIGINAL
polynomial ambient ring, without assuming smoothness or a domain. -/
theorem infinityEquation_regular :
    F a ∈ nonZeroDivisors (Ambient R) := by
  have hp : IsRegular (ArithCoh.Mumford.xPoly R (F a)) :=
    (infinityEquation_monic a).isRegular
  have hF : IsRegular (F a) := by
    constructor
    · intro p q h
      apply (ArithCoh.Mumford.xPoly R).injective
      apply hp.left
      simpa only [map_mul] using congrArg (ArithCoh.Mumford.xPoly R) h
    · intro p q h
      apply (ArithCoh.Mumford.xPoly R).injective
      apply hp.right
      simpa only [map_mul] using congrArg (ArithCoh.Mumford.xPoly R) h
  exact hF.mem_nonZeroDivisors

/-- The actual relative plane-adjunction B-line over the whole
infinity chart; this is the correct dualizing object even when
the Kähler differential module is not invertible. -/
abbrev infinityAdjunctionLine :=
  (⋀[B a]^2 (Forms R (F a))) ⊗[B a]
    Module.Dual (B a)
      (PrincipalConormalFrame.EquationIdeal (F a)).Cotangent

/-- The original ambient wedge and conormal frame give a SPECIFIC
linear equivalence, not a Picard-class equality. -/
noncomputable def infinityAdjunctionCoordinate :
    infinityAdjunctionLine a ≃ₗ[B a] B a :=
  (TensorProduct.congr
    (ArithCoh.RelativeCanonical.determinantFrame
      (PlaneSmoothResidue.formsBasis R (F a)))
    (PrincipalConormalFrame.normalFrame (F a)
      (infinityEquation_regular a))).trans
    (TensorProduct.lid (B a) (B a))

/-- A genuine nowhere-vanishing generator of the original adjunction
module on the whole Y chart. -/
noncomputable def infinityAdjunctionGenerator :
    infinityAdjunctionLine a :=
  (infinityAdjunctionCoordinate a).symm 1

theorem infinityAdjunctionGenerator_coordinate :
    infinityAdjunctionCoordinate a (infinityAdjunctionGenerator a) = 1 :=
  (infinityAdjunctionCoordinate a).apply_symm_apply 1

/-- The constructed regular plane adjunction is a FREE line even when
the original relative Kähler module has torsion on singular fibres. -/
noncomputable def infinityAdjunctionFrame :
    B a ≃ₗ[B a] infinityAdjunctionLine a :=
  (infinityAdjunctionCoordinate a).symm

@[simp] theorem infinityAdjunctionFrame_one :
    infinityAdjunctionFrame a 1 = infinityAdjunctionGenerator a := rfl

/-- The genuine associated quasi-coherent sheaf on the ORIGINAL
affine infinity chart Spec B; no global scheme is invented. -/
abbrev infinityAdjunctionSheaf :=
  tilde (ModuleCat.of (B a) (infinityAdjunctionLine a))

/-- A sheaf isomorphism induced by the actual equation-normalized
linear equivalence, not by a selected free generator. -/
noncomputable def infinityAdjunctionSheafTrivialization :
    infinityAdjunctionSheaf a ≅
      SheafOfModules.unit (Spec (.of (B a))).ringCatSheaf :=
  ((tilde.functor (B a)).mapIso
    ((infinityAdjunctionCoordinate a).toModuleIso)).trans
    (tildeSelf (R := B a))

end ArithCoh.Mumford.WeierstrassChart
