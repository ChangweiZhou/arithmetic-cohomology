module

public import RequestProject.Mumford.WeierstrassHodgeReframeDifferentials

/-!
# Scaling the original Weierstrass residue differential in the true Kaehler module

The earlier module proved that BOTH residue equations transport through the
unipotent x-translation and y-shear. This companion covers the remaining
weighted scaling. For a base-constant unit `u`, put

  x' = u^2 x, y' = u^3 y, omega' = u^(-1) omega.

The original horizontal and vertical Jacobians transform with weights four
and three, respectively. The actual Kaehler derivation kills the powers of a
base-constant `u`, so the *same* residue equations hold for the scaled
coefficient chart and the transported differential omega'. The inverse-unit
factor is forced, not supplied as a comparison scalar.

This is the missing differential-weight companion to the already proved
integral discriminant weight-12 formula. It remains a LOCAL, original-form
normalization: attaching this to the genuine coordinate scheme isomorphisms,
the proper dualizing sheaf, the global Hodge determinant and the general
genus Mumford section are separate geometric tasks.

SOURCE CANDIDATE. No Lean compilation, Lake build, CI, or axiom audit was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open KaehlerDifferential

namespace ArithCoh.Mumford.WeierstrassChart

section OriginalKaehlerScaling

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

abbrev reframeScaleD : Derivation R S Ω[S⁄R] :=
  KaehlerDifferential.D R S

/-- Derivation of the square of a base-constant unit is exactly zero;
this does not divide by 2. -/
theorem d_unit_square_zero (u : Sˣ)
    (hu : reframeScaleD (R := R) (u : S) = 0) :
    reframeScaleD (R := R) ((u : S) ^ 2) = 0 := by
  rw [pow_two]
  rw [(reframeScaleD (R := R)).leibniz, hu]
  simp

/-- Derivation of the cube of a base-constant unit is exactly zero;
this does not divide by 3. -/
theorem d_unit_cube_zero (u : Sˣ)
    (hu : reframeScaleD (R := R) (u : S) = 0) :
    reframeScaleD (R := R) ((u : S) ^ 3) = 0 := by
  have hsq := d_unit_square_zero (R := R) u hu
  rw [show (u : S) ^ 3 = (u : S) ^ 2 * (u : S) by ring,
    (reframeScaleD (R := R)).leibniz, hu, hsq]
  simp

/-- Actual derivative of the scaled x-coordinate, with exact weight 2. -/
theorem d_unit_square_mul (u : Sˣ)
    (hu : reframeScaleD (R := R) (u : S) = 0) (x : S) :
    reframeScaleD (R := R) ((u : S) ^ 2 * x) =
      (u : S) ^ 2 • reframeScaleD (R := R) x := by
  rw [(reframeScaleD (R := R)).leibniz, d_unit_square_zero (R := R) u hu]
  simp

/-- Actual derivative of the scaled y-coordinate, with exact weight 3. -/
theorem d_unit_cube_mul (u : Sˣ)
    (hu : reframeScaleD (R := R) (u : S) = 0) (y : S) :
    reframeScaleD (R := R) ((u : S) ^ 3 * y) =
      (u : S) ^ 3 • reframeScaleD (R := R) y := by
  rw [(reframeScaleD (R := R)).leibniz, d_unit_cube_zero (R := R) u hu]
  simp

/-- The unit coefficient required by the vertical residue equation:
weight three of J, minus one of omega, gives weight two of dx. -/
theorem unit_cube_mul_inv (u : Sˣ) :
    (u : S) ^ 3 * ((u⁻¹ : Sˣ) : S) = (u : S) ^ 2 := by
  calc
    (u : S) ^ 3 * ((u⁻¹ : Sˣ) : S) =
        (u : S) ^ 2 * ((u : S) * ((u⁻¹ : Sˣ) : S)) := by ring
    _ = (u : S) ^ 2 := by simp

/-- The unit coefficient required by the horizontal residue equation:
weight four of G, minus one of omega, gives weight three of dy. -/
theorem unit_four_mul_inv (u : Sˣ) :
    (u : S) ^ 4 * ((u⁻¹ : Sˣ) : S) = (u : S) ^ 3 := by
  calc
    (u : S) ^ 4 * ((u⁻¹ : Sˣ) : S) =
        (u : S) ^ 3 * ((u : S) * ((u⁻¹ : Sˣ) : S)) := by ring
    _ = (u : S) ^ 3 := by simp

/-- The two ORIGINAL Weierstrass residue equations remain satisfied
after weighted scaling of the actual coefficient chart, true Kaehler
coordinate differentials and the SAME omega with forced weight -1.

This proves the weight of the *geometric differential equations*, not an
assumed line-bundle isomorphism or the global Mumford section. -/
theorem residue_equations_scale
    (a : WeierstrassChart S) (u : Sˣ)
    (hu : reframeScaleD (R := R) (u : S) = 0)
    (x y : S) (omega : Ω[S⁄R])
    (hJ : verticalJacobian a x y • omega = reframeScaleD (R := R) x)
    (hG : horizontalJacobian a x y • omega = reframeScaleD (R := R) y) :
    verticalJacobian (scale a (u : S))
        ((u : S) ^ 2 * x) ((u : S) ^ 3 * y) •
      (((u⁻¹ : Sˣ) : S) • omega) =
        reframeScaleD (R := R) ((u : S) ^ 2 * x) ∧
    horizontalJacobian (scale a (u : S))
        ((u : S) ^ 2 * x) ((u : S) ^ 3 * y) •
      (((u⁻¹ : Sˣ) : S) • omega) =
        reframeScaleD (R := R) ((u : S) ^ 3 * y) := by
  constructor
  · rw [verticalJacobian_scale, d_unit_square_mul (R := R) u hu x]
    calc
      ((u : S) ^ 3 * verticalJacobian a x y) •
          (((u⁻¹ : Sˣ) : S) • omega) =
          ((u : S) ^ 3 * ((u⁻¹ : Sˣ) : S)) •
            (verticalJacobian a x y • omega) := by
              simp only [smul_smul]
              congr 1
              ring
      _ = (u : S) ^ 2 • reframeScaleD (R := R) x := by
        rw [unit_cube_mul_inv u, hJ]
  · rw [horizontalJacobian_scale, d_unit_cube_mul (R := R) u hu y]
    calc
      ((u : S) ^ 4 * horizontalJacobian a x y) •
          (((u⁻¹ : Sˣ) : S) • omega) =
          ((u : S) ^ 4 * ((u⁻¹ : Sˣ) : S)) •
            (horizontalJacobian a x y • omega) := by
              simp only [smul_smul]
              congr 1
              ring
      _ = (u : S) ^ 3 • reframeScaleD (R := R) y := by
        rw [unit_four_mul_inv u, hG]

end OriginalKaehlerScaling

end ArithCoh.Mumford.WeierstrassChart
