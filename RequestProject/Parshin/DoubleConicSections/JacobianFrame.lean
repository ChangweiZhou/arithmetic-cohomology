import RequestProject.Parshin.DoubleConicSections.JacobianTransition
import Mathlib.Tactic

/-!
# A single differential coefficient controls every derivation of the actual
# double-conic affine coordinate ring.

No smoothness, dualizing sheaf, or projective-scheme geometry is assumed.
The only extra inputs are explicit two-sided inverses for 2 and for
the discriminant 1-4*a^4 in the base ring. These are elementary scalar
conditions, not a hidden assertion about the geometry.

This file constructs the Jacobian Bezout witnesses and reconstructs all
three coordinate derivatives for EVERY target module and R-derivation.
The universal Kahler differential module is not claimed to be free here:
the corresponding linear equivalence will be a separate theorem.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]

/-- Explicit inverses for 2 and the parameter discriminant give actual
Jacobian Bezout coefficients in the real chart ring, not a pointwise
Jacobian statement. -/
theorem chart_jacobian_unit_of_scalar_inverses (a invTwo invDisc : R)
    (hTwo : invTwo * 2 = 1)
    (hDisc : invDisc * (1 - 4 * a ^ 4) = 1) :
    ∃ P Q : Chart R a,
      P * (2 * chartU a -
              4 * algebraMap R (Chart R a) a * chartZ a ^ 3) +
        Q * (8 * chartY a * chartZ a ^ 3) = 1 := by
  let b : Chart R a := algebraMap R (Chart R a) a
  let z : Chart R a := chartZ a
  let u : Chart R a := chartU a
  let y : Chart R a := chartY a
  let c : Chart R a := algebraMap R (Chart R a) invTwo
  let d : Chart R a := algebraMap R (Chart R a) invDisc
  obtain ⟨p, q, hpq⟩ := chart_discriminant_bezout a
  have hc : c * 2 = 1 := by
    change algebraMap R (Chart R a) invTwo * 2 = 1
    have h := congrArg (algebraMap R (Chart R a)) hTwo
    simpa only [map_mul, map_ofNat, map_one] using h
  have hd : d * (1 - 4 * b ^ 4) = 1 := by
    change algebraMap R (Chart R a) invDisc *
      (1 - 4 * (algebraMap R (Chart R a) a) ^ 4) = 1
    have h := congrArg (algebraMap R (Chart R a)) hDisc
    simpa only [map_mul, map_sub, map_one, map_ofNat, map_pow] using h
  have hc8 : c ^ 3 * 8 = 1 := by
    calc
      c ^ 3 * (8 : Chart R a) = (c * 2) ^ 3 := by ring
      _ = 1 := by rw [hc]; norm_num
  change (1 : Chart R a) - 4 * b ^ 4 =
    (u - 2 * b * z ^ 3) * p + (y * z ^ 3) * q at hpq
  refine ⟨d * c * p, d * c ^ 3 * q, ?_⟩
  change (d*c*p)*(2*u-4*b*z^3) + (d*c^3*q)*(8*y*z^3)=1
  calc
    _ = d * ((c*2)*((u-2*b*z^3)*p) +
              (c^3*8)*((y*z^3)*q)) := by ring
    _ = d * ((u-2*b*z^3)*p + (y*z^3)*q) := by rw [hc, hc8]; ring
    _ = d * (1-4*b^4) := by rw [← hpq]
    _ = 1 := hd

/-- Each actual R-derivation of the chart is determined by one coefficient.
The witness and all three coordinate formulas are derived from the
defining relations and the exhibited Bezout identity. -/
theorem chart_derivation_one_coefficient
    (a : R) {M : Type*} [AddCommGroup M]
    [Module (Chart R a) M] [Module R M]
    [IsScalarTower R (Chart R a) M]
    (D : Derivation R (Chart R a) M)
    (P Q : Chart R a)
    (hPQ : P * (2 * chartU a -
               4 * algebraMap R (Chart R a) a * chartZ a ^ 3) +
            Q * (8 * chartY a * chartZ a ^ 3) = 1) :
    ∃! eta : M,
      D (chartY a) =
        (2 * chartU a -
          4 * algebraMap R (Chart R a) a * chartZ a ^ 3) • eta ∧
      D (chartU a) = (8 * chartY a * chartZ a ^ 3) • eta ∧
      D (chartZ a) = (4 * chartY a * chartU a) • eta := by
  let b : Chart R a := algebraMap R (Chart R a) a
  let z : Chart R a := chartZ a
  let u : Chart R a := chartU a
  let y : Chart R a := chartY a
  let t : Chart R a := 2 * u - 4 * b * z ^ 3
  let j : Chart R a := 8 * y * z ^ 3
  let eta : M := P • D y + Q • D u
  have hunit : P*t+Q*j=1 := hPQ
  have hdu : t • D u = j • D y := derivation_eliminated_relation a D
  have hdy : t • eta = D y := by
    calc
      t • eta = (P*t) • D y + Q • (t • D u) := by
        dsimp [eta]
        rw [smul_add, smul_smul, smul_smul, mul_comm t P, mul_comm t Q]
      _ = (P*t) • D y + Q • (j • D y) := by rw [hdu]
      _ = (P*t+Q*j) • D y := by rw [smul_smul, add_smul]
      _ = D y := by rw [hunit]; exact one_smul _ 
  have hduu : j • eta = D u := by
    calc
      j • eta = P • (j • D y) + (Q*j) • D u := by
        dsimp [eta]
        rw [smul_add, smul_smul, smul_smul, mul_comm j P, mul_comm j Q]
      _ = P • (t • D u) + (Q*j) • D u := by rw [hdu]
      _ = (P*t+Q*j) • D u := by rw [smul_smul, add_smul]
      _ = D u := by rw [hunit]; exact one_smul _
  have hz : D z = (2*y) • D y + b • D u := by
    dsimp [z, y, b, u]
    exact (eq_sub_iff_add_eq.mp (derivation_y_relation a D)).symm
  have hdz : D z = (4*y*u) • eta := by
    calc
      D z = (2*y) • D y + b • D u := hz
      _ = (2*y) • (t • eta) + b • (j • eta) := by rw [hdy, hduu]
      _ = (2*y*t+b*j) • eta := by rw [smul_smul, smul_smul, add_smul]
      _ = (4*y*u) • eta := by
        congr 1
        dsimp [t, j]
        ring
  refine ⟨eta, ⟨hdy.symm, hduu.symm, hdz⟩, ?_⟩
  intro e he
  rcases he with ⟨hy, hu, _⟩
  calc
    e = (1 : Chart R a) • e := by rw [one_smul]
    _ = (P*t+Q*j) • e := by rw [hunit]
    _ = P • (t • e) + Q • (j • e) := by rw [add_smul, smul_smul, smul_smul]
    _ = P • D y + Q • D u := by rw [←hy, ←hu]
    _ = eta := rfl

/-- Directly combines the two scalar inverses with the universality of the
above one-coefficient theorem. This is the correct remaining local
smoothness content; global sheaf gluing is NOT an input. -/
theorem chart_all_derivations_one_coefficient
    (a invTwo invDisc : R)
    (hTwo : invTwo * 2 = 1)
    (hDisc : invDisc * (1 - 4 * a ^ 4) = 1)
    {M : Type*} [AddCommGroup M]
    [Module (Chart R a) M] [Module R M]
    [IsScalarTower R (Chart R a) M]
    (D : Derivation R (Chart R a) M) :
    ∃ P Q : Chart R a, ∃! eta : M,
      D (chartY a) =
        (2 * chartU a -
          4 * algebraMap R (Chart R a) a * chartZ a ^ 3) • eta ∧
      D (chartU a) = (8 * chartY a * chartZ a ^ 3) • eta ∧
      D (chartZ a) = (4 * chartY a * chartU a) • eta := by
  obtain ⟨P,Q,hPQ⟩ := chart_jacobian_unit_of_scalar_inverses a invTwo invDisc hTwo hDisc
  exact ⟨P,Q,chart_derivation_one_coefficient a D P Q hPQ⟩

end ArithCoh.Parshin.DoubleConicSections
