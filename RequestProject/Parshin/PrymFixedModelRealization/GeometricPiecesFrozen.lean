import RequestProject.Parshin.PrymFixedModelRealization.GeometricPiecesCore
import RequestProject.RelativeCanonical.RegularRelations

/-!
# Checked source facts for the frozen double-conic pencil

These evaluations use the actual frozen coefficients and equations. They
prove that both displayed hypersurface equations are nonzero, the first
finite equation is regular over any domain, and the complete intersection
cannot contain the weighted-projective vertex. They also specialize the
proved quotient-ring overlap to a field parameter.

They do not prove the second equation regular modulo the first, the
Jacobian/transversality condition at the eight pencil base points, or the
stable weighted-Proj family and global direct-image descent. Those are
source-specific obligations, separate from the generic Rees theorem.
-/

noncomputable section
set_option autoImplicit false

open MvPolynomial
open ArithCoh.Parshin.PrymDoubleConic

namespace ArithCoh.Parshin.PrymFixedModelRealization

variable {R : Type*} [CommRing R]

/-- A checked coefficient witness for the actual finite quadratic equation. -/
theorem quadraticEquation_eval_unit (s : R) :
    MvPolynomial.eval ![1, 0, 1, 0] (quadraticEquation s) = 1 := by
  simp [quadraticEquation]

/-- The frozen quartic restricts to one on the coordinate axis. -/
theorem frozenQuartic_eval_unit :
    MvPolynomial.eval ![1, 0, 0, 0] (pencilQuartic (R := R)) = 1 := by
  simp [pencilQuartic]

/-- A checked witness for the actual infinity equation at every parameter. -/
theorem infinityEquation_eval_unit (r : R) :
    MvPolynomial.eval ![1, 0, 0] (infinityEquation r) = 1 := by
  simp [infinityEquation, infinityQuartic, infinityConic]

/-- On the weighted vertex axis the second equation is exactly `w²`. -/
theorem quarticEquation_eval_vertex (w : R) :
    MvPolynomial.eval ![0, 0, 0, w] (quarticEquation (R := R)) = w ^ 2 := by
  simp [quarticEquation, pencilQuartic]

section Nontrivial
variable [Nontrivial R]

theorem quadraticEquation_ne_zero (s : R) : quadraticEquation s ≠ 0 := by
  intro hz
  have he := quadraticEquation_eval_unit s
  rw [hz, map_zero] at he
  exact zero_ne_one he

theorem infinityEquation_ne_zero (r : R) : infinityEquation r ≠ 0 := by
  intro hz
  have he := infinityEquation_eval_unit r
  rw [hz, map_zero] at he
  exact zero_ne_one he

end Nontrivial

section Domain
variable [IsDomain R]

/-- The first defining equation of the actual finite pencil is regular,
with its nonvanishing proved from the frozen coordinates. -/
theorem quadraticEquation_isSMulRegular (s : R) :
    IsSMulRegular (MvPolynomial (Fin 4) R) (quadraticEquation s) := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro a ha
  change quadraticEquation s * a = 0 at ha
  exact (mul_eq_zero.mp ha).resolve_left (quadraticEquation_ne_zero s)

/-- Every tuple on the actual complete intersection having `X=Y=Z=0`
also has `w=0`. Thus no nonzero homogeneous representative is the vertex. -/
theorem finite_equations_exclude_vertex (s : R) (a : Fin 4 → R)
    (_hq : MvPolynomial.eval a (quadraticEquation s) = 0)
    (hf : MvPolynomial.eval a (quarticEquation (R := R)) = 0)
    (hX : a 0 = 0) (hY : a 1 = 0) (hZ : a 2 = 0) : a 3 = 0 := by
  have hw : a 3 ^ 2 = 0 := by
    simpa [quarticEquation, pencilQuartic, hX, hY, hZ] using hf
  exact sq_eq_zero_iff.mp hw

/-- The displayed frozen complete intersection has no vertex tuple with
nonzero weighted coordinate. The quadratic equation is not needed here. -/
theorem quartic_excludes_nonzero_vertex (w : R) (hw : w ≠ 0) :
    MvPolynomial.eval ![0, 0, 0, w] (quarticEquation (R := R)) ≠ 0 := by
  rw [quarticEquation_eval_vertex]
  exact pow_ne_zero _ hw

end Domain

section Field
variable {K : Type*} [Field K]

/-- Actual quotient-ring overlap for each nonzero field parameter. -/
def frozenPencilOverlapEquiv (s : K) (hs : s ≠ 0) :
    WeightedPencilRing s ≃ₐ[K] InfinityPencilRing s⁻¹ :=
  weightedPencilOverlapEquiv s s⁻¹ (mul_inv_cancel₀ hs)

/-- Under this actual quotient-ring isomorphism, the weighted coordinate
is exactly the eliminated conic coordinate `s⁻¹(XZ−Y²)`. -/
theorem frozenPencilOverlapEquiv_w (s : K) (hs : s ≠ 0) :
    frozenPencilOverlapEquiv s hs (finiteChartVariable s 3) =
      algebraMap K (InfinityPencilRing s⁻¹) s⁻¹ * infinityChartConic s⁻¹ :=
  finiteToInfinity_w s s⁻¹ (mul_inv_cancel₀ hs)

end Field

end ArithCoh.Parshin.PrymFixedModelRealization
