import RequestProject.Mumford.NodeChartUnit

/-! The original unit-rescaling coordinate morphism is an actual algebra
equivalence. Its inverse comes from inverse polynomial rescaling, before any
conormal, determinant, or frame-coordinate transport is considered. -/

noncomputable section
set_option autoImplicit false
open ArithCoh.Mumford

namespace ArithCoh.Mumford.NodeChartUnit

variable {R : Type*} [CommRing R]

theorem unitChartPolynomial_inverse (u : Rˣ) (e : ℕ) :
    (unitChartPolynomial u e).comp (unitChartPolynomial u⁻¹ e) =
      AlgHom.id R (NodeAmbient R) := by
  have hu : (MvPolynomial.C (↑u⁻¹ : R) : NodeAmbient R) ^ e *
      MvPolynomial.C (↑u : R) ^ e = 1 := by
    rw [← mul_pow, ← map_mul]
    simp
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [unitChartPolynomial, ← mul_assoc, hu]

/-- Actual polynomial coordinate equivalence, retaining the literal original
forward substitution rather than replacing it by a chosen frame map. -/
def unitChartPolynomialEquiv (u : Rˣ) (e : ℕ) :
    NodeAmbient R ≃ₐ[R] NodeAmbient R :=
  AlgEquiv.ofAlgHom (unitChartPolynomial u e) (unitChartPolynomial u⁻¹ e)
    (unitChartPolynomial_inverse u e)
    (by simpa only [inv_inv] using unitChartPolynomial_inverse u⁻¹ e)

theorem unitChartPolynomialEquiv_apply (u : Rˣ) (e : ℕ) (p : NodeAmbient R) :
    unitChartPolynomialEquiv u e p = unitChartPolynomial u e p := rfl

/-- Descend the actual polynomial equivalence through the original nodal
equation ideals; their equality follows from the unit multiple of the equation. -/
def unitChartNodeEquiv (u : Rˣ) (t : R) (e : ℕ) :
    NodeRing R (((u : R) * t) ^ e) ≃ₐ[R] NodeRing R (t ^ e) :=
  Ideal.quotientEquivAlg (Ideal.span {nodeEquation R (((u : R) * t) ^ e)})
    (Ideal.span {nodeEquation R (t ^ e)}) (unitChartPolynomialEquiv u e) (by
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {nodeEquation R (t ^ e)} =
        Ideal.span {unitChartPolynomial u e (nodeEquation R (((u : R) * t) ^ e))}
      rw [unitChartPolynomial_nodeEquation]
      have hu : IsUnit (MvPolynomial.C ((u : R) ^ e) : NodeAmbient R) := by
        simpa only [Units.val_pow_eq_pow_val] using
          (Units.isUnit (u ^ e)).map (MvPolynomial.C : R →+* NodeAmbient R)
      rw [Ideal.span_singleton_mul_left_unit hu])

/-- The algebra equivalence has exactly the existing original chart map as
its forward leg. This equality is derived on actual quotient classes. -/
theorem unitChartNodeEquiv_toAlgHom (u : Rˣ) (t : R) (e : ℕ) :
    (unitChartNodeEquiv u t e).toAlgHom = unitChartNodeAlgHom u t e := by
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change unitChartNodeEquiv u t e (Ideal.Quotient.mk _ p) = _
  rw [unitChartNodeEquiv, Ideal.quotientEquivAlg_mk, unitChartPolynomialEquiv_apply,
    unitChartNodeAlgHom, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  rfl

/-- The inverse genuinely reverses the original geometric chart morphism. -/
theorem unitChartNodeEquiv_inverse (u : Rˣ) (t : R) (e : ℕ)
    (z : NodeRing R (((u : R) * t) ^ e)) :
    (unitChartNodeEquiv u t e).symm (unitChartNodeAlgHom u t e z) = z := by
  rw [← unitChartNodeEquiv_toAlgHom]
  exact (unitChartNodeEquiv u t e).symm_apply_apply z

end ArithCoh.Mumford.NodeChartUnit
