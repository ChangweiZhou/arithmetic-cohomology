module
public import RequestProject.Mumford.PrincipalConormalNormalDualUnit
public import RequestProject.Mumford.PlaneAdjunctionIsomorphism

/-!
# Unit equation changes in the ORIGINAL plane adjunction

Leibniz gives d(uF)=u dF+F du, so its base-changed original conormal
is scaled by u. Evaluating the inverse-reframed normal functional on
[uF] cancels this factor in the existing adjunctionEquiv.
The full chart transport to the separately presented quotient by uF
is not asserted here. Lean source candidate pending compilation.
-/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.PlaneEquationUnitAdjunction
open PrincipalConormalFrame PrincipalConormalUnit PrincipalConormalNormalDualUnit
open PlaneSmoothResidue PlaneResidueNaturality
open KaehlerDifferential TensorProduct

section Plane

variable (R : Type*) [CommRing R] (F : Ambient R)

/-- The ORIGINAL base-changed Kähler relation itself transforms by the
ambient unit.  This is the Leibniz rule in the actual polynomial
module, followed by the original quotient killing F * d(u). -/
theorem planeEquation_derivative_unit (u : (Ambient R)ˣ) :
    (1 : PlaneRing R F) ⊗ₜ[Ambient R]
      D R (Ambient R) ((u : Ambient R) * F) =
      (Ideal.Quotient.mk (Ideal.span {F}) (u : Ambient R)) •
        PlaneSmoothResidue.df R F := by
  rw [Derivation.leibniz, tmul_add, tmul_smul, tmul_smul,
    ← algebraMap_smul (PlaneRing R F) (u : Ambient R),
    ← algebraMap_smul (PlaneRing R F) F,
    PlaneSmoothResidue.algebraMap_equation, zero_smul, add_zero,
    PlaneSmoothResidue.algebraMap_ambient]
  rfl

/-- The ACTUAL intrinsic Kähler quotient kills the transformed
principal equation relation, not just the coefficient of its conormal.
This follows from the original first fundamental sequence producer. -/
theorem planeEquation_derivative_unit_vanishes (u : (Ambient R)ˣ) :
    (PlaneSmoothResidue.formsMap R F)
      ((1 : PlaneRing R F) ⊗ₜ[Ambient R]
        D R (Ambient R) ((u : Ambient R) * F)) = 0 := by
  rw [planeEquation_derivative_unit R F u, map_smul]
  have hdf : (PlaneSmoothResidue.formsMap R F) (PlaneSmoothResidue.df R F) = 0 :=
    (LinearMap.mem_ker).mp (PlaneSmoothResidue.df_mem_ker R F)
  rw [hdf, smul_zero]

variable (hF : F ∈ nonZeroDivisors (Ambient R))
    (hDer : IsUnit (partialCoordinate R F 1))

/-- In the existing plane adjunction equivalence, inverse reframing
of the ACTUAL conormal-normal dual contributes precisely the inverse
residue unit, with the ORIGINAL ambient determinant held fixed. -/
theorem planeAdjunction_reframe_tmul
    (u : (Ambient R)ˣ) (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer
        (t ⊗ₜ normalReframe F u φ) =
      residueUnitInv F u •
        PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer (t ⊗ₜ φ) := by
  rw [PlaneAdjunctionIsomorphism.adjunctionEquiv_tmul,
    PlaneAdjunctionIsomorphism.adjunctionEquiv_tmul]
  have hclass : (normalReframe F u φ) (equationClass R F) =
      residueUnitInv F u * φ (equationClass R F) := by
    have h := normalReframe_coordinate F hF u φ
    rw [normalFrame_apply, normalFrame_apply] at h
    exact h
  rw [hclass, smul_smul]
  congr 1
  ring

/-- **Equation-unit cancellation against the real plane adjunction.**
The coefficient computed by evaluating the reframed normal dual on
[uf] gives exactly the original plane adjunction value on pure tensors.
This uses the ORIGINAL determinantFrame and residueEquiv; it is not a
new target-shaped local isomorphism. -/
theorem planeAdjunction_equation_unit_cancellation
    (u : (Ambient R)ˣ) (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    (RelativeCanonical.determinantFrame
        (PlaneSmoothResidue.formsBasis R F) t *
        normalUnitEvaluation F u (normalReframe F u φ)) •
          (residueEquiv hDer).symm 1 =
      PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer (t ⊗ₜ φ) := by
  rw [normalReframe_cancellation F hF u φ, normalFrame_apply]
  exact (PlaneAdjunctionIsomorphism.adjunctionEquiv_tmul R F hF hDer t φ).symm

end Plane
end ArithCoh.Mumford.PlaneEquationUnitAdjunction
