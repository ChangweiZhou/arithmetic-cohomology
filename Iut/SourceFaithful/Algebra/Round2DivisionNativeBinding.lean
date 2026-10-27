import Iut.SourceFaithful.Algebra.Round2Division
import GateANativeThetaTateAddition
import TateCurvesTheta.TateCurve.Weierstrass

/-! Bind the returned derivative and multiplied psi2 identity to the SAME
local Tate coordinates. The difference identity is derived from the checked
actual addition theorem. No higher multiplication or original E is assumed. -/
noncomputable section
namespace Iut.SourceFaithful.Round2DivisionNativeBinding
open TateCurvesTheta
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] (T : TateParameter K)

theorem theta_library (u : Kˣ) :
    GateAKernels.Task1.theta (T.q : K) (u : K) = T.theta u := rfl

theorem eisenstein_s1 : GateAKernels.Round2.Division.s1 (T.q : K) = T.eisenstein 1 := by
  simp only [GateAKernels.Round2.Division.s1, TateParameter.eisenstein, pow_one]

theorem X_library (u : Kˣ) : GateAKernels.Round2.Division.Xq (T.q : K) (u : K) = T.X u := by
  unfold GateAKernels.Round2.Division.Xq TateParameter.X
  rw [← eisenstein_s1]
  rfl

theorem Y_library (u : Kˣ) : GateAKernels.Round2.Division.Yq (T.q : K) (u : K) = T.Y u := by
  unfold GateAKernels.Round2.Division.Yq TateParameter.Y
  rw [← eisenstein_s1]
  rfl

theorem difference_library : GateAKernels.Round2.Division.DifferenceLemma (T.q : K) := by
  intro u v hu0 hv0 hu hv
  have h := GateANativeThetaTateAddition.normalized_theta_addition T
    (Units.mk0 u hu0) (Units.mk0 v hv0) hu hv
  simpa only [← X_library, ← theta_library, Units.val_mk0,
    Units.val_neg, Units.val_mul, Units.val_div_eq_div_val] using h

theorem actual_X_coordinate_derivative (u : Kˣ)
    (hu : ∀ m : ℤ, (T.q : K)^m * (u : K) ≠ 1) :
    HasDerivAt (GateAKernels.Round2.Division.Xq (T.q : K))
      ((2 * T.Y u + T.X u) / (u : K)) (u : K) := by
  simpa only [X_library, Y_library] using
    GateAKernels.Round2.Division.hasDerivAt_Xq (T.q : K) (u : K) T.q.ne_zero T.norm_lt_one u.ne_zero hu

theorem psi_two_library (u : Kˣ) :
    (T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u) = 2 * T.Y u + T.X u := by
  rw [GateAKernels.DivisionThetaMultiplication.psi_two_eval]
  simp only [TateParameter.tateCurve, one_mul, add_zero]

theorem actual_psi_two_sigma (u : Kˣ)
    (hu : ∀ m : ℤ, (T.q : K)^m * (u : K) ≠ 1) :
    (T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u) *
        (GateAKernels.DivisionThetaMultiplication.Dmul (T.q : K) (u : K))^4 =
      -(GateAKernels.ThetaTriple.euler (T.q : K)^9) * (u : K) *
        GateAKernels.DivisionThetaMultiplication.Dmul (T.q : K) ((u : K)^2) := by
  rw [psi_two_library]
  have h := GateAKernels.Round2.Division.psi2_D_identity (T.q : K) (u : K) T.q.ne_zero T.norm_lt_one
    (difference_library T) u.ne_zero hu
  simpa only [X_library, Y_library] using h

end Iut.SourceFaithful.Round2DivisionNativeBinding
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.theta_library
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.eisenstein_s1
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.X_library
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.Y_library
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.difference_library
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.actual_X_coordinate_derivative
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.psi_two_library
#print axioms Iut.SourceFaithful.Round2DivisionNativeBinding.actual_psi_two_sigma
