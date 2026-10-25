import GateAFiniteThetaOddFamilies
import TateCurvesTheta.Theta.Durfee

/-!
UNVERIFIED scalar comparison with the literal doubled cusp product.
The missing formal bridge is still evaluation of the completed-node adic
correction into this convergent product. No such map/equality is assumed here.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaSourceProduct
open TateCurvesTheta
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The correction factors, keeping the exact pinned product arguments. -/
def analyticCorrection (T : TateParameter K) (v : Kˣ) : K :=
  T.thetaProdFactor ((T.q : K) * -(v : K)) *
    T.thetaProdFactor ((T.q : K) * ((T.q : K) * -(v : K)⁻¹))

/-- Scalar value of (x^M-1)(y^M-1) times the actual cusp correction. -/
def analyticCusp (T : TateParameter K) (v : Kˣ) : K :=
  ((v : K)-1) * ((T.q : K)*(v : K)⁻¹-1) * analyticCorrection T v

/-- Exact sign and Euler normalization, without dividing through a cusp zero. -/
lemma analytic_cusp_product (T : TateParameter K) (v : Kˣ) :
    T.thetaProdFactor (-(T.q : K)) * analyticCusp T v =
      -(v : K) * T.theta (-v) := by
  unfold analyticCusp analyticCorrection
  rw [T.theta_eq_thetaProd, T.thetaProd_apply]
  simp only [Units.val_neg, inv_neg]
  rw [T.thetaProdFactor_eq (-(v : K)⁻¹),
    T.thetaProdFactor_eq ((T.q : K) * -(v : K)⁻¹)]
  field_simp [Units.ne_zero v]
  <;> ring

/-- Actual doubled degree-2N cusp scalar equals -u^N/Cq times the raw pullback.
The equation is multiplied by Cq, so it remains valid also at the actual cusps. -/
lemma actual_power_cusp_product (T : TateParameter K) (N : ℕ) (u : Kˣ) :
    T.thetaProdFactor (-(T.q : K)) * analyticCusp T (u^(2*N)) =
      -(u : K)^N * T.thetaOdd (u^N) := by
  rw [analytic_cusp_product]
  unfold TateParameter.thetaOdd
  rw [Units.val_pow_eq_pow_val]
  have hp : (u^N)^2 = u^(2*N) := by rw [← pow_mul, Nat.mul_comm N 2]
  rw [hp]
  simp only [Units.val_pow_eq_pow_val]
  have hv : (u : K)^(2*N) = (u : K)^N * (u : K)^N := by
    rw [show 2*N = N+N by omega, pow_add]
  rw [hv]
  ring

/-- Exact boundary support of the scalar cusp expression; no smaller open is chosen. -/
lemma analytic_cusp_zero_iff (T : TateParameter K) (v : Kˣ) :
    analyticCusp T v = 0 ↔ ∃ j : ℤ, (v : K) = (T.q : K)^j := by
  have hz : analyticCusp T v = 0 ↔ T.theta (-v) = 0 := by
    have h : (T.thetaProdFactor (-(T.q : K)) * analyticCusp T v = 0) ↔
        (-(v : K) * T.theta (-v) = 0) := by rw [analytic_cusp_product]
    simpa only [mul_eq_zero, T.thetaProdFactor_neg_q_ne_zero, false_or,
      neg_eq_zero, Units.ne_zero v] using h
  rw [hz, T.theta_eq_zero_iff]
  simp only [Units.val_neg, neg_inj]

end Iut.SourceFaithful.GateAFiniteThetaSourceProduct
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceProduct.actual_power_cusp_product
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceProduct.analytic_cusp_zero_iff
