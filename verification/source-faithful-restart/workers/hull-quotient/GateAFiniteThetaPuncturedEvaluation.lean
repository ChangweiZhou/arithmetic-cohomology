import GateAFiniteThetaCoordinateEvaluation

/-! SOURCE ONLY: faithful actual Tate-coordinate evaluation after removing the
zero locus of a NONZERO coordinate polynomial. The source cusp polynomial and
its nonzero proof must be instantiated from original data, not postulated. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaPuncturedEvaluation
open TateCurvesTheta GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def restrictedEvaluation (C : TateParameter K) (h12 : (12 : K) ≠ 0)
    (P : WeierstrassCurve.Affine.CoordinateRing (Curve C)) :
    WeierstrassCurve.Affine.CoordinateRing (Curve C) →ₐ[K]
      ({u : OffOrbit C // evaluationAlg C h12 P u ≠ 0} → K) where
  toFun r u := evaluationAlg C h12 r u.1
  map_one' := by funext u; simp
  map_mul' r s := by funext u; simp
  map_zero' := by funext u; simp
  map_add' r s := by funext u; simp
  commutes' a := by funext u; simp

/-- No analytic density/identity theorem is assumed: multiply by P, use the
ALREADY PROVED full actual coordinate evaluation injection, then cancel P. -/
theorem restrictedEvaluation_injective (C : TateParameter K) (h12 : (12 : K) ≠ 0)
    (P : WeierstrassCurve.Affine.CoordinateRing (Curve C)) (hP : P ≠ 0) :
    Function.Injective (restrictedEvaluation C h12 P) := by
  apply (injective_iff_map_eq_zero (restrictedEvaluation C h12 P)).mpr
  intro r hr
  have hm : evaluationAlg C h12 (r*P) = 0 := by
    funext u
    change evaluationAlg C h12 (r*P) u = 0
    rw [map_mul, Pi.mul_apply]
    by_cases hu : evaluationAlg C h12 P u = 0
    · rw [hu,mul_zero]
    · have hz := congrFun hr ⟨u,hu⟩
      change evaluationAlg C h12 r u = 0 at hz
      rw [hz,zero_mul]
  have hzero : r*P=0 := by
    apply evaluation_injective C h12
    change evaluation C h12 (r*P) = 0 at hm
    simpa only [map_zero] using hm
  exact (mul_eq_zero.mp hzero).resolve_right hP

end Iut.SourceFaithful.GateAFiniteThetaPuncturedEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaPuncturedEvaluation.restrictedEvaluation_injective
