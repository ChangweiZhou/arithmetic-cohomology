import RequestProject.Parshin.PrymAllRational.FactorLower
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymAllRational
open PrymFixedModelRealization

def normalizedBoundary (u v : ℝ) : ℝ :=
  |boundaryHomogeneousValue (unitRepresentative u v).1 (unitRepresentative u v).2|
def proximity (A0 u v : ℝ) : ℝ := Real.log A0 - Real.log (normalizedBoundary u v)

theorem boundary_proximity_identity {u v : ℝ} (hR : 0 < radialLength u v)
    (hp : boundaryHomogeneousValue (unitRepresentative u v).1
      (unitRepresentative u v).2 ≠ 0) (A0 : ℝ) :
    Real.log |boundaryHomogeneousValue u v| =
      26*fubiniStudyHeight u v-proximity A0 u v+Real.log A0 := by
  rw [boundaryHomogeneousValue_log_normalize hR hp]
  unfold proximity normalizedBoundary
  ring

theorem boundary_proximity_error {u v D CD A0 : ℝ}
    (hR : 0 < radialLength u v)
    (hp : boundaryHomogeneousValue (unitRepresentative u v).1
      (unitRepresentative u v).2 ≠ 0)
    (hD : |D-Real.log (|boundaryHomogeneousValue u v|)| ≤ CD) :
    |D-(26*fubiniStudyHeight u v-proximity A0 u v)| ≤ CD+|Real.log A0| := by
  rw [boundary_proximity_identity hR hp A0] at hD
  obtain ⟨hl,hu⟩ := abs_le.mp hD
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log A0),le_abs_self (Real.log A0)]

/-- The scale is chosen once from the whole compact unit circle,
including boundary points; only the nonzero locus is logarithmized. -/
theorem global_proximity_scale : ∃ A0 : ℝ, 0 < A0 ∧ ∀ z ∈ unitCircle,
    boundaryHomogeneousValue z.1 z.2 ≠ 0 →
    1 ≤ Real.log A0-Real.log |boundaryHomogeneousValue z.1 z.2| := by
  obtain ⟨C,hC⟩ := compact_on_abs_bound unitCircle_compact
    boundaryHomogeneousValue_continuous.continuousOn
  let A0 := Real.exp 1 * (|C|+1)
  have hc : 0 < |C|+1 := by positivity
  have ha : 0 < A0 := mul_pos (Real.exp_pos _) hc
  refine ⟨A0,ha,?_⟩
  intro z hz hp
  have hb : |boundaryHomogeneousValue z.1 z.2| ≤ |C|+1 := by
    have ht := hC z hz
    linarith [le_abs_self C]
  have hlog := Real.log_le_log (abs_pos.mpr hp) hb
  have he : Real.log A0=1+Real.log (|C|+1) := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hc),Real.log_exp]
  rw [he]
  linarith

/-- A transverse actual section has norm |t| times a nonvanishing unit.
This identity is before any asymptotic estimate. -/
theorem transverse_section_identity {Xi t rho A0 : ℝ}
    (ht : t ≠ 0) (hrho : 0 < rho) (hsection : Xi=|t| * rho) :
    (Real.log A0-Real.log Xi)-(-Real.log |t|)=Real.log A0-Real.log rho := by
  rw [hsection,Real.log_mul (ne_of_gt (abs_pos.mpr ht)) (ne_of_gt hrho)]
  ring
end ArithCoh.Parshin.PrymAllRational
