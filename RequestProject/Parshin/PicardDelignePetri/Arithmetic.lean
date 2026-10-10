import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Conditional arithmetic-degree consequences of the Deligne/Petri route.
The geometric determinant-line and metric identities are explicit premises. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardDelignePetri

/-- Degree cancellation of the general four-term Deligne identity and duality. -/
theorem deligne_degree_cancellation (w h₂ h h₀ b : ℝ)
    (hp : w=h₂-2*h+h₀+b) (hd : h₀=h) : w=h₂-h+b := by linarith

/-- Petri and Deligne degree identities, retaining the metric ratio. -/
theorem deligne_petri_degree (w h₂ h i logP b : ℝ)
    (hp : h₂-4*h=i-logP) (hd : w=h₂-h+b) :
    w=3*h+i-logP+b := by linarith

/-- No Noether premise occurs in this elimination. -/
theorem exact_defect (w h₂ h d delta logP logS b : ℝ)
    (hp : h₂-4*h=2*d-logP) (hd : w=h₂-h+b)
    (hs : 9*h=3*d-logS) :
    w-3*(d+delta)=b-logP-logS/3-3*delta := by linarith

/-- The anomaly identity needed to match the older Noether expression is
additional analytic information, not silently stipulated to be zero. -/
theorem anomaly_consistency (b logP logS delta c : ℝ) :
    b-logP-logS/3-3*delta=c-(4/3)*logS-4*delta ↔
    b-logP=c-logS-delta := by constructor <;> intro h <;> linarith

/-- Normalization over all places above one prime gives I=2D and Sigma=3D. -/
theorem normalized_local_degrees {ι : Type*} (T : Finset ι)
    (n e f : ι → ℝ) (k degree logp : ℝ) (hdegree : degree≠0)
    (hn : ∀ v∈T, 6*n v=e v*k) (hef : ∑ v∈T,e v*f v=degree) :
    (∑ v∈T,2*n v*f v)*logp/degree=2*(k*logp/6) ∧
    (∑ v∈T,3*n v*f v)*logp/degree=3*(k*logp/6) := by
  have hh : 6*(∑ v∈T,n v*f v)=degree*k := by
    rw [Finset.mul_sum]
    calc
      _=∑ v∈T,(e v*f v)*k := by
        apply Finset.sum_congr rfl
        intro v hv
        linear_combination f v*(hn v hv)
      _=degree*k := by rw [←Finset.sum_mul,hef]
  have hsum (a : ℝ) : (∑ v∈T,a*n v*f v)=a*(∑ v∈T,n v*f v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  constructor
  · rw [hsum];field_simp;linear_combination logp*hh
  · rw [hsum];field_simp;linear_combination logp*hh

/-- Cubic-order section and quadratic-order Petri determinant multiply with
one cotangent factor; this asserts scalar/ideal data, not module equivalence. -/
theorem local_order_sum (n : ℤ) : 3*n=2*n+n := by ring

end ArithCoh.Parshin.PicardDelignePetri
