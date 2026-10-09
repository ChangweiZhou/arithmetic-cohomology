import RequestProject.Parshin.IterationTwentyFour.CotreePacket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The inclusion weights are derivatives of the actual logarithmic packet,
not just an analogy with probabilities. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyFour
variable {E : Type*} [DecidableEq E]

def edgeCoefficient (bases : Finset (Finset E)) (l : E → ℝ) (e : E) : ℝ :=
  ∑ S ∈ bases, if e ∈ S then ∏ f ∈ S.erase e, l f else 0

def edgeRemainder (bases : Finset (Finset E)) (l : E → ℝ) (e : E) : ℝ :=
  ∑ S ∈ bases, if e ∈ S then 0 else ∏ f ∈ S, l f

theorem packet_update_affine (bases : Finset (Finset E)) (l : E → ℝ) (e : E) (x : ℝ) :
    packet bases (Function.update l e x) = x * edgeCoefficient bases l e + edgeRemainder bases l e := by
  unfold packet edgeCoefficient edgeRemainder
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases he : e ∈ S
  · simp only [he, if_true, add_zero]
    rw [← Finset.mul_prod_erase S (Function.update l e x) he, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro f hf
    exact Function.update_of_ne (Finset.mem_erase.mp hf).1 x l
  · simp only [he, if_false, mul_zero, zero_add]
    apply Finset.prod_congr rfl
    intro f hf
    have hfe : f ≠ e := by intro h; subst f; exact he hf
    exact Function.update_of_ne hfe x l

theorem inclusionMass_coefficient (bases : Finset (Finset E)) (l : E → ℝ) (e : E) :
    inclusionMass bases l e = l e * edgeCoefficient bases l e := by
  unfold inclusionMass edgeCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _
  by_cases he : e ∈ S
  · simp only [he, if_true]
    exact (Finset.mul_prod_erase S l he).symm
  · simp [he]

theorem packet_edge_hasDerivAt (bases : Finset (Finset E)) (l : E → ℝ) (e : E) (x : ℝ) :
    HasDerivAt (fun y => packet bases (Function.update l e y)) (edgeCoefficient bases l e) x := by
  have h := ((hasDerivAt_id x).mul_const (edgeCoefficient bases l e)).add_const
    (edgeRemainder bases l e)
  simpa only [one_mul, ← packet_update_affine] using h

theorem log_packet_edge_hasDerivAt {bases : Finset (Finset E)} (hn : bases.Nonempty)
    {l : E → ℝ} (hl : ∀ e, 0 < l e) (e : E) :
    HasDerivAt (fun x => Real.log (packet bases (Function.update l e x)))
      (inclusionWeight bases l e / l e) (l e) := by
  have hv : packet bases (Function.update l e (l e)) = packet bases l := by
    rw [Function.update_eq_self]
  have h := (packet_edge_hasDerivAt bases l e (l e)).log (by rw [hv]; exact (packet_positive hn hl).ne')
  rw [hv] at h
  have hcoeff : edgeCoefficient bases l e / packet bases l = inclusionWeight bases l e / l e := by
    unfold inclusionWeight
    rw [inclusionMass_coefficient]
    field_simp [hl e |>.ne', (packet_positive hn hl).ne']
  rw [hcoeff] at h
  exact h

end ArithCoh.Parshin.IterationTwentyFour
