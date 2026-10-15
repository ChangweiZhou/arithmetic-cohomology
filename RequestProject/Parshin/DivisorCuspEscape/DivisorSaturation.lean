import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DivisorCuspEscape.Divisors
variable {X : Type*}
/-- Rational divisors on a set of closed points, weighted by residue degrees.
The application to a particular proper curve is a geometric input. -/
def degree (w : X → ℚ) (D : X →₀ ℚ) : ℚ := Finsupp.weight w D

theorem degree_add (w : X → ℚ) (D E : X →₀ ℚ) :
    degree w (D+E)=degree w D+degree w E := map_add _ _ _
theorem degree_sub (w : X → ℚ) (D E : X →₀ ℚ) :
    degree w (D-E)=degree w D-degree w E := map_sub _ _ _

theorem effective_degree_zero (w : X → ℚ) (hw : ∀ x, 0<w x)
    (D : X →₀ ℚ) (hD : ∀ x, 0 ≤ D x) (hd : degree w D=0) : D=0 := by
  classical
  apply Finsupp.ext
  intro x
  by_contra hx
  have hmem : x ∈ D.support := Finsupp.mem_support_iff.mpr hx
  have hpos : 0 < D.sum (fun x a => a*w x) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hD i) (hw i).le)
      ⟨x,hmem,mul_pos (lt_of_le_of_ne (hD x) (Ne.symm hx)) (hw x)⟩
  change D.sum (fun x a => a*w x)=0 at hd
  linarith

theorem effective_degree_nonneg (w : X → ℚ) (hw : ∀ x, 0<w x)
    (D : X →₀ ℚ) (hD : ∀ x, 0 ≤ D x) : 0 ≤ degree w D :=
  Finsupp.sum_nonneg' (fun i => mul_nonneg (hD i) (hw i).le)

/-- Equality of degrees upgrades an effective lower divisor to exact equality.
This eliminates every possible additional point of support. -/
theorem complete_of_equal_degree (w : X → ℚ) (hw : ∀ x, 0<w x)
    (D known : X →₀ ℚ) (hlower : ∀ x, known x ≤ D x)
    (hdegree : degree w D=degree w known) : D=known := by
  have hz : D-known=0 := effective_degree_zero w hw (D-known)
    (fun x => sub_nonneg.mpr (hlower x)) (by rw [degree_sub,hdegree,sub_self])
  exact sub_eq_zero.mp hz

/-- Saturation of the genus-three Petri degree gives all three exact divisors.
H0 and S0 are the divisors supplied by the proper stable charts; the identity
9 lambda=H+D0+3 D1 and those chart identifications are explicit hypotheses. -/
theorem petri_divisor_completion (w : X → ℚ) (hw : ∀ x, 0<w x)
    (H D0 D1 H0 S0 : X →₀ ℚ)
    (hH : ∀ x, H0 x ≤ H x) (hD0 : ∀ x, 0 ≤ D0 x)
    (hD1 : ∀ x, S0 x ≤ D1 x)
    (hknownH : degree w H0=9) (hknownS : degree w S0=9)
    (hpetri : degree w H+degree w D0+3*degree w D1=36) :
    H=H0 ∧ D0=0 ∧ D1=S0 := by
  have hh := effective_degree_nonneg w hw (H-H0) (fun x => sub_nonneg.mpr (hH x))
  have hs := effective_degree_nonneg w hw (D1-S0) (fun x => sub_nonneg.mpr (hD1 x))
  have hd := effective_degree_nonneg w hw D0 hD0
  rw [degree_sub,hknownH] at hh
  rw [degree_sub,hknownS] at hs
  have hdegH : degree w H=degree w H0 := by linarith
  have hdegS : degree w D1=degree w S0 := by linarith
  have hdeg0 : degree w D0=0 := by linarith
  exact ⟨complete_of_equal_degree w hw H H0 hH hdegH,
    effective_degree_zero w hw D0 hD0 hdeg0,
    complete_of_equal_degree w hw D1 S0 hD1 hdegS⟩

theorem no_extra_support (D known : X →₀ ℚ) (heq : D=known)
    (x : X) (hx : x ∉ known.support) : D x=0 := by
  rw [heq]; exact not_not.mp (fun hn => hx (Finsupp.mem_support_iff.mpr hn))

theorem normalized_pushforward_degrees :
    (4:ℚ)/24+7/12=9/12 ∧ 4/6=8/12 ∧ 4*(8/12-9/12)= -(1/3) := by norm_num
end ArithCoh.Parshin.DivisorCuspEscape.Divisors
