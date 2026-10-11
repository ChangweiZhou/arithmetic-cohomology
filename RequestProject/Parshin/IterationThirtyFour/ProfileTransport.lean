import RequestProject.Parshin.IterationThirtyFour.GramTransport
import RequestProject.Parshin.IterationTwentyFive.Banana
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFour
open ArithCoh.Parshin.IterationTwentyFive

theorem epsilon_ramification_transport (a b r : ℝ) (hr : r≠0) :
    bananaEpsilon (a/r) (b/r)=bananaEpsilon a b/r := by
  have h := banana_epsilon_scale a b r⁻¹ (inv_ne_zero hr)
  simpa [div_eq_mul_inv,mul_comm] using h

def archSlope (a b r : ℝ) := (a+b+bananaEpsilon a b)/r

/-- Carries an external semistable analytic estimate through an actual
ramified parameter relation. No analytic theorem is declared as an axiom. -/
theorem delta_profile_transport (a b r L lz lp ll d Cδ CP : ℝ) (hr : r≠0)
    (hL : L= -r*lz)
    (hdelta : |d+(a+b+bananaEpsilon a b)*lz+6*lp|≤Cδ)
    (hperiod : |lp-ll|≤CP) :
    |d-archSlope a b r*L+6*ll|≤Cδ+6*CP := by
  have he : d-archSlope a b r*L+6*ll=
      (d+(a+b+bananaEpsilon a b)*lz+6*lp)-6*(lp-ll) := by
    unfold archSlope
    rw [hL]
    field_simp
    ring
  rw [he]
  calc
    _≤|d+(a+b+bananaEpsilon a b)*lz+6*lp|+|6*(lp-ll)| := abs_sub _ _
    _≤Cδ+6*CP := by rw [abs_mul];norm_num;linarith

/-- The coefficient comes from the already-proved graph energy package. -/
theorem two_bridge_arch_slope : archSlope 2 2 4=14/9 := by
  norm_num [archSlope,banana_epsilon_formula,bananaResistance]

private theorem four_error_bound (a b c d : ℝ) :
    |12*a-b-c-d|≤12*|a|+|b|+|c|+|d| := by
  have h1 := abs_sub (12*a-b-c) d
  have h2 := abs_sub (12*a-b) c
  have h3 := abs_sub (12*a) b
  have he : |12*a|=12*|a| := by rw [abs_mul];norm_num
  linarith

/-- Bounded-error arithmetic Noether consumer. The actual height, stable
boundary, delta and Noether comparisons are explicit premises. -/
theorem noether_profile_bound (L LL h D δ W Ch CD Cδ CN : ℝ)
    (hh : |h-((11/2)*L-(1/2)*LL)|≤Ch)
    (hD : |D-47*L|≤CD)
    (hδ : |δ-((14/9)*L-6*LL)|≤Cδ)
    (hN : |12*h-W-D-δ|≤CN) :
    |W-(157/9)*L|≤12*Ch+CD+Cδ+CN := by
  have he : W-(157/9)*L=
      12*(h-((11/2)*L-(1/2)*LL))-(D-47*L)-
      (δ-((14/9)*L-6*LL))-(12*h-W-D-δ) := by ring
  rw [he]
  exact (four_error_bound _ _ _ _).trans (by linarith)

/-- The thickness defect has a controlled error, rather than an unqualified
asymptotic assigned to a geometrically unidentified quantity. -/
theorem thickness_defect_bound (L D W CW CD : ℝ)
    (hW : |W-(157/9)*L|≤CW) (hD : |D-47*L|≤CD) :
    |W-3*D+(1112/9)*L|≤CW+3*CD := by
  have he : W-3*D+(1112/9)*L=(W-(157/9)*L)-3*(D-47*L) := by ring
  rw [he]
  calc
    _≤|W-(157/9)*L|+|3*(D-47*L)| := abs_sub _ _
    _≤CW+3*CD := by rw [abs_mul];norm_num;linarith
end ArithCoh.Parshin.IterationThirtyFour
