import RequestProject.Parshin.PrymAllRational.Proximity
import RequestProject.Parshin.PrymCommonCover.Analytic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymAllRational

/-- Bounded change of node length has vanishing relative error and therefore
vanishing logarithmic error. No final profile is assumed. -/
theorem log_length_change {X : Type*} {l : Filter X} {L Lt : X → ℝ} {c : ℝ}
    (hLt : Tendsto Lt l atTop)
    (hchange : Tendsto (fun x => L x-Lt x) l (𝓝 c)) :
    Tendsto (fun x => Real.log (L x)-Real.log (Lt x)) l (𝓝 0) := by
  have hd := hchange.div_atTop hLt
  have hr : Tendsto (fun x => L x/Lt x) l (𝓝 (1:ℝ)) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add hd
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hLt.eventually (eventually_gt_atTop (0:ℝ))] with x hx
    field_simp
    <;> ring
  have hlog := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hr
  apply (show Tendsto (fun x => Real.log (L x/Lt x)) l (𝓝 0) by simpa using hlog).congr'
  filter_upwards [hLt.eventually (eventually_gt_atTop (0:ℝ)),
    hr.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1))] with x ht hx
  have hL : L x ≠ 0 := by
    have := (div_pos_iff.mp hx)
    rcases this with h | h <;> linarith [h.1,h.2]
  exact Real.log_div hL (ne_of_gt ht)

theorem transverse_section_limit {X : Type*} {l : Filter X}
    {Xi t rho : X → ℝ} {rho0 A0 : ℝ}
    (hrho : Tendsto rho l (𝓝 rho0)) (hpositive : 0 < rho0)
    (ht : ∀ᶠ x in l, t x ≠ 0)
    (hsection : ∀ᶠ x in l, Xi x=|t x| * rho x) :
    Tendsto (fun x => (Real.log A0-Real.log (Xi x))-(-Real.log |t x|))
      l (𝓝 (Real.log A0-Real.log rho0)) := by
  have hlog := (Real.continuousAt_log (ne_of_gt hpositive)).tendsto.comp hrho
  apply (tendsto_const_nhds.sub hlog).congr'
  filter_upwards [ht,hsection,hrho.eventually (eventually_gt_nhds hpositive)] with x hx hs hp
  exact (transverse_section_identity hx hp hs).symm

/-- Transport both standard one-node local remainders to the global
proximity variable. The change constant affects delta, but not loglog. -/
theorem transport_node_remainders {X : Type*} {l : Filter X}
    {phi delta L Lt : X → ℝ} {c rp rd : ℝ}
    (hLt : Tendsto Lt l atTop)
    (hchange : Tendsto (fun x => L x-Lt x) l (𝓝 c))
    (hp : Tendsto (fun x => phi x-(1/2:ℝ)*Real.log (Lt x)) l (𝓝 rp))
    (hd : Tendsto (fun x => delta x-(11/9:ℝ)*Lt x+6*Real.log (Lt x)) l (𝓝 rd)) :
    Tendsto (fun x => phi x-(1/2:ℝ)*Real.log (L x)) l (𝓝 rp) ∧
    Tendsto (fun x => delta x-(11/9:ℝ)*L x+6*Real.log (L x))
      l (𝓝 (rd-(11/9:ℝ)*c)) := by
  have hlog := log_length_change hLt hchange
  constructor
  · have ht := hp.sub ((tendsto_const_nhds (x := (1/2:ℝ))).mul hlog)
    convert ht using 1 <;> first | (funext x; dsimp; ring) | (dsimp; ring)
  · have ht := (hd.sub ((tendsto_const_nhds (x := (11/9:ℝ))).mul hchange)).add
      ((tendsto_const_nhds (x := (6:ℝ))).mul hlog)
    convert ht using 1 <;> first | (funext x; dsimp; ring) | (dsimp; ring)

/-- An explicit period/frame adapter: A is the A-period change matrix of
an actual stable basis, P the normalized symplectic period Gram. Their
geometric identification is a separate standard realization obligation.
The norm identity is unsquared, so the log determinant coefficient is 1/2. -/
theorem stable_frame_hodge_remainder {X : Type*} {l : Filter X}
    (Lt : X → ℝ) (hLt : Tendsto Lt l atTop)
    (P : X → PrymCommonCover.PeriodMatrix 2 1)
    (P0 : PrymCommonCover.PeriodMatrix 2 1)
    (hP : Tendsto (fun x => PrymCommonCover.normalizedPeriodGram 2 1 (Lt x) (P x))
      l (𝓝 P0)) (hpositive : P0.PosDef)
    (A : X → Matrix (Fin 3) (Fin 3) ℂ) (A0 : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : Tendsto A l (𝓝 A0)) (hunit : IsUnit A0)
    (phi ref : X → ℝ) (ref0 : ℝ) (href : Tendsto ref l (𝓝 ref0))
    (hmetric : ∀ x, phi x=(1/2:ℝ)*Real.log (P x).det.re+Real.log ‖(A x).det‖-ref x) :
    Tendsto (fun x => phi x-(1/2:ℝ)*Real.log (Lt x))
      l (𝓝 ((1/2:ℝ)*Real.log P0.det.re+Real.log ‖A0.det‖-ref0)) := by
  have hp := PrymCommonCover.period_logdet_remainder_limit 2 1 Lt hLt P P0 hP hpositive
  have ha := PrymCommonCover.regular_matrix_frame_error_limit A A0 hA hunit
  have ht := (((tendsto_const_nhds (x := (1/2:ℝ))).mul hp).add ha).sub href
  convert ht using 1
  funext x
  rw [hmetric]
  norm_num
  ring

theorem genus_three_node_coefficient : ((4*3-1)/(3*3):ℝ)=11/9 ∧
    1+(3-1)/(3*3:ℝ)=11/9 := by norm_num
end ArithCoh.Parshin.PrymAllRational
