import RequestProject.Parshin.PolarizationSwitch.Transfer
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.KummerStrictLoss.Switch

theorem full_orbit_weights : (1/4:ℚ)+3/4=1 ∧ 6*(1/6:ℚ)=1 := by norm_num
theorem cusp_target_length (N : ℝ) : (1/4)*(N/6)+(3/4)*0=N/24 := by ring
theorem cusp_saving (N : ℝ) : 4*(N/6-N/24)=N/2 := by ring
theorem denominator_three_labels (n : ℝ) :
    (1/6)*(3*(n/2))+(2/6)*n=(7/12)*n := by ring
theorem denominator_extra_labels (n other : ℝ) (hother : 0 ≤ other) :
    (7/12)*n ≤ (1/6)*(3*(n/2))+(2/6)*n+other := by
  rw [denominator_three_labels]; linarith

/-- Consequence of the full-orbit stable-chart ledger at all depths.
These hypotheses are the actual geometric inputs, not a BMY hypothesis. -/
theorem family_boundary_bound (Ds Dt DsGood DtGood DsS DtS DeltaS VS : ℝ)
    (hs : Ds=DsGood+DsS) (ht : Dt=DtGood+DtS)
    (hsource : DsGood=DeltaS/6)
    (htarget : DeltaS/24+(7/12)*VS ≤ DtGood) (hextra : 0 ≤ DtS) :
    4*(Ds-Dt) ≤ (1/2)*DeltaS-(7/3)*VS+4*DsS := by linarith

theorem chamber_delta_lt (u v : ℝ) (hu : 0<u) : v^4-432*u^4<v^4 := by
  have h : 0<u^4 := pow_pos hu 4
  nlinarith

def positiveParameterHeight (u v : ℝ) := Real.log (max u v)
theorem chamber_height (u v : ℝ) (hu : 0<u) (hv : 0<v)
    (hdelta : 0<v^4-432*u^4) : positiveParameterHeight u v=Real.log v := by
  have huv : u<v := by
    by_contra h
    have hh : v^4 ≤ u^4 := pow_le_pow_left₀ hv.le (le_of_not_gt h) 4
    have hp : 0<u^4 := pow_pos hu 4
    nlinarith
  simp [positiveParameterHeight,max_eq_right huv.le]

theorem strict_log_margin (u v : ℝ) (hu : 0<u) (hv : 0<v)
    (hdelta : 0<v^4-432*u^4) :
    (1/2)*Real.log (v^4-432*u^4)-(7/3)*Real.log v < -(1/3)*Real.log v := by
  have h := Real.log_lt_log hdelta (chamber_delta_lt u v hu)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

theorem chamber_ratio (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (v^4-432*u^4)/v^4=1-432/(v/u)^4 := by field_simp
theorem exponentiated_loss (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (v^4-432*u^4)^3/v^14=(1-432/(v/u)^4)^3/v^2 := by field_simp

/-- All exceptional-place terms are retained. DeltaS's omitted exceptional
subtraction has favorable sign; no radical estimate is used. -/
theorem strict_boundary_loss (u v Ds Dt DsS vS deltaS DeltaS VS : ℝ)
    (hu : 0<u) (hv : 0<v) (hdelta : 0<v^4-432*u^4)
    (hvsum : VS=Real.log v-vS)
    (hdsum : DeltaS=Real.log (v^4-432*u^4)-deltaS) (hdS : 0 ≤ deltaS)
    (hledger : 4*(Ds-Dt) ≤ (1/2)*DeltaS-(7/3)*VS+4*DsS) :
    4*(Ds-Dt) < -(1/3)*Real.log v+(4*DsS+(7/3)*vS) := by
  have hmargin := strict_log_margin u v hu hv hdelta
  rw [hvsum,hdsum] at hledger
  linarith

/-- Field-free ordinary Arakelov comparison, using the same Noether constant. -/
theorem ordinary_noether_comparison (Ws Wt hs ht Ds Dt δs δt c : ℝ)
    (hNs : 12*hs=Ws+Ds+δs-c) (hNt : 12*ht=Wt+Dt+δt-c) :
    (Wt-3*(Dt+δt))-(Ws-3*(Ds+δs))=
      12*(ht-hs)+4*(Ds-Dt)-4*(δt-δs) := by linarith

/-- Strict asymptotic comparison under independently supplied stable-chart,
fixed-degree isogeny and analytic bounds. C is explicit in those bounds,
but those bounds are not numerically evaluated by this theorem. -/
theorem ordinary_strict_loss (Ws Wt hs ht Ds Dt δs δt c height Ebound sourceUpper targetLower : ℝ)
    (hNs : 12*hs=Ws+Ds+δs-c) (hNt : 12*ht=Wt+Dt+δt-c)
    (hIsogeny : ht-hs ≤ Real.log 64/2)
    (hBoundary : 4*(Ds-Dt) ≤ -(1/3)*height+Ebound)
    (hSource : δs ≤ sourceUpper) (hTarget : targetLower ≤ δt) :
    (Wt-3*(Dt+δt))-(Ws-3*(Ds+δs)) ≤
      -(1/3)*height+(Ebound+6*Real.log 64+4*(sourceUpper-targetLower)) := by
  rw [ordinary_noether_comparison Ws Wt hs ht Ds Dt δs δt c hNs hNt]
  linarith

theorem ordinary_loss_with_field (Ws Wt hs ht Ds Dt δs δt c height Ebound sourceUpper targetLower ds dt : ℝ)
    (hNs : 12*hs=Ws+Ds+δs-c) (hNt : 12*ht=Wt+Dt+δt-c)
    (hIsogeny : ht-hs ≤ Real.log 64/2)
    (hBoundary : 4*(Ds-Dt) ≤ -(1/3)*height+Ebound)
    (hSource : δs ≤ sourceUpper) (hTarget : targetLower ≤ δt) (hField : ds ≤ dt) :
    PolarizationSwitch.ordinaryScore Wt Dt δt dt-PolarizationSwitch.ordinaryScore Ws Ds δs ds ≤
      -(1/3)*height+(Ebound+6*Real.log 64+4*(sourceUpper-targetLower)) := by
  have h := ordinary_strict_loss Ws Wt hs ht Ds Dt δs δt c height Ebound sourceUpper targetLower
    hNs hNt hIsogeny hBoundary hSource hTarget
  unfold PolarizationSwitch.ordinaryScore
  linarith

theorem eventually_losing (score height constant : ℝ)
    (h : score ≤ -(1/3)*height+constant) (hheight : 3*constant<height) : score<0 := by linarith

/-- Composition from the primitive full-orbit chart ledger to the ordinary
score bound. Proper stable models and analytic bounds remain explicit inputs;
the final one-third loss itself is derived, not assumed. -/
theorem full_family_strict_loss
    (u v Ws Wt hs ht Ds Dt DsGood DtGood DsS DtS DeltaS VS vS deltaS
      δs δt c Ebound sourceUpper targetLower ds dt : ℝ)
    (hu : 0<u) (hv : 0<v) (hdelta : 0<v^4-432*u^4)
    (hsource : Ds=DsGood+DsS) (htarget : Dt=DtGood+DtS)
    (hsourceGood : DsGood=DeltaS/6)
    (htargetGood : DeltaS/24+(7/12)*VS ≤ DtGood) (htargetS : 0 ≤ DtS)
    (hvsum : VS=Real.log v-vS) (hdsum : DeltaS=Real.log (v^4-432*u^4)-deltaS)
    (hDeltaS : 0 ≤ deltaS) (hError : 4*DsS+(7/3)*vS ≤ Ebound)
    (hNs : 12*hs=Ws+Ds+δs-c) (hNt : 12*ht=Wt+Dt+δt-c)
    (hIsogeny : ht-hs ≤ Real.log 64/2)
    (hSource : δs ≤ sourceUpper) (hTarget : targetLower ≤ δt) (hField : ds ≤ dt) :
    PolarizationSwitch.ordinaryScore Wt Dt δt dt-PolarizationSwitch.ordinaryScore Ws Ds δs ds ≤
      -(1/3)*Real.log v+(Ebound+6*Real.log 64+4*(sourceUpper-targetLower)) := by
  have hledger := family_boundary_bound Ds Dt DsGood DtGood DsS DtS DeltaS VS
    hsource htarget hsourceGood htargetGood htargetS
  have hboundary := strict_boundary_loss u v Ds Dt DsS vS deltaS DeltaS VS
    hu hv hdelta hvsum hdsum hDeltaS hledger
  apply ordinary_loss_with_field Ws Wt hs ht Ds Dt δs δt c (Real.log v) Ebound sourceUpper targetLower ds dt
    hNs hNt hIsogeny _ hSource hTarget hField
  linarith
end ArithCoh.Parshin.KummerStrictLoss.Switch
