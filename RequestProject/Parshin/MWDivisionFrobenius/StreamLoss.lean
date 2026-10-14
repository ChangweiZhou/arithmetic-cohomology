import RequestProject.Parshin.MWDivisionFrobenius.SublinearBounds
import RequestProject.Parshin.KummerStrictLoss.StrictSwitchLoss
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Stream
open Error
variable {X : Type*}

def boundaryError (H Delta V DsS : X → ℝ) (x : X) :=
  (1/2)*(Delta x-4*H x)-(7/3)*(V x-H x)+4*DsS x

theorem boundary_error_small (H Delta V DsS : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (hDelta : Small H (fun x => Delta x-4*H x))
    (hV : Small H (fun x => V x-H x)) (hDs : Small H DsS) :
    Small H (boundaryError H Delta V DsS) := by
  convert small_linear_combination hH
    (small_linear_combination hH hDelta hV (1/2) (-7/3)) hDs 1 4 using 1
  ext x
  unfold boundaryError
  ring

theorem boundary_loss (H Ds Dt Delta V DsS : X → ℝ)
    (hledger : ∀ x, 4*(Ds x-Dt x) ≤ Delta x/2-(7/3)*V x+4*DsS x) :
    ∀ x, 4*(Ds x-Dt x) ≤ -(1/3)*H x+boundaryError H Delta V DsS x := by
  intro x
  have h := hledger x
  unfold boundaryError
  linarith

/-- Quantified asymptotic ordinary-score loss. There is no compact real
chamber and no bounded-exceptional-cost hypothesis. The needed errors are
sublinear, produced independently by division and fixed-family metrics. -/
theorem strict_stream_loss
    (H Ws Wt hs ht Ds Dt Delta V DsS δs δt ds dt : X → ℝ) (c targetLower : ℝ)
    (hH : ∀ x, 0 ≤ H x)
    (hDelta : Small H (fun x => Delta x-4*H x))
    (hV : Small H (fun x => V x-H x)) (hDs : Small H DsS)
    (hSource : UpperSmall H δs)
    (hledger : ∀ x, 4*(Ds x-Dt x) ≤ Delta x/2-(7/3)*V x+4*DsS x)
    (hNs : ∀ x, 12*hs x=Ws x+Ds x+δs x-c)
    (hNt : ∀ x, 12*ht x=Wt x+Dt x+δt x-c)
    (hIsogeny : ∀ x, ht x-hs x ≤ Real.log 64/2)
    (hTarget : ∀ x, targetLower ≤ δt x) (hField : ∀ x, ds x ≤ dt x) :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ x,
      PolarizationSwitch.ordinaryScore (Wt x) (Dt x) (δt x) (dt x)-
        PolarizationSwitch.ordinaryScore (Ws x) (Ds x) (δs x) (ds x) ≤
      (-1/3+ε)*H x+C := by
  have hb := boundary_error_small H Delta V DsS hH hDelta hV hDs
  have herr := upper_add (upper_add (small_upper hb) (upper_scale hH hSource 4 (by norm_num)))
    (upper_const H hH (6*Real.log 64-4*targetLower))
  intro ε hε
  obtain ⟨C,hC⟩ := herr ε hε
  refine ⟨C,fun x => ?_⟩
  have hbound := boundary_loss H Ds Dt Delta V DsS hledger x
  have hsource := hSource
  have hiso := hIsogeny x
  have htar := hTarget x
  have hfield := hField x
  have hnoether := KummerStrictLoss.Switch.ordinary_noether_comparison
    (Ws x) (Wt x) (hs x) (ht x) (Ds x) (Dt x) (δs x) (δt x) c (hNs x) (hNt x)
  have he := hC x
  unfold PolarizationSwitch.ordinaryScore
  linarith

/-- Fixed-place stable/analytic errors follow from logarithmic domination
by the same sublinear proximity; they are not renamed bounded errors. -/
theorem fixed_family_errors (H proximity DsS δs : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (hprox : UpperSmall H proximity) (A B C D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hDsNonneg : ∀ x, 0 ≤ DsS x)
    (hDs : ∀ x, DsS x ≤ A*proximity x+C)
    (hδ : ∀ x, δs x ≤ B*proximity x+D) : Small H DsS ∧ UpperSmall H δs := by
  constructor
  · apply small_of_nonneg _ hDsNonneg
    exact upper_of_dominated (upper_add (upper_scale hH hprox A hA) (upper_const H hH C)) hDs
  · exact upper_of_dominated (upper_add (upper_scale hH hprox B hB) (upper_const H hH D)) hδ

theorem finite_height_leading_form (H uLog vLog DeltaLog : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (hu : Small H (fun x => uLog x-H x))
    (hv : Small H (fun x => vLog x-H x))
    (hDelta : Small H (fun x => DeltaLog x-4*H x)) :
    Small H (fun x => uLog x+vLog x+(1/6)*DeltaLog x-(8/3)*H x) := by
  have hsum := small_linear_combination hH hu hv 1 1
  have htotal := small_linear_combination hH hsum hDelta 1 (1/6)
  convert htotal using 1
  ext x
  ring

theorem exceptional_height_remainder (H hR finitePart remainder : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (hSection : Small H (fun x => hR x-(2/3)*H x))
    (hFinite : Small H (fun x => finitePart x-(8/3)*H x))
    (haccount : ∀ x, 4*hR x=finitePart x+remainder x) : Small H remainder := by
  have h := small_linear_combination hH hSection hFinite 4 (-1)
  convert h using 1
  ext x
  have hh := haccount x
  linarith

theorem real_cusp_gate (H L : ℝ) :
    -(1/3)*H-(1/2)*L-4*((1/9)*L-(4/9)*L)= -(1/3)*H+(5/6)*L := by ring
theorem necessary_cusp_ratio (H L gain : ℝ) (hH : 0<H) (hgain : 0<gain)
    (hgate : gain ≤ -(1/3)*H+(5/6)*L) : 2/5<L/H := by
  apply (lt_div_iff₀ hH).mpr
  linarith

theorem gain_bounds_height (gain H ε C : ℝ) (hε : ε<1/3) (hgain : 0 ≤ gain)
    (hbound : gain ≤ (-1/3+ε)*H+C) : H ≤ C/(1/3-ε) := by
  apply (le_div_iff₀ (by linarith : 0<1/3-ε)).mpr
  linarith
end ArithCoh.Parshin.MWDivisionFrobenius.Stream
