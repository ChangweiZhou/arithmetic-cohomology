import RequestProject.Parshin.KummerStrictLoss.StrictSwitchLoss
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DivisorCuspEscape.Gain
/-- Two-sided bounded remainder, rather than a one-sided test gate. -/
def Bounded {X : Type*} (e : X → ℝ) : Prop := ∃ C : ℝ, ∀ x, |e x| ≤ C

theorem bounded_linear {X : Type*} {e f : X → ℝ} (he : Bounded e) (hf : Bounded f)
    (a b : ℝ) : Bounded (fun x => a*e x+b*f x) := by
  obtain ⟨C,hC⟩ := he
  obtain ⟨D,hD⟩ := hf
  refine ⟨|a| *C+|b| *D, fun x => ?_⟩
  calc
    |a*e x+b*f x| ≤ |a*e x|+|b*f x| := abs_add_le _ _
    _ = |a| *|e x|+|b| *|f x| := by rw [abs_mul,abs_mul]
    _ ≤ |a| *C+|b| *D := add_le_add (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg a))
      (mul_le_mul_of_nonneg_left (hD x) (abs_nonneg b))

theorem tame_boundary_identity (Ds Dt DsGood DtGood DsS DtS DeltaS VS : ℝ)
    (hs : Ds=DsGood+DsS) (ht : Dt=DtGood+DtS)
    (hsource : DsGood=DeltaS/6)
    (htarget : DtGood=DeltaS/24+(7/12)*VS) :
    4*(Ds-Dt)=(1/2)*DeltaS-(7/3)*VS+4*(DsS-DtS) := by linarith

theorem boundary_cusp_expansion (Ds Dt H L eD eV eS logDelta logV : ℝ)
    (hD : logDelta=4*H-L+eD) (hV : logV=H+eV)
    (hledger : 4*(Ds-Dt)=(1/2)*logDelta-(7/3)*logV+eS) :
    4*(Ds-Dt)= -(1/3)*H-(1/2)*L+((1/2)*eD-(7/3)*eV+eS) := by linarith

/-- Ordinary Noether comparison, with independently supplied two-sided stable
and separating-delta expansions. No absolute BMY estimate is assumed. -/
theorem exact_relative_gain (Ws Wt hs ht Ds Dt δs δt c H L eB es et eh : ℝ)
    (hNs : 12*hs=Ws+Ds+δs-c) (hNt : 12*ht=Wt+Dt+δt-c)
    (hBoundary : 4*(Ds-Dt)= -(1/3)*H-(1/2)*L+eB)
    (hSource : δs=(4/9)*L+es) (hTarget : δt=(1/9)*L+et)
    (hIsogeny : ht-hs=eh) :
    (Wt-3*(Dt+δt))-(Ws-3*(Ds+δs))=
      -(1/3)*H+(5/6)*L+(12*eh+eB-4*et+4*es) := by linarith

theorem positive_escape (gain H L e C K : ℝ)
    (hgain : gain= -(1/3)*H+(5/6)*L+e)
    (he : |e| ≤ C) (happrox : 2*H-K ≤ L) :
    (4/3)*H-((5/6)*K+C) ≤ gain := by
  have := neg_abs_le e
  linarith

theorem bounded_gain_remainder {X : Type*} {eh eB et es : X → ℝ}
    (hh : Bounded eh) (hB : Bounded eB) (ht : Bounded et) (hs : Bounded es) :
    Bounded (fun x => 12*eh x+eB x-4*et x+4*es x) := by
  have h₁ := bounded_linear hh hB 12 1
  have h₂ := bounded_linear ht hs (-4) 4
  convert bounded_linear h₁ h₂ 1 1 using 1 <;> congr 1 <;> ext x <;> ring

theorem escape_tends_to_infinity {H gain : ℕ → ℝ} (C : ℝ)
    (hH : Filter.Tendsto H Filter.atTop Filter.atTop)
    (hgain : ∀ n, (4/3)*H n-C ≤ gain n) :
    Filter.Tendsto gain Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [hH.eventually_ge_atTop (3*(b+C)/4)] with n hn
  have := hgain n
  linarith

/-- The identical common-field discriminant cancels exactly. Different source
and target fields introduce the displayed cost and require a separate bound. -/
theorem field_cost (Wt Ws Dt Ds δt δs dt ds : ℝ) :
    (Wt-3*(Dt+δt)-(3/4)*dt)-(Ws-3*(Ds+δs)-(3/4)*ds)=
      ((Wt-3*(Dt+δt))-(Ws-3*(Ds+δs)))-(3/4)*(dt-ds) := by ring

theorem common_field_cancellation (Wt Ws Dt Ds δt δs d : ℝ) :
    (Wt-3*(Dt+δt)-(3/4)*d)-(Ws-3*(Ds+δs)-(3/4)*d)=
      (Wt-3*(Dt+δt))-(Ws-3*(Ds+δs)) := by ring

/-- Exact local Kummer account identifies the previously unallocated term. -/
theorem kummer_cusp_allowance (canonical H L finite allowance ec ef : ℝ)
    (hcanonical : canonical=(8/3)*H+ec)
    (hfinite : finite=(8/3)*H-L/6+ef)
    (haccount : canonical=finite+allowance) : allowance=L/6+(ec-ef) := by linarith

theorem relative_does_not_imply_absolute (relative source target : ℝ)
    (h : target-source=relative) : target=source+relative := by linarith
end ArithCoh.Parshin.DivisorCuspEscape.Gain
