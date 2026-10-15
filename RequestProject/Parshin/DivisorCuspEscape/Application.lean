import RequestProject.Parshin.DivisorCuspEscape.RelativeGain
import RequestProject.Parshin.DivisorCuspEscape.CuspLogarithm
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DivisorCuspEscape.Application
open Gain
/-- Compose the independent stable-chart, delta, isogeny and approximation
inputs. The result is a lower bound for the actual relative ordinary score,
not merely an upper comparison gate or a finite numerical score. -/
theorem relative_escape_bound (Ws Wt hs ht Ds Dt δs δt c H L Cb Cs Ct Ch K : ℝ)
    (hNs : 12*hs=Ws+Ds+δs-c) (hNt : 12*ht=Wt+Dt+δt-c)
    (hB : |4*(Ds-Dt)+(1/3)*H+(1/2)*L| ≤ Cb)
    (hsδ : |δs-(4/9)*L| ≤ Cs) (htδ : |δt-(1/9)*L| ≤ Ct)
    (hh : |ht-hs| ≤ Ch) (happrox : 2*H-K ≤ L) :
    (4/3)*H-((5/6)*K+12*Ch+Cb+4*Ct+4*Cs) ≤
      (Wt-3*(Dt+δt))-(Ws-3*(Ds+δs)) := by
  have h₁ := (abs_le.mp hB).1
  have h₂ := (abs_le.mp hsδ).1
  have h₃ := (abs_le.mp htδ).2
  have h₄ := (abs_le.mp hh).1
  linarith

/-- A complete conditional asymptotic theorem. Every unformalized geometric
and analytic input is visible in the hypotheses, and the unbounded gain is
proved from them without Roth or a BMY premise. -/
theorem relative_escape_sequence
    (Ws Wt hs ht Ds Dt δs δt H L : ℕ → ℝ) (c Cb Cs Ct Ch K : ℝ)
    (hNs : ∀ n, 12*hs n=Ws n+Ds n+δs n-c)
    (hNt : ∀ n, 12*ht n=Wt n+Dt n+δt n-c)
    (hB : ∀ n, |4*(Ds n-Dt n)+(1/3)*H n+(1/2)*L n| ≤ Cb)
    (hsδ : ∀ n, |δs n-(4/9)*L n| ≤ Cs)
    (htδ : ∀ n, |δt n-(1/9)*L n| ≤ Ct)
    (hh : ∀ n, |ht n-hs n| ≤ Ch) (happrox : ∀ n, 2*H n-K ≤ L n)
    (hH : Filter.Tendsto H Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => (Wt n-3*(Dt n+δt n))-(Ws n-3*(Ds n+δs n)))
      Filter.atTop Filter.atTop := by
  apply escape_tends_to_infinity ((5/6)*K+12*Ch+Cb+4*Ct+4*Cs) hH
  intro n
  exact relative_escape_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hNs n) (hNt n) (hB n) (hsδ n) (htδ n) (hh n) (happrox n)

/-- Any stream with sublinear cusp proximity excludes the exponent-two tail.
A finite collection is excluded by taking the maximum of its constants. -/
theorem excludes_fixed_stream (H L eps C K : ℝ) (heps : eps<2)
    (hstream : L ≤ eps*H+C) (hcusp : 2*H-K ≤ L)
    (hlarge : (C+K)/(2-eps)<H) : False := by
  have hh := (div_lt_iff₀ (show 0<2-eps by linarith)).mp hlarge
  nlinarith
end ArithCoh.Parshin.DivisorCuspEscape.Application
