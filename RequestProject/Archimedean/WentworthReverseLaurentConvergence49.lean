module

public import RequestProject.Archimedean.WentworthReverseFayGermUniqueness

set_option autoImplicit false

/-!
# Wentworth W08 Lemma 4.9: from local normal convergence to analytic uniqueness

The previous geometric reverse step assumed a HasFPowerSeriesAt
representation of the vanishing opposite-component differential germ.
This theorem constructs that representation from the DIRECT local
series statement: the scalar Fay Laurent coefficients, after
multiplication by z, actually sum to the normalized limiting germ
on a neighborhood of the origin.

Mathlib's hasFPowerSeriesAt_iff converts the local HasSum fact
to a holomorphic power-series representation. Analytic uniqueness
then proves the zero specialization, and analytic Taylor division
constructs ALL coefficient quotients.

The only remaining non-formal geometric step is the real Fay normal
convergence/identification with the original normalized abelian
differential on the opposite component. This file never defines a
fake differential to force the sum or its vanishing.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- The original Laurent-coefficient series, with its exact
2^(n+1) normalizations, represents an analytic germ as soon
as its local sums equal that germ. -/
theorem fayOpposite_hasFPowerSeriesAt_of_local_sum
    (a b : ℕ → ℂ) (F : ℂ → ℂ)
    (hLaurent : ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ => fayOppositeTaylorCoeff a b n * z ^ n)
        (F z)) :
    HasFPowerSeriesAt F (fayOppositeGermSeries a b) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hLaurent] with z hz
  simpa [fayOppositeGermSeries, mul_comm] using hz

/-- Local convergence of the actual Fay opposite-branch series,
combined with geometric vanishing of its limiting differential,
forces the entire series of zero-order coefficient identities.
This replaces the old purely formal specialization-zero input. -/
theorem fayOpposite_zero_of_local_Laurent_sum
    (a b : ℕ → ℂ) (F : ℂ → ℂ)
    (hLaurent : ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ => fayOppositeTaylorCoeff a b n * z ^ n)
        (F z))
    (hVanishing : F =ᶠ[nhds (0 : ℂ)] 0) :
    fayOppositeSpecialization a b = 0 := by
  exact fayOppositeSpecialization_zero_of_analytic_germ a b F
    (fayOpposite_hasFPowerSeriesAt_of_local_sum a b F hLaurent)
    hVanishing

/-- Direct reverse implication of W08 equations (4.15)-(4.18):
a genuinely convergent limiting Fay Laurent series which vanishes
on the opposite component produces analytic h and q_n, with
their exact nonzero-t quotient identities.

Individual coefficient vanishing, a zero formal series and
analyticity of the quotients are now CONSEQUENCES, not premises.
-/
theorem fay_analytic_quotients_of_local_Laurent_sum
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (F : ℂ → ℂ)
    (hLaurent : ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ =>
        fayOppositeTaylorCoeff
          (fun k => a k 0) (fun k => b k 0) n * z ^ n)
        (F z))
    (hVanishing : F =ᶠ[nhds (0 : ℂ)] 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ t : ℂ, t ≠ 0 → h t = b 0 t / t) ∧
      (∀ (n : ℕ) (t : ℂ), t ≠ 0 →
        q n t = (a n t - b (n + 1) t) / t) := by
  have hGerm : HasFPowerSeriesAt F
      (fayOppositeGermSeries
        (fun k => a k 0) (fun k => b k 0)) 0 :=
    fayOpposite_hasFPowerSeriesAt_of_local_sum
      (fun k => a k 0) (fun k => b k 0) F hLaurent
  exact analytic_fay_quotients_of_opposite_germ_vanishing
    a b ha hb F hGerm hVanishing

end ArithCoh.Archimedean.WentworthReverse
end
