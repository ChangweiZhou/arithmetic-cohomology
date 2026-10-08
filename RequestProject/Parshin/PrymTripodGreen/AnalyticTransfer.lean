import RequestProject.Parshin.PrymTripodGreen.Results
import RequestProject.Parshin.PrymCommonCover.Analytic

/-! Conditional analytic consumer of the now-proved actual network data.
The hypotheses are raw de Jong remainders, period-Gram limits and exact
Hodge/Quillen comparisons in IntrinsicArakelovInputs. Actual curve/cover,
admissible-measure and determinant-frame realization remain foundations.
No final delta/Quillen profile or desired sign bound is assumed. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics PrymCommonCover PrymArakelovSeparating

variable {X : Type*} {l : Filter X} {L : X → ℝ}

theorem tripod_delta_defect_from_remainders
    (ell : Fin 3 → ℝ) (y : TripodDeck)
    (P : X → PeriodMatrix 3 0) (Q : X → PeriodMatrix 48 81)
    (A : IntrinsicArakelovInputs (l := l) L 3 0 P (baseDelta ell) (baseElectricalEpsilon ell))
    (B : IntrinsicArakelovInputs (l := l) L 48 81 Q (coverDelta ell)
      (coverElectricalEpsilon ell y))
    (hL : Tendsto L l atTop) (P₀ : PeriodMatrix 3 0) (Q₀ : PeriodMatrix 48 81)
    (hP : Tendsto (fun x => normalizedPeriodGram 3 0 (L x) (P x)) l (𝓝 P₀))
    (hQ : Tendsto (fun x => normalizedPeriodGram 48 81 (L x) (Q x)) l (𝓝 Q₀))
    (hPpos : P₀.PosDef) (hQpos : Q₀.PosDef) :
    LogExpansion l L (fun x => B.delta x - 64 * A.delta x)
      (networkDefect ell y) (-486) := by
  have h := delta_cover_defect_profile 64
    (A.delta_profile hL P₀ hP hPpos) (B.delta_profile hL Q₀ hQ hQpos)
  norm_num at h
  exact h

theorem tripod_quillen_defect_from_remainders
    (ell : Fin 3 → ℝ) (y : TripodDeck)
    (P : X → PeriodMatrix 3 0) (Q : X → PeriodMatrix 48 81)
    (A : IntrinsicArakelovInputs (l := l) L 3 0 P (baseDelta ell) (baseElectricalEpsilon ell))
    (B : IntrinsicArakelovInputs (l := l) L 48 81 Q (coverDelta ell)
      (coverElectricalEpsilon ell y))
    (hL : Tendsto L l atTop) (P₀ : PeriodMatrix 3 0) (Q₀ : PeriodMatrix 48 81)
    (hP : Tendsto (fun x => normalizedPeriodGram 3 0 (L x) (P x)) l (𝓝 P₀))
    (hQ : Tendsto (fun x => normalizedPeriodGram 48 81 (L x) (Q x)) l (𝓝 Q₀))
    (hPpos : P₀.PosDef) (hQpos : Q₀.PosDef) :
    LogExpansion l L (fun x => B.quillen x - 64 * A.quillen x)
      (networkDefect ell y / 12) 0 :=
  quillen_cover_defect_profile 64
    (A.quillen_profile hL P₀ hP hPpos) (B.quillen_profile hL Q₀ hQ hQpos)

/-- Inverse-sixth power and arithmetic negative-log convention are applied
once. The resulting slope is the actual graph defect divided by two. -/
theorem tripod_inverse_sixth_degree_from_remainders
    (ell : Fin 3 → ℝ) (y : TripodDeck)
    (P : X → PeriodMatrix 3 0) (Q : X → PeriodMatrix 48 81)
    (A : IntrinsicArakelovInputs (l := l) L 3 0 P (baseDelta ell) (baseElectricalEpsilon ell))
    (B : IntrinsicArakelovInputs (l := l) L 48 81 Q (coverDelta ell)
      (coverElectricalEpsilon ell y))
    (hL : Tendsto L l atTop) (P₀ : PeriodMatrix 3 0) (Q₀ : PeriodMatrix 48 81)
    (hP : Tendsto (fun x => normalizedPeriodGram 3 0 (L x) (P x)) l (𝓝 P₀))
    (hQ : Tendsto (fun x => normalizedPeriodGram 48 81 (L x) (Q x)) l (𝓝 Q₀))
    (hPpos : P₀.PosDef) (hQpos : Q₀.PosDef) :
    LogExpansion l L (fun x => -((-6) * (B.quillen x - 64 * A.quillen x)))
      (networkDefect ell y / 2) 0 := by
  have h := logExpansion_smul
    (tripod_quillen_defect_from_remainders ell y P Q A B hL P₀ Q₀ hP hQ hPpos hQpos) 6
  convert h using 1 <;> ring

theorem tripod_quillen_slope_sharp_upper (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) : networkDefect ell y / 12 ≤ -(311/129) * baseDelta ell := by
  have h := networkDefect_sharp_upper ell hell y
  linarith

theorem tripod_inverse_sixth_degree_slope_sharp_upper
    (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) (y : TripodDeck) :
    networkDefect ell y / 2 ≤ -(622/43) * baseDelta ell := by
  have h := networkDefect_sharp_upper ell hell y
  linarith

end ArithCoh.Parshin.PrymTripodGreen
