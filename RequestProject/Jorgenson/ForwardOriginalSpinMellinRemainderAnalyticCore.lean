module

public import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainderCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaDefinitionsCore
public import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControlCore

/-! The existing differentiability theorem for the actual original spin
Mellin remainder on Re(s) > -1. It uses the constructed spectral-control
and two-term-expansion records with the original cutoff and definition. -/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The genuine heat-Mellin remainder is differentiable all the way
across zero, on the open half-plane Re(s)>-1. -/
theorem originalSpinMellinRemainder_differentiableAt
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (originalSpinMellinRemainder a b hb ε δ) s := by
  have h := (originalSpinSpectralControl a b hb ε δ).twoTermHeatRemainder_mellin_differentiableAt
      (originalSpinTwoTermExpansion a b hb ε δ)
      (a := (1 : ℝ)) (by norm_num) (by norm_num [originalSpinTwoTermExpansion])
      (s := s) (by simpa using hs)
  exact h

end ArithCoh.Jorgenson.ForwardFlatTorus
end
