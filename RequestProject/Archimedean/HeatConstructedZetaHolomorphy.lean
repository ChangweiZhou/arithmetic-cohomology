module

public import RequestProject.Archimedean.HeatConstructedZetaContinuation
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! The actual analytic continuation region of the constructed zeta.
This strengthens the minimal continuation record using its proved Mellin formula. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

def twoTermZetaHolomorphyRegion (E : TwoTermExpansion eigenvalue) : Set ℂ :=
  {s : ℂ | -E.exponent < s.re} \ {1}

theorem twoTermZetaHolomorphyRegion_isOpen (E : TwoTermExpansion eigenvalue) :
    IsOpen (twoTermZetaHolomorphyRegion E) := by
  have hhalf : IsOpen {s : ℂ | -E.exponent < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact hhalf.inter (isClosed_singleton : IsClosed ({(1 : ℂ)} : Set ℂ)).isOpen_compl

theorem SpectralControl.twoTermMellinZeta_differentiableOn
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    DifferentiableOn ℂ (twoTermMellinZeta eigenvalue E a) (twoTermZetaHolomorphyRegion E) := by
  intro s hs
  exact (S.twoTermMellinZeta_differentiableAt E ha haE hs.1
    (by simpa only [mem_singleton_iff] using hs.2)).differentiableWithinAt

theorem SpectralControl.twoTermMellinZeta_analyticOnNhd
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    AnalyticOnNhd ℂ (twoTermMellinZeta eigenvalue E a) (twoTermZetaHolomorphyRegion E) :=
  (S.twoTermMellinZeta_differentiableOn E ha haE).analyticOnNhd
    (twoTermZetaHolomorphyRegion_isOpen E)

theorem constructedZetaContinuation_differentiableAt
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {s : ℂ} (hs : -E.exponent < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (constructedZetaContinuation S E).zeta s :=
  S.twoTermMellinZeta_differentiableAt E E.time_pos le_rfl hs hs1

theorem constructedZetaContinuation_analyticOnNhd
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue) :
    AnalyticOnNhd ℂ (constructedZetaContinuation S E).zeta (twoTermZetaHolomorphyRegion E) :=
  S.twoTermMellinZeta_analyticOnNhd E E.time_pos le_rfl

end ArithCoh.Archimedean.HeatZetaBridge
