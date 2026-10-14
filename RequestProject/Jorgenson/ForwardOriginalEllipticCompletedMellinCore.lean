module

public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaMellinCore
public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinScalingCore
public import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaMellinCore
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! The original raw scalar/completed-Mellin receiver in Re(s)>1 and the exact auxiliary regular-part identity. Historical area-one names denote an auxiliary analytic normalization, not a newly constructed geometric metric. -/

@[expose] public noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

open ArithCoh.Jorgenson.ForwardHeatZeta

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Spectral zeta / completed theta Mellin equality on the
ENTIRE complex convergence half-plane. Both objects are obtained
from their ORIGINAL, independent Fourier-heat definitions. -/
theorem originalScalarZeta_eq_areaOneCompleted
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      (((4*Real.pi/b : ℝ) : ℂ)^(-s)) *
        originalAreaOneCompletedMellin a b hb s /
          Complex.Gamma s := by
  rw [originalScalarZeta_eq_positiveHeatMellin a b hb hs,
    originalScalarPositiveHeat_mellin_eq_completed a b hb hs]

/-- Identity between the constructed entire Mellin part F and
the original completed Mellin, with BOTH correct simple poles. -/
theorem originalAreaOneCompletedMellin_eq_regularPart
    (a b : ℝ) (hb : 0 < b) (s : ℂ) :
    originalAreaOneCompletedMellin a b hb s =
      originalAreaOneCompletedMellin₀ a b hb s -
        1/s - 1/(1-s) := by
  simp [originalAreaOneCompletedMellin,
    originalAreaOneCompletedMellin₀, WeakFEPair.Λ,
    originalAreaOneThetaFEPair]

end ArithCoh.Jorgenson.ForwardElliptic
end
