import Iut.SourceFaithful.Algebra.ThetaPeriodicQuotient
import TateCurvesTheta.Theta.Inversion

/-!
Connect the standalone scalar identities to the literal pinned theta-library definitions.
The half-period and parameter equalities remain explicit. These results establish neither
algebraicity of the quotient nor its identification with an original tempered cover.
-/

namespace Iut.SourceFaithful.Algebra.ThetaLibraryBridge

open ThetaAutomorphy

variable {K : Type*} [NormedField K]

/-- The standalone series is definitionally the existing library series. -/
theorem theta_eq_library (T : TateCurvesTheta.TateParameter K) (u : Kˣ) :
    theta T.q u = T.theta u := rfl

/-- Retain the full geometric factor and the specified half-period. -/
theorem doubled_eq_library (T : TateCurvesTheta.TateParameter K) (p : Kˣ)
    (hp : p ^ 2 = T.q) (u : Kˣ) : doubled p u = T.thetaOdd u := by
  unfold doubled
  rw [hp, theta_eq_library]
  rfl

/-- Integer half-period automorphy for the actual library's odd theta function. -/
theorem library_doubled_shift (T : TateCurvesTheta.TateParameter K) (p : Kˣ)
    (hp : p ^ 2 = T.q) (u : Kˣ) (m : ℤ) :
    T.thetaOdd (p ^ m * u) =
      (-1 : K) ^ m * (p : K) ^ (-(m * m)) * (u : K) ^ (-2 * m) * T.thetaOdd u := by
  rw [← doubled_eq_library T p hp (p ^ m * u),
    ← doubled_eq_library T p hp u]
  exact doubled_shift p u m

/-- Express the periodic quotient using the two actual library parameters. -/
theorem F_eq_library (T TN : TateCurvesTheta.TateParameter K) (p : Kˣ) (N : ℕ)
    (hp : p ^ 2 = T.q) (hN : (p ^ N) ^ 2 = TN.q) (u : Kˣ) :
    F p N u = T.thetaOdd u / TN.thetaOdd u ^ N := by
  unfold F
  rw [doubled_eq_library T p hp, doubled_eq_library TN (p ^ N) hN]

/-- Scalar periodicity for the literal library quotient, without a regularity claim. -/
theorem library_quotient_periodic (T TN : TateCurvesTheta.TateParameter K)
    (p : Kˣ) (N : ℕ) (hp : p ^ 2 = T.q) (hN : (p ^ N) ^ 2 = TN.q) (u : Kˣ) :
    T.thetaOdd (p ^ N * u) / TN.thetaOdd (p ^ N * u) ^ N =
      T.thetaOdd u / TN.thetaOdd u ^ N := by
  rw [← F_eq_library T TN p N hp hN (p ^ N * u),
    ← F_eq_library T TN p N hp hN u]
  exact F_periodic p N u

end Iut.SourceFaithful.Algebra.ThetaLibraryBridge
