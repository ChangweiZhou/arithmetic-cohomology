module

public import RequestProject.Jorgenson.ForwardOriginalEllipticEpsteinSpectralIndexCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Exact original completed-Mellin/Epstein receiver for real s>1. The independent auxiliary theta normalization and raw scalar zeta remain distinct objects with their original factors.
Validation status is recorded in the separate source-bound verification receipt. -/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The EXACT factorization of the raw Euclidean Fourier eigenvalue:
  4*pi²/b² = (4*pi/b)*(pi/b).
Complex powers can split because both factors are POSITIVE REAL,
not because complex exponentiation is multiplicative in general. -/
theorem originalRawEigenvalueScale_cpow_factor
    (b : ℝ) (hb : 0 < b) (s : ℂ) :
    (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-s)) =
      (((4*Real.pi/b : ℝ) : ℂ)^(-s)) *
      (((Real.pi/b : ℝ) : ℂ)^(-s)) := by
  have hbase : 4*Real.pi^2/b^2 =
      (4*Real.pi/b)*(Real.pi/b) := by
    field_simp [hb.ne']
  have ha : 0 ≤ 4*Real.pi/b := by positivity
  have hc : 0 ≤ Real.pi/b := by positivity
  rw [hbase, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg ha hc (-s)

/-- Genuine completed theta Mellin / original Epstein spectral
Dirichlet equality on real s>1. No Epstein/eta special value
is installed on either side or in a record. -/
theorem originalAreaOneCompletedMellin_eq_Epstein_real
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalAreaOneCompletedMellin a b hb (s : ℂ) =
      (((Real.pi/b : ℝ) : ℂ)^(-(s : ℂ))) *
        Complex.Gamma (s : ℂ) *
          (originalGeneralEpsteinSeries a b s : ℂ) := by
  let A : ℂ := (((4*Real.pi/b : ℝ) : ℂ)^(-(s : ℂ)))
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ)^(-(s : ℂ)))
  let Γ : ℂ := Complex.Gamma (s : ℂ)
  let E : ℂ := (originalGeneralEpsteinSeries a b s : ℂ)
  let Λ : ℂ := originalAreaOneCompletedMellin a b hb (s : ℂ)
  have hs0 : 1 < (s : ℂ).re := by simpa using hs
  have hΓ : Γ ≠ 0 := by
    dsimp [Γ]
    exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hA0 : (((4*Real.pi/b : ℝ) : ℂ)) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hA : A ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr (Or.inl hA0)
  have hM : A*Λ/Γ =
      (A*P)*E := by
    calc
      A*Λ/Γ = originalEllipticScalarZeta a b hb (s : ℂ) :=
        (originalScalarZeta_eq_areaOneCompleted a b hb hs0).symm
      _ = (((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-(s : ℂ)))*E :=
        originalEllipticScalarZeta_eq_originalEpstein_real a b s hb hs
      _ = (A*P)*E := by
        rw [originalRawEigenvalueScale_cpow_factor b hb (s : ℂ)]
  have hcancel : A*Λ = A*(P*Γ*E) := by
    calc
      A*Λ = (A*Λ/Γ)*Γ := by rw [div_mul_cancel₀ _ hΓ]
      _ = ((A*P)*E)*Γ := congrArg (fun x : ℂ => x*Γ) hM
      _ = A*(P*Γ*E) := by ring
  exact mul_left_cancel₀ hA hcancel

end ArithCoh.Jorgenson.ForwardElliptic
