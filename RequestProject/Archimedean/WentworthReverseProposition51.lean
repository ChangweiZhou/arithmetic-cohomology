module

public import RequestProject.Archimedean.WentworthReverseGenus

set_option autoImplicit false

/-!
# Wentworth W08 Proposition 5.1 — backward determinant asymptotic gate

A separate reverse-sweep producer, downstream of the *actual* determinant
gluing identity (Proposition 2.5 / BFK) and upstream of the W08 genus
recurrence.  The explicit inputs are:

* D: exact log of the SQUARED Dirichlet disk zeta determinant;
* J: log jump determinant/length ratio, with limit log(1/2);
* A: Polyakov–Alvarez anomaly, including the boundary term and -1;
* G: the asymptotic geometric gluing factorization (with its normalization)
  and a separately convergent-to-zero logarithmic gluing defect.

No field of a structure asserts Proposition 5.1 itself.
The real zeta derivative at -1 is an explicit parameter, not manufactured
from a closed-form target coefficient.

The sign of the jump contribution is negative in the gluing formula; its
logarithmic limit therefore contributes +log 2.  This is important for
detecting missing zeta-scaling and zero-mode factors.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open ArithCoh.Archimedean.Wentworth
open Filter

/-- Logarithm of the exact disk constant from [Wb], equation (28),
used in the SQUARED Dirichlet disk determinant asymptotic:
log D_disk(t)^2 = diskLogConstant - (1/3) log|t| + o(1). -/
def diskLogConstant (ζd : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.log 2 -
    Real.log (2 * Real.pi) - 4 * ζd - (5 / 6 : ℝ)

/-- The D/J/A constant sum equals the negative genus-zero constant / 6.
This is an arithmetic check of signs and normalizations, not a
derivation of the disk determinant or the anomaly. -/
theorem disk_jump_anomaly_normalization (ζd : ℝ) :
    -diskLogConstant ζd - 1 + Real.log 2 =
      -(wC0 ζd) / 6 := by
  simp only [diskLogConstant, wC0]
  ring

/-- W08 Proposition 5.1 follows conditionally from the four *earlier*
analytic inputs D, J, A, G.

\`diskLogSq t\` is log (det_\zeta Δ_disk(t))^2, not log det of the
closed surface.  \`jumpLogRatio t\` is the logarithm of the normalized
jump determinant.  \`anomaly t\` is the TOTAL anomaly, with the
normal-derivative boundary term.  The factorization uses the BFK/Proposition 2.5 sign convention.
Crucially, Proposition 2.5 states a LIMIT; the gluingDefect models
its remaining o(1) logarithmic correction, not an identically zero term.

\`L t\` denotes log|t| and \`A_Q\` is the degeneration exponent.
An arbitrary nontrivial filter allows the genuine t -> 0 limit to be
instantiated only after geometric plumbing data are constructed.
-/
theorem logQ_prop51_from_disk_jump_anomaly
    {α : Type*} (F : Filter α)
    (ζd : ℝ) (logQPlus logQMinus A_Q : ℝ)
    (L logQT diskLogSq jumpLogRatio anomaly gluingDefect : α → ℝ)
    (hgluing : ∀ t,
      logQT t = logQPlus + logQMinus -
        diskLogSq t - jumpLogRatio t + anomaly t + gluingDefect t)
    (hGluingDefect : Tendsto gluingDefect F (nhds 0))
    (hDisk : Tendsto
      (fun t => diskLogSq t + (1 / 3 : ℝ) * L t) F
      (nhds (diskLogConstant ζd)))
    (hJump : Tendsto jumpLogRatio F (nhds (-Real.log 2)))
    (hAnomaly : Tendsto
      (fun t => anomaly t - (A_Q - (1 / 3 : ℝ)) * L t) F
      (nhds (-1))) :
    Tendsto (fun t => logQT t - A_Q * L t) F
      (nhds (logQPlus + logQMinus - wC0 ζd / 6)) := by
  have hBase : Tendsto
      (fun _ : α => logQPlus + logQMinus) F
      (nhds (logQPlus + logQMinus)) := tendsto_const_nhds
  have hSum : Tendsto
      (fun t => (logQPlus + logQMinus -
        (diskLogSq t + (1 / 3 : ℝ) * L t) - jumpLogRatio t) +
        (anomaly t - (A_Q - (1 / 3 : ℝ)) * L t) + gluingDefect t) F
      (nhds ((logQPlus + logQMinus -
        diskLogConstant ζd - (-Real.log 2)) + (-1) + 0)) :=
    (((hBase.sub hDisk).sub hJump).add hAnomaly).add hGluingDefect
  have hFunction :
      (fun t : α => logQT t - A_Q * L t) =
      (fun t : α => (logQPlus + logQMinus -
        (diskLogSq t + (1 / 3 : ℝ) * L t) - jumpLogRatio t) +
        (anomaly t - (A_Q - (1 / 3 : ℝ)) * L t) + gluingDefect t) := by
    funext t
    rw [hgluing t]
    ring
  have hNorm :
      ((logQPlus + logQMinus -
          diskLogConstant ζd - (-Real.log 2)) + (-1) + 0) =
        logQPlus + logQMinus - wC0 ζd / 6 := by
    have hsmoke := disk_jump_anomaly_normalization ζd
    linarith
  rw [← hFunction, hNorm] at hSum
  exact hSum

/-- Two levels of the reverse proof graph are now composed:
  D+J+A+BFK ==> Proposition 5.1
  Proposition 5.1+delta degeneration+W08 (1.1) ==> genus recurrence.

Nothing here discharges BFK, D, J, A, delta degeneration, or the
construction of the surface-dependent invariants.
-/
theorem splitting_from_disk_jump_anomaly
    {α : Type*} (F : Filter α) [NeBot F]
    (ζd : ℝ) (actualC : ℕ → ℝ) (g₁ g₂ : ℕ)
    (deltaPlus deltaMinus logQPlus logQMinus : ℝ)
    (deltaT logQT L diskLogSq jumpLogRatio anomaly gluingDefect : α → ℝ)
    (A_delta A_Q : ℝ)
    (hCoeff : A_delta = 6 * A_Q)
    (hPlus : GenusConstantRelation actualC g₁ deltaPlus logQPlus)
    (hMinus : GenusConstantRelation actualC g₂ deltaMinus logQMinus)
    (hFamily : ∀ t, GenusConstantRelation actualC (g₁ + g₂)
      (deltaT t) (logQT t))
    (hDelta : Tendsto (fun t => deltaT t - A_delta * L t) F
      (nhds (deltaPlus + deltaMinus)))
    (hGluing : ∀ t,
      logQT t = logQPlus + logQMinus -
        diskLogSq t - jumpLogRatio t + anomaly t + gluingDefect t)
    (hGluingDefect : Tendsto gluingDefect F (nhds 0))
    (hDisk : Tendsto
      (fun t => diskLogSq t + (1 / 3 : ℝ) * L t) F
      (nhds (diskLogConstant ζd)))
    (hJump : Tendsto jumpLogRatio F (nhds (-Real.log 2)))
    (hAnomaly : Tendsto
      (fun t => anomaly t - (A_Q - (1 / 3 : ℝ)) * L t) F
      (nhds (-1))) :
    actualC (g₁ + g₂) =
      actualC g₁ + actualC g₂ - wC0 ζd := by
  have hQ := logQ_prop51_from_disk_jump_anomaly F ζd
    logQPlus logQMinus A_Q L logQT diskLogSq
    jumpLogRatio anomaly gluingDefect hGluing hGluingDefect
    hDisk hJump hAnomaly
  exact splitting_from_delta_and_logQ_limits F ζd actualC g₁ g₂
    deltaPlus deltaMinus logQPlus logQMinus deltaT logQT L
    A_delta A_Q hCoeff hPlus hMinus hFamily hDelta hQ

end ArithCoh.Archimedean.WentworthReverse
