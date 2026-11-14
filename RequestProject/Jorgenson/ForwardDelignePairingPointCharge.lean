module

public import RequestProject.Archimedean.ChartLogNormTranslatedTestPairing
public import RequestProject.Jorgenson.ForwardDelignePairingMetric

/-!
# Discharging the Poincaré–Lelong input of the (1.5.1) chart model

`LogPointCharge Ω` (local integrability of `log|z − a|` against tests and
`∫ log|z−a| Δψ = 2π ψ(a)`) is the proved point charge of the `main`-branch files
`RequestProject/Archimedean/ChartLogNorm*.lean` (`chartLogNormAt_test_integrable`,
`chartLogNormAtTestPairing_laplacian`). Those files are present in this worktree but are
untracked on `jorgenson/branch`; this file compiles against them and must be committed
together with them (their import closure).

Consequently the chart-level (1.5.1) results hold unconditionally:
`delignePairingLog_rational_left'`, `delignePairingLog_rational_right'`,
`delignePairingLog_symm'`, `poincareLelong_chart'`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped Distributions
open ArithCoh.Archimedean

namespace ArithCoh.Jorgenson.DeligneSerre

theorem logPointCharge (Ω : Opens ℂ) : LogPointCharge Ω where
  integrable a ψ := chartLogNormAt_test_integrable a ψ
  charge a ψ := chartLogNormAtTestPairing_laplacian a ψ

variable {Ω : Opens ℂ}

/-- `(1/2πi) d'd'' log|z−a|² = −δₐ`, unconditionally. -/
theorem poincareLelong_chart' (a : ℂ) (ψ : 𝓓(Ω, ℂ)) :
    -(1 / (4 * (Real.pi : ℂ))) * (∫ z, (2 * logDist a z) * chartLaplacian Ω ψ z) = -ψ a :=
  poincareLelong_chart (logPointCharge Ω) a ψ

namespace ChartLogNorm

/-- (1.4.1), first variable, unconditionally. -/
theorem delignePairingLog_rational_left' (u v : ChartLogNorm Ω) (c : ℂ) (E : ℂ →₀ ℤ)
    (hE : E.sum (fun _ n => (n : ℂ)) = 0) :
    delignePairingLog (rationalLogNorm c E hE + u) v =
      delignePairingLog u v + onDivisor v.div (rationalLogNorm (Ω := Ω) c E hE).eval :=
  delignePairingLog_rational_left (logPointCharge Ω) u v c E hE

/-- (1.4.1), second variable, unconditionally. -/
theorem delignePairingLog_rational_right' (u v : ChartLogNorm Ω) (c : ℂ) (E : ℂ →₀ ℤ)
    (hE : E.sum (fun _ n => (n : ℂ)) = 0) :
    delignePairingLog u (rationalLogNorm c E hE + v) =
      delignePairingLog u v + onDivisor u.div (rationalLogNorm (Ω := Ω) c E hE).eval :=
  delignePairingLog_rational_right (logPointCharge Ω) u v c E hE

/-- Symmetry of (1.5.1), unconditionally. -/
theorem delignePairingLog_symm' (u v : ChartLogNorm Ω) :
    delignePairingLog u v = delignePairingLog v u :=
  delignePairingLog_symm (logPointCharge Ω) u v

/-- Closed form of (1.5.1), unconditionally. -/
theorem delignePairingLog_eq' (u v : ChartLogNorm Ω) :
    delignePairingLog u v =
      -(1 / (4 * (Real.pi : ℂ))) * (∫ z, chartLaplacian Ω u.φ z * v.φ z) +
        divisorLogPairing v.div u.div :=
  delignePairingLog_eq (logPointCharge Ω) u v

end ChartLogNorm

end ArithCoh.Jorgenson.DeligneSerre
