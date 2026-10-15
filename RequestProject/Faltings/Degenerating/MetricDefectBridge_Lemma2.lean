module

public import RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma1
public import RequestProject.Archimedean.DeligneConstantMetric_Lemma3
public import RequestProject.Archimedean.M5DeltaDefect

/-!
# Metric-defect bridge — Lemma 2: boundary decomposition of the defect

The bridge setup: a Quillen–Faltings metric (whose `rel_F` defines the
Faltings metric from `δ`), the paper's degeneration data with coherence
`M.delta = D.delta s`, the named Arakelov-side boundary data, and metrized
lines realizing the log-norms. Proved: the Faltings log-norm's boundary
form and the defect's exact boundary decomposition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean
open ArithCoh.Archimedean.DeligneConstantMetric

namespace ArithCoh.Faltings.Degenerating.Bridge

variable {ζd : ℝ} {Γ : DualGraph} {g : ℕ}

/-- Bridge setup: Faltings metric from `δ` (`rel_F`), the paper's
degeneration data coherent at `s`, Arakelov boundary data, and metrized
lines realizing the log-norms. -/
public structure FaltingsBridgeData (ζd : ℝ) (Γ : DualGraph) (g : ℕ) where
  M : QuillenFaltingsMetric ζd
  hg : M.g = g
  D : FaltingsDegenerationData Γ g
  s : ℝ
  coherence : M.delta = D.delta s
  A : ArakelovBoundaryData
  L_Ar : M5MetrizedLine
  L_F : M5MetrizedLine
  ar_realize : Real.log L_Ar.genNorm = A.hAr s
  f_realize : Real.log L_F.genNorm = M.F.logNorm

/-- The Faltings log-norm at the degeneration, via Theorem 7:
`h_F = principal(s)/4 + h_Θ + bounded/4`. -/
public theorem faltings_logNorm_boundary (B : FaltingsBridgeData ζd Γ g) :
    B.M.F.logNorm
      = B.D.principal B.s / 4 + B.M.Theta.logNorm + B.D.boundedRem B.s / 4 := by
  have hF := B.M.rel_F
  have hcoh := B.coherence
  have h7 := B.D.theorem7 B.s
  rw [hcoh, h7] at hF
  linarith

/-- The defect's exact boundary decomposition. With `μ = 1`,
`m5NormDefect = log N_Ar − log N_F = h_Ar − h_F`. -/
public theorem defect_boundary_form (B : FaltingsBridgeData ζd Γ g) :
    m5NormDefect B.L_Ar B.L_F 1
      = (B.A.principalAr B.s - B.D.principal B.s / 4 - B.M.Theta.logNorm)
        + (B.A.boundedRemAr B.s - B.D.boundedRem B.s / 4) := by
  have hdef : m5NormDefect B.L_Ar B.L_F 1
      = B.A.hAr B.s - B.M.F.logNorm := by
    unfold m5NormDefect
    rw [norm_one, one_mul,
      Real.log_div (ne_of_gt B.L_F.genNorm_pos) (ne_of_gt B.L_Ar.genNorm_pos)]
    rw [B.ar_realize, B.f_realize]
    ring
  have hF := faltings_logNorm_boundary B
  have hA := B.A.boundary B.s
  linarith

/-- The ledger's missing identification, stated on the bridge data. -/
public def FaltingsCorrectionID (B : FaltingsBridgeData ζd Γ g)
    (c_g shift : ℝ) : Prop :=
  m5NormDefect B.L_Ar B.L_F 1 = c_g + shift

end ArithCoh.Faltings.Degenerating.Bridge
