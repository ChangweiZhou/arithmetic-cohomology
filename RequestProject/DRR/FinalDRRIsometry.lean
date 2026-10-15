module

public import RequestProject.DRR.AnomalyFormula
public import RequestProject.DRR.Normalization_A0
public import RequestProject.DRR.Normalization_Collapse
public import RequestProject.DRR.ArithmeticDRRIsometry

/-!
# Gap-4 — final assembly: the normalized arithmetic DRR isometry

`FinalDRRInput` unifies landed constructions with exact named inputs,
discharging the old hypothesis-fields (`anomaly_ag` via `full_anomaly_chain`,
`faltingsCorrection_cg` via `FaltingsCorrectionIdentification`, `a(0)` via
`ag_spectral_normalization`). Proved: `final_defect_pinned`,
`final_exact_isometry`, `final_noether_shape`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- Unified input: landed constructions + exact named analytic inputs.
    `picHmum` is the Pic-level Mumford normalization `hmum`
    (`lambda^12 = kappa * delta` in `CommRing.Pic`, as `absoluteRR_up_zero`
    needs it) — gap 3's territory, carried here as an explicit Prop. -/
structure FinalDRRInput (C : WentworthConstants) where
  l2 : M5MetrizedLine
  rhsAr : M5MetrizedLine
  rhsF : M5MetrizedLine
  logT : ℝ
  mu : ℂ
  mu_ne : mu ≠ 0
  bgs : BGSAnomalyInput l2 logT
  jorg : JorgensonTorsionEvaluation C logT
  fdelta : FaltingsDeltaIdentification l2 rhsAr mu
  fcorr : FaltingsCorrectionIdentification rhsAr rhsF C.wc_cg
  picHmum : Prop
  deg : IsometryDegreeBridge

/-- The unified input realizes the old interface, discharging every
    feeder-weakened field. -/
def FinalDRRInput.toMetrized {C : WentworthConstants}
    (F : FinalDRRInput C) : MetrizedDRRInput C.g :=
  { NC := NormalizationConstants.ofWentworth C
    lamQuillen := quillenMetrizedLine F.l2 F.logT
    lamL2 := F.l2
    anomaly := -F.logT
    anomaly_eq := quillen_anomaly_eq F.l2 F.logT
    anomaly_ag := F.jorg.torsion_eq
    rhsArakelov := F.rhsAr
    rhsFaltings := F.rhsF
    faltingsCorrection := C.wc_cg + 4 * Real.log (2 * Real.pi)
    faltingsCorrection_eq := F.fcorr.correction_eq
    faltingsCorrection_cg := rfl
    mu := F.mu
    mu_ne := F.mu_ne }

/-- **Final pinned defect.** The metrized DRR isomorphism (Quillen on
    λ¹², Faltings on the RHS) has defect exactly `δF − 4g·log(2π)`. -/
theorem final_defect_pinned {C : WentworthConstants} (F : FinalDRRInput C) :
    m5NormDefect (quillenMetrizedLine F.l2 F.logT) F.rhsF F.mu
      = F.fdelta.faltingsDelta - 4 * (C.g : ℝ) * Real.log (2 * Real.pi) := by
  have h := total_defect_collapse F.toMetrized C rfl rfl rfl
  have hd : m5DeltaF F.toMetrized.lamL2 F.toMetrized.rhsArakelov
      F.toMetrized.mu = F.fdelta.faltingsDelta := F.fdelta.delta_eq
  rw [hd] at h
  exact h

/-- **Final exact isometry.** With the Riemann–Roch-adjusted target metric
    the DRR map is an exact isometry of metrized lines. -/
theorem final_exact_isometry {C : WentworthConstants} (F : FinalDRRInput C) :
    m5NormDefect (quillenMetrizedLine F.l2 F.logT)
      (adjustTarget F.rhsF
        (m5NormDefect (quillenMetrizedLine F.l2 F.logT) F.rhsF F.mu))
      F.mu = 0 :=
  normDefect_adjust_exact _ _ _ F.mu_ne

/-- **Final (N) shape.** The degree form with Faltings' δ identified. -/
theorem final_noether_shape {C : WentworthConstants} (F : FinalDRRInput C)
    (hF W Dthick : ℝ)
    (hLam : F.deg.deg F.l2 = 12 * hF)
    (hRhs : F.deg.deg F.rhsAr
      = W + Dthick - 4 * (C.g : ℝ) * Real.log (2 * Real.pi)) :
    12 * hF = W + Dthick + F.fdelta.faltingsDelta
      - 4 * (C.g : ℝ) * Real.log (2 * Real.pi) := by
  have h := noether_shape_of_isometry F.toMetrized F.deg hF W Dthick hLam hRhs
  have hd : m5DeltaF F.toMetrized.lamL2 F.toMetrized.rhsArakelov
      F.toMetrized.mu = F.fdelta.faltingsDelta := F.fdelta.delta_eq
  rw [hd] at h
  exact h

end ArithCoh.DRR.Isometry
