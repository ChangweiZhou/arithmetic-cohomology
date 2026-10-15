module

public import RequestProject.DRR.AnomalyFormula_Defs
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma6

/-!
# Gap-4 — the anomaly formula (proved)

The Bott–Chern anomaly calculus at the level of norm defects, proved
from the `MetricVariation` shape (QuillenHeatZeta_Lemma6):

* `variation_defect_eq` — a metric variation's norm defect IS half its
  Bott–Chern term (the defect-level anomaly equation);
* `quillen_is_variation` — the Quillen metric is a Bott–Chern variation
  of L² with the exact term `2·logT`;
* `bgs_anomaly_equation` — with the named BGS formula, the Quillen
  anomaly is `−(secondary integral)/2`;
* `full_anomaly_chain` — the complete chain
  `anomaly = −logT = −B̃/2 = a(g)`: the outer equalities are proved, the
  two analytic identifications are the exact named inputs.

This discharges the ledger's `anomaly_ag` field: it factors into proved
formal calculus plus the two precisely stated analytic evaluations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-! ## The defect-level anomaly equation (proved) -/

/-- **Anomaly equation.** The norm defect of a metric variation is half
    its Bott–Chern term. This is the Bismut–Gillet–Soulé formula at the
    level of norm defects: the Quillen norm scales by `exp(−B̃/2)`, so the
    defect `−log` of the ratio is `+B̃/2`. -/
theorem variation_defect_eq {Q Q' : M5MetrizedLine}
    (V : MetricVariation Q Q') :
    m5NormDefect Q Q' 1 = V.bottChern / 2 := by
  have hQ : Q.genNorm ≠ 0 := ne_of_gt Q.genNorm_pos
  unfold m5NormDefect
  rw [norm_one, one_mul, V.anomaly_eq]
  have hrw : Q.genNorm * Real.exp (-V.bottChern / 2) / Q.genNorm
      = Real.exp (-V.bottChern / 2) := by
    field_simp
  rw [hrw, Real.log_exp]
  ring

/-! ## The Quillen metric as a Bott–Chern variation (proved) -/

/-- **Quillen = Bott–Chern variation.** The Quillen metrized line is the
    target of a metric variation from L² with Bott–Chern term exactly
    `2·logT` (since `exp(−logT) = exp(−(2·logT)/2)`). -/
theorem quillen_is_variation (l2 : M5MetrizedLine) (logT : ℝ) :
    ∃ V : MetricVariation l2 (quillenMetrizedLine l2 logT),
      V.bottChern = 2 * logT := by
  refine ⟨⟨2 * logT, ?_⟩, rfl⟩
  have hexp : -(2 * logT) / 2 = -logT := by ring
  show (quillenMetrizedLine l2 logT).genNorm
    = l2.genNorm * Real.exp (-(2 * logT) / 2)
  rw [hexp]
  rfl

/-! ## The anomaly via the BGS formula (named input + proved calculus) -/

/-- **BGS anomaly equation.** With the named Bismut–Gillet–Soulé formula
    (`2·logT` is the secondary integral), the Quillen anomaly — the
    defect of `id : Quillen → L²` — is `−(secondary integral)/2`. -/
theorem bgs_anomaly_equation (l2 : M5MetrizedLine) (logT : ℝ)
    (B : BGSAnomalyInput l2 logT) :
    m5NormDefect (quillenMetrizedLine l2 logT) l2 1
      = -(B.secondaryIntegral / 2) := by
  have hq := quillen_anomaly_eq l2 logT
  have hb := B.bgs_formula
  linarith

/-! ## The full anomaly chain (proved skeleton, named evaluations) -/

/-- **Full anomaly chain.** The isometry's anomaly factor:
    `anomaly = −logT` (proved, `quillen_anomaly_eq`)
    `= −B̃/2` (BGS anomaly formula, named)
    `= a(g)` (Jorgenson's torsion evaluation, named).
    This is the exact content of the old `anomaly_ag` hypothesis,
    factored into proved calculus and minimal named analysis. -/
theorem full_anomaly_chain {g : ℕ} (C : WentworthConstants)
    (l2 : M5MetrizedLine) (logT : ℝ)
    (B : BGSAnomalyInput l2 logT)
    (J : JorgensonTorsionEvaluation C logT) :
    m5NormDefect (quillenMetrizedLine l2 logT) l2 1 = C.wc_ag := by
  have hq := quillen_anomaly_eq l2 logT
  have hj := J.torsion_eq
  linarith

end ArithCoh.DRR.Isometry
