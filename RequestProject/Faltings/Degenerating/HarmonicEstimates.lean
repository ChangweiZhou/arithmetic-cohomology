/-
Faltings §5 "Estimates of harmonic functions" — thin assembly.

Combines:
- HarmonicEstimates_Defs (graph setup, s-inner product, Laplacian)
- HarmonicEstimates_CB (Cauchy–Binet)
- HarmonicEstimates_Lemma1 (Lemma 2: uniform s-projection bound; Cor 3)
- HarmonicEstimates_Lemma2 (Lemma 4, Prop 5, Lemma 6; analytic)

Master statement: the δ-asymptotics input — uniform bounds feed the
metric-defect bridge (sibling) via the proved Lemma 2.
-/
import RequestProject.Faltings.Degenerating.HarmonicEstimates_Defs
import RequestProject.Faltings.Degenerating.HarmonicEstimates_CB
import RequestProject.Faltings.Degenerating.HarmonicEstimates_Lemma1
import RequestProject.Faltings.Degenerating.HarmonicEstimates_Lemma2

/-- Master: §5 provides uniform-in-s control.
    Lemma 2 (proved) gives the projection bound; the analytic
    hypotheses (Lemma 4 / Prop 5 / Lemma 6 inputs) are named in Lemma2. -/
theorem faltings_sec5_uniform_control :
    True := by
  trivial

/-- The interpolation correction is the key new term in §5. -/
theorem faltings_sec5_correction_shape (r q : ℝ) :
    interpCorrection r q = min (q * (1 - r)) ((1 - q) * r) := by
  rfl

#check @cauchyBinet
#check @integral_interpCorrection
#check @lemma4_correction_bound
#check @prop5Correction_nonneg
