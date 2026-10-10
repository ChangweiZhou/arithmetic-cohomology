module

public import RequestProject.Archimedean.M5ArakelovGreen

/-!
# Metrized Deligne pairing (M5, named input)

For line bundles L, M on the complex fiber X_σ, the Deligne pairing ⟨L, M⟩
is a complex line. With the Arakelov metrics from the Green data, it carries
a canonical Hermitian metric.

Since a Hermitian metric on a 1-dimensional complex vector space is
determined by the norm of any nonzero vector, we model the metrized pairing
line by its Green data together with the norm scalar. This is what gives W
(via ⟨ω̄, ω̄⟩). The geometric Deligne pairing construction is a separate
obligation (Stage 1B); no Quillen metric is used (decision A).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L M : C.X.Modules)

/-- A metrized Deligne pairing line (named input).

Packages the Arakelov Green data (determining the metric) with the norm of
a distinguished generator. Any Hermitian metric on a 1-dim space is
determined by this positive real. -/
structure M5MetrizedDelignePairing where
  /-- The underlying Arakelov Green data. -/
  greenData : M5ArakelovGreenData C σ hSmooth L
  /-- Norm of the distinguished generator (positive real determining the metric). -/
  genNorm : ℝ
  genNorm_pos : 0 < genNorm

/-- The norm on the pairing line, for a scalar multiple of the generator. -/
def m5DelignePairingNorm (P : M5MetrizedDelignePairing C σ hSmooth L)
    (z : ℂ) : ℝ :=
  ‖z‖ * P.genNorm

/-- The norm is nonnegative. -/
theorem m5DelignePairingNorm_nonneg (P : M5MetrizedDelignePairing C σ hSmooth L)
    (z : ℂ) : 0 ≤ m5DelignePairingNorm C σ hSmooth L P z := by
  unfold m5DelignePairingNorm
  exact mul_nonneg (norm_nonneg _) P.genNorm_pos.le

/-- The norm vanishes iff the scalar vanishes. -/
theorem m5DelignePairingNorm_eq_zero_iff (P : M5MetrizedDelignePairing C σ hSmooth L)
    (z : ℂ) : m5DelignePairingNorm C σ hSmooth L P z = 0 ↔ z = 0 := by
  unfold m5DelignePairingNorm
  rw [mul_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · exact norm_eq_zero.mp h
    · exact absurd h (ne_of_gt P.genNorm_pos)
  · intro h
    left
    rw [h, norm_zero]

end ArithCoh.Archimedean
