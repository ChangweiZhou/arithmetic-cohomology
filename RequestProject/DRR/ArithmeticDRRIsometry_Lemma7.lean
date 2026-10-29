module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma6
public import RequestProject.Archimedean.GagaComparison
public import RequestProject.Archimedean.WentworthConstants
public import RequestProject.Archimedean.WentworthReconciliation

/-!
# DRR isometry — Lemma 7: second weakening pass

Two more feeder streams have landed since Lemma 6:

(a) **GAGA-DET.** The analytic determinant line (Quillen metric) versus the
    integral determinant lattice (M2's `DetLattice`) as `M5MetrizedLine`s:
    the defect between them is exactly `Real.log a` for the unique positive
    scalar `a` from `det_identification_scalar` — the "isometry up to the
    explicitly named analytic factor" at the level of norm defects.
(b) **4·log(2π) reconciliation.** The isometry's pinned `shift_2pi` is exactly
    the historical raw-formula difference (not a metric conversion) (`bose_a0_vs_jorgenson`),
    propagating to genus `g` with the `(1−g)` factor (`shift_propagation`).

Deliberately NOT weakened here (no genuine bridge exists in the current
material): the Pic-level `hmum` from the system-level Mumford gluing
(`global_mumford_canonical` lives in the `LineBundleSystem` formalism;
`absoluteRR_up_zero` needs `lambda^12 = kappa * delta` in `CommRing.Pic` —
no proved identification between the two formalisms), the Faltings-correction
identification (needs the analytic Faltings-metric bridge), and the `a(0)`
evaluation (conditional on the named `A0SpectralData`).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean
open ArithCoh.Archimedean.Wentworth
open ArithCoh.Mumford.IntegralLinesOmegaSq
open NumberField
open scoped TensorProduct

namespace ArithCoh.DRR.Isometry

variable {K : Type} [Field K] [NumberField K]

/-! ## (a) GAGA-DET: analytic vs integral determinant as metrized lines -/

/-- The analytic determinant line with its Quillen metric, as an
`M5MetrizedLine` (generator = the identified lattice generator). -/
def analyticDetMetrizedLine {J : DetLattice K} [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]
    (A : AnalyticDetLineData) (I : IntegralDetData J)
    (x₀ : LatCoe J ⊗[𝓞 K] ℂ) (hx₀ : x₀ ≠ 0) : M5MetrizedLine where
  genNorm := A.quillen.quillenNorm (I.ident x₀)
  genNorm_pos := A.quillen.qn_pos _ (by
    intro h
    apply hx₀
    have h1 : I.ident x₀ = I.ident 0 := by rw [h, map_zero]
    exact I.ident.injective h1)

/-- The integral determinant lattice with its lattice norm, as an
`M5MetrizedLine`. -/
def integralDetMetrizedLine {J : DetLattice K} [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]
    (I : IntegralDetData J) (x₀ : LatCoe J ⊗[𝓞 K] ℂ) (hx₀ : x₀ ≠ 0) :
    M5MetrizedLine where
  genNorm := I.latNorm x₀
  genNorm_pos := I.latNorm_pos x₀ hx₀

/-- **GAGA-DET weakening.** The defect between the analytic-determinant
metrized line and the integral-lattice metrized line is `log a`, where `a`
is the unique positive scalar identifying the Quillen norm with the
transported lattice norm (`det_identification_scalar`). -/
theorem gaga_det_defect_log_scalar {J : DetLattice K} [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)]
    (A : AnalyticDetLineData) (I : IntegralDetData J)
    (x₀ : LatCoe J ⊗[𝓞 K] ℂ) (hx₀ : x₀ ≠ 0)
    (a : ℝ) (ha : 0 < a ∧ ∀ x : LatCoe J ⊗[𝓞 K] ℂ,
      A.quillen.quillenNorm (I.ident x) = a * I.latNorm x) :
    m5NormDefect (analyticDetMetrizedLine A I x₀ hx₀)
      (integralDetMetrizedLine I x₀ hx₀) 1 = Real.log a := by
  have hxpos : 0 < I.latNorm x₀ := I.latNorm_pos x₀ hx₀
  have hane : a ≠ 0 := ne_of_gt ha.1
  have hxne : I.latNorm x₀ ≠ 0 := ne_of_gt hxpos
  have hqx : A.quillen.quillenNorm (I.ident x₀) = a * I.latNorm x₀ := ha.2 x₀
  show -Real.log (‖(1 : ℂ)‖ * I.latNorm x₀ / A.quillen.quillenNorm (I.ident x₀))
      = Real.log a
  rw [norm_one, one_mul, hqx]
  have h1 : I.latNorm x₀ / (a * I.latNorm x₀) = 1 / a := by
    field_simp
  rw [h1, Real.log_div one_ne_zero hane, Real.log_one, zero_sub, neg_neg]

/-! ## (b) The 4·log(2π) shift, reconciled -/

/-- Historical raw-expression arithmetic for the pinned scalar only.
This does not justify the scalar as a production metric conversion. -/
theorem shift_reconciliation (ζd : ℝ) (C : WentworthConstants) :
    (NormalizationConstants.ofWentworth C).shift_2pi
      = boseA0 ζd - jorgensonA0 ζd := by
  have h := bose_a0_vs_jorgenson ζd
  show 4 * Real.log (2 * Real.pi) = boseA0 ζd - jorgensonA0 ζd
  linarith

/-- Historical raw-expression arithmetic at genus g only. The retracted
comparison is not a metric convention; an actual canonical norm comparison
must independently establish its normalization. -/
theorem shift_reconciliation_genus (ζd : ℝ) (C : WentworthConstants) :
    (1 - (C.g : ℝ)) * boseA0 ζd
      = agOf .Jorgenson ζd C.g
        + (1 - (C.g : ℝ)) * (NormalizationConstants.ofWentworth C).shift_2pi := by
  have h := shift_propagation ζd C.g
  have hs : (NormalizationConstants.ofWentworth C).shift_2pi
      = 4 * Real.log (2 * Real.pi) := rfl
  rw [hs]
  linear_combination h

end ArithCoh.DRR.Isometry
