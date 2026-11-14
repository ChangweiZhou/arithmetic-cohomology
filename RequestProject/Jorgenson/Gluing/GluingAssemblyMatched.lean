module

public import RequestProject.Jorgenson.Gluing.GluingAssembly
public import RequestProject.Jorgenson.Gluing.GluingAssemblyRobin
public import RequestProject.Jorgenson.Gluing.CapDtNPair
public import RequestProject.Jorgenson.Gluing.UniformGapTrace
public import RequestProject.Jorgenson.Gluing.UniformGapHS
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsGate

/-!
# Gluing assembly, part 3: one fibre against its capped base at the matched radii

The gate `matchedPair_hdd_of_comparison_noCoeff` uses the one-radius capped form
`cappedForm … L … r₀` (cut `|z| = r₀` in both marked disks). The exterior transfer identifies the
fibre exterior with the capped exterior for the cut radii `r₁ = ρ₂`, `r₂ = |τ|/ρ₁`; these agree
with `r₀` for the **matched fibre radii**

  `ρ₂ = r₀`, `ρ₁ = |τ|/r₀`   (neck length `ℓ = log(r₀ / (|τ|/r₀)) = log(r₀²/|τ|)`).

At these radii:

* **`matched_IX`**: the exterior isometry `KerIso (nsOutside …) (matchedCapOutside … r₀ r₀ …)`;
* **`matched_hX`**, **`matched_hX_eventually`**: the T6 identity
  `U (R_cap − N_pair) U⁻¹ = R_fib − 2π N_ann` against `cappedForm … L … r₀`;
* **`CapPairDtNIdentity`** (a named `Prop`, proved in `GluingAssemblyResidual`): the DtN of the matched cap pair is the
  explicit cap inner DtN `capInnerDtN T μ (capRobin δ μ) (capRobin δ μ)`
  (`T = capCutLength L r₀`, `δ = capRadius L`);
* **`matched_pairComparison`**: under `CapPairDtNIdentity` and uniform-gap data
  (gap `δ₀` of both forms, trace bound `Γ` of both forms, `‖P_f(1)‖_HS ≤ Pi₀`), for `ℓ ≥ 8`,
  `T ≥ 4`, `λ > 0`: `PairComparison (fibreForm …) (cappedForm …) λ K₀ M₀ a b` with
  `K₀ = uniformK δ₀ 1 Γ`, `M₀ = uniformM δ₀ Pi₀`, `a = capPairA ℓ T λ`,
  `b = derivDecay ℓ T (capRobinConst 1) λ`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.ExteriorTransfer ArithCoh.Jorgenson.Gluing.CapRobinDeriv
open ArithCoh.Jorgenson.Gluing.CapModeExist ArithCoh.Jorgenson.Gluing.UniformGap
open ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.GluingAssembly

/-- The matched fibre radius `‖τ‖ / (‖τ‖/r₀) = r₀`. -/
theorem matched_radius (τ : Parameter) {r₀ : ℝ} (hr : 0 < r₀) :
    ‖τ.value‖ / (‖τ.value‖ / r₀) = r₀ := by
  have hτ : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  field_simp

section Matched

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **The cap-pair DtN identification** (proved: `capPairDtNIdentity_holds` in
`GluingAssemblyResidual`, from `matchedCapPair_R_eq_capDiskOp`). For every large cap length `L` (cap radius
`δ = capRadius L`, cut `|z| = r₀` in both marked disks, `√2 δ < r₀ < ¼`) and every `μ > 0`, the
DtN operator `R(μ)` of the matched cap pair (`matchedCapPair`, the two cap disks
`|z| ≤ r₀` of the matched capped base, a local model depending on `L`, `r₀` only) is the explicit
mode-block cap inner DtN `capInnerDtN (capCutLength L r₀) μ b b` with the Robin data
`b = capRobin δ μ` of the constructed cap mode solutions (`= capDiskOp C C` for
`C = capModeSolutions δ μ (log r₀)`, by `capDiskOp_eq_capInnerDtN`, `capRobin_eq_robin`). -/
def CapPairDtNIdentity (r₀ : ℝ) : Prop :=
  ∀ᶠ L in atTop, ∀ (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4) (μ : ℝ), 0 < μ →
    (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ h₁ h₂ (spinAnalyticPartition P)).R μ =
      capInnerDtN (capCutLength L r₀) μ (capRobin (capRadius_pos L) μ)
        (capRobin (capRadius_pos L) μ)

variable (τ : Parameter) {r₀ : ℝ} (h₁ : 4 * ‖τ.value‖ < ‖τ.value‖ / r₀)
  (h₁₂ : ‖τ.value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4)
  (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀)

theorem fibreForm_eq_nsForm :
    fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ =
      nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ := rfl

theorem cappedForm_eq_matchedCapForm :
    cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂ =
      matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ hr₁ h₂ (spinAnalyticPartition P) :=
  rfl

omit h₁ h₁₂ in
include hr₁ in
theorem pos_r₀ : 0 < r₀ := (sqrt_two_mul_capRadius_pos L).trans hr₁

omit h₁ h₁₂ h₂ in
include hr₁ in
theorem matched_k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / (‖τ.value‖ / r₀) := by
  rw [matched_radius τ (pos_r₀ L hr₁)]; exact hr₁

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The exterior isometry at the matched radii.** -/
theorem matched_IX :
    Nonempty (KerIso (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂)
      (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ hr₁ h₂
        (spinAnalyticPartition P))) := by
  have key : ∀ (r : ℝ), r = r₀ → ∀ (k : Real.sqrt 2 * capRadius L < r) (k' : r < 1 / 4),
      KerIso (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂)
        (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ k k'
          (spinAnalyticPartition P)) →
      Nonempty (KerIso (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂)
        (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ hr₁ h₂
          (spinAnalyticPartition P))) := by
    intro r hr k k' I
    subst hr
    exact ⟨I⟩
  exact key _ (matched_radius τ (pos_r₀ L hr₁)) _ _
    (extIX B S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) (spinAnalyticPartition P)
      h₁ h₁₂ h₂ L hr₁ (matched_k₂ τ L hr₁))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX` at the matched radii**, against the one-radius capped form. -/
theorem matched_hX {μ : ℝ} (hμ : 0 < μ) :
    conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
        ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).R μ -
          (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ hr₁ h₂
            (spinAnalyticPartition P)).R μ) =
      (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (r₀ / (‖τ.value‖ / r₀))) := by
  have key : ∀ (r : ℝ), r = r₀ → ∀ (k : Real.sqrt 2 * capRadius L < r) (k' : r < 1 / 4),
      conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
        ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ k k'
            (spinAnalyticPartition P)).R μ -
          (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ k k'
            (spinAnalyticPartition P)).R μ) =
        (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
          (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (r₀ / (‖τ.value‖ / r₀))) →
      conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
        ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).R μ -
          (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ hr₁ h₂
            (spinAnalyticPartition P)).R μ) =
        (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
          (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (r₀ / (‖τ.value‖ / r₀))) := by
    intro r hr k k' H
    subst hr
    exact H
  exact key _ (matched_radius τ (pos_r₀ L hr₁)) _ _
    (ext_hX_uncond B S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) (spinAnalyticPartition P)
      h₁ h₁₂ h₂ L hr₁ (matched_k₂ τ L hr₁) hμ)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`PairComparison` of one fibre with its capped base at the matched radii.** Under the
cap-pair DtN identification at `L` and uniform-gap data (gap `δ₀` of both forms, trace bound `Γ`
of both forms, `‖P_f(1)‖_HS ≤ Pi₀`), for `ℓ = log(r₀/(|τ|/r₀)) ≥ 8`, `T = capCutLength L r₀ ≥ 4`
and `λ > 0`: `K = uniformK δ₀ 1 Γ`, `M = uniformM δ₀ Pi₀`, `a = capPairA ℓ T λ`,
`b = derivDecay ℓ T (capRobinConst 1) λ`. -/
theorem matched_pairComparison
    (hN : ∀ μ, 0 < μ →
      (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L hr₁ h₂ hr₁ h₂ (spinAnalyticPartition P)).R μ =
        capInnerDtN (capCutLength L r₀) μ (capRobin (capRadius_pos L) μ)
          (capRobin (capRadius_pos L) μ))
    {δ₀ Γ Pi₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hgf : ∀ u, δ₀ * ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).ι u‖ ^ 2 ≤
      (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).q u u)
    (hgc : ∀ u, δ₀ * ‖(cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).ι u‖ ^ 2 ≤
      (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).q u u)
    (hΓf : ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ‖ ≤ Γ)
    (hΓc : ‖(cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).γ‖ ≤ Γ)
    (hPi : hsNorm ((fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).P 1) ≤ Pi₀)
    (hℓ : 8 ≤ Real.log (r₀ / (‖τ.value‖ / r₀))) (hT : 4 ≤ capCutLength L r₀)
    {lam : ℝ} (hlam : 0 < lam) :
    PairComparison (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
      (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂) lam hlam
      (uniformK δ₀ 1 Γ) (uniformM δ₀ Pi₀)
      (capPairA (Real.log (r₀ / (‖τ.value‖ / r₀))) (capCutLength L r₀) lam)
      (derivDecay (Real.log (r₀ / (‖τ.value‖ / r₀))) (capCutLength L r₀) (capRobinConst 1)
        lam) := by
  have hδ := capRadius_pos L
  set C := capModeSolutions hδ hlam.le (Real.log r₀)
  have hCC : capDiskOp C C =
      capInnerDtN (capCutLength L r₀) lam (capRobin hδ lam) (capRobin hδ lam) := by
    rw [capDiskOp_eq_capInnerDtN hlam hr₁]
    have e : C.robin = capRobin hδ lam := funext fun n =>
      (capRobin_eq_robin hδ hlam.le (Real.log r₀) n).symm
    rw [e]
  have hXa : conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
      ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).R lam - capDiskOp C C) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂).R lam := by
    rw [hCC, ← hN lam hlam, matched_hX B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ L hr₁ hlam]
    have e := nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ hlam
    rw [fibreForm, e, add_sub_cancel_right]
  have ha := fibre_cap_norm_R_sub_conjL_le_decay B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ L hr₁
    h₂ hlam (by linarith) (by linarith) C C (norm_transferPhase τ) norm_one_phase hXa
  have hXb : ∀ᶠ μ in 𝓝 lam,
      (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
          (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (r₀ / (‖τ.value‖ / r₀))) =
        conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
          ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂).R μ -
            capInnerDtN (capCutLength L r₀) μ (capRobin hδ μ) (capRobin hδ μ)) := by
    filter_upwards [lt_mem_nhds hlam] with μ hμ
    rw [← hN μ hμ, matched_hX B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ L hr₁ hμ]
  have hb := traceNorm_deriv_R_sub_conjL_le_capRobin
    (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
    (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂) (norm_transferPhase τ) norm_one_phase
    hℓ hT hlam hδ hδ hXb
  rw [max_self, capRobinConst_eq_one hδ] at hb
  exact pairComparison_of_uniform _ _ hδ₀ one_pos
    ⟨hgf, fibreForm_closed B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂, hΓf⟩
    ⟨hgc, cappedForm_closed B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ h₂, hΓc⟩
    (nsTwoCircle_isHilbertSchmidt_P B τ S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ one_pos)
    hPi hlam _ ha hb

end Matched

end ArithCoh.Jorgenson.Gluing.GluingAssembly
