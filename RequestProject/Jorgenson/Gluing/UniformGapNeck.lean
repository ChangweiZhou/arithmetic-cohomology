module

public import RequestProject.Jorgenson.Gluing.CollarDtNAnnulusPiece
public import RequestProject.Jorgenson.Gluing.UniformGapMode

/-!
# The neck gap on the NS fibre: `δ_neck = 1/16`, uniformly in `τ` (T6, (i), neck piece)

For a smooth section `f` of the flat-neck NS plumbing spin line supported (∂̄- and
`L²`-coefficients) in the collar `{4|τ| ≤ |z| ≤ ¼}` of the neck chart — the hypotheses of
`collar_qt_eq_cylEnergy` — the AtlasPort closed form satisfies

  **`neck_poincare`**: `(1/16) ‖ι u‖² ≤ q(u, u)`,   `u` = the graph element of `f`,

for **every** `τ` with `16|τ| ≤ 1` and every trace map `γ`: the constant does not depend on `τ`
(the neck length `L = log(1/(16|τ|)) → ∞`). Proof: `collar_qt_eq_cylEnergy` at `μ = 0, 1`
identifies `q(u,u)` and `‖ι u‖²` with the flat-cylinder energy and mass of the shifted cylinder
frame `G`; `G` vanishes on both boundary circles (`collarG_zero_left/right`, by continuity of the
chart coefficient, which vanishes off the closed collar); `cylEnergy_poincare` (`ν ∈ ½ + ℤ`).

This is the **neck piece** of the IMS localization (`ClosedForm_gap_of_localization`): it applies
to `χ_neck u` for the neck cutoff `χ_neck`, supported in the collar.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Gluing.NeckTrace
open scoped Manifold ContDiff

/-! ### Vanishing on the boundary circles -/

theorem eq_zero_of_tendsto_mul {F : ℂ → ℂ} {z₀ : ℂ} (hF : ContinuousAt F z₀) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) (h0 : ∀ n, F ((c n : ℂ) * z₀) = 0) : F z₀ = 0 := by
  have ht : Tendsto (fun n => (c n : ℂ) * z₀) atTop (𝓝 z₀) := by
    have := ((Complex.continuous_ofReal.tendsto 1).comp hc).mul_const z₀
    simpa using this
  have h1 := hF.tendsto.comp ht
  have h2 : Tendsto (F ∘ fun n => (c n : ℂ) * z₀) atTop (𝓝 0) := by
    have : (F ∘ fun n => (c n : ℂ) * z₀) = fun _ => 0 := funext h0
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

theorem tendsto_inner_seq : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) / 2) atTop (𝓝 1) := by
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2).const_sub (1 : ℝ)
  simpa using this

theorem tendsto_outer_seq : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)
  simpa using this

theorem inner_seq_bounds (n : ℕ) :
    1 / 2 ≤ 1 - 1 / ((n : ℝ) + 1) / 2 ∧ 1 - 1 / ((n : ℝ) + 1) / 2 < 1 := by
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  constructor <;> linarith

theorem outer_seq_bounds (n : ℕ) :
    1 < 1 + 1 / ((n : ℝ) + 1) ∧ 1 + 1 / ((n : ℝ) + 1) ≤ 2 := by
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  constructor <;> linarith

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

/-- A chart coefficient of the neck chart vanishing off the collar vanishes on the boundary
circles `|z| = 4|τ|` and `|z| = ¼` (continuity). -/
theorem chartRep_eq_zero_of_boundary (hτ : 16 * ‖τ.value‖ ≤ 1)
    (f : complexFibreOpenSmoothLineZeroSubmodule
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    (hcol : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineCoefficient _ f (Sum.inr ()) z = 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 4 * ‖τ.value‖ ∨ ‖z₀‖ = 1 / 4) :
    chartRep _ f (Sum.inr ()) z₀ = 0 := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  set T := (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (Sum.inr ())).target
  have hT : T = τ.neck := NeckTrace.plumbingSpinLineAtlas_neck_target B τ S P e₁ e₂ he₁ he₂ hcharts
  have memT : ∀ z : ℂ, ‖τ.value‖ < ‖z‖ → ‖z‖ < 1 → z ∈ T := fun z h1 h2 => by
    rw [hT]; exact ⟨h1, h2⟩
  have hzero : ∀ z, z ∈ T → z ∉ collarSet τ → chartRep _ f (Sum.inr ()) z = 0 := fun z hz hc => by
    rw [← hcol z hc]
    exact (complexFibreOriginalLineCoefficient_eq_representative _ f _ hz).symm
  have hz₀T : z₀ ∈ T := by
    rcases hz₀ with h | h
    · exact memT z₀ (by rw [h]; linarith) (by rw [h]; linarith)
    · exact memT z₀ (by rw [h]; linarith) (by rw [h]; norm_num)
  have hcont : ContinuousAt (chartRep _ f (Sum.inr ())) z₀ :=
    ((chartRep_contDiffOn _ f (Sum.inr ())).continuousOn.continuousAt
      ((complexFibreLineFrameChart _ _).open_target.mem_nhds hz₀T))
  rcases hz₀ with h | h
  · refine eq_zero_of_tendsto_mul hcont tendsto_inner_seq fun n => ?_
    obtain ⟨b1, b2⟩ := inner_seq_bounds n
    set c := 1 - 1 / ((n : ℝ) + 1) / 2
    have hn : ‖(c : ℂ) * z₀‖ = c * (4 * ‖τ.value‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), h]
    refine hzero _ (memT _ (by rw [hn]; nlinarith) (by rw [hn]; nlinarith)) fun hc => ?_
    have := hc.1
    rw [hn] at this
    nlinarith
  · refine eq_zero_of_tendsto_mul hcont tendsto_outer_seq fun n => ?_
    obtain ⟨b1, b2⟩ := outer_seq_bounds n
    set c := 1 + 1 / ((n : ℝ) + 1)
    have hn : ‖(c : ℂ) * z₀‖ = c * (1 / 4) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), h]
    refine hzero _ (memT _ (by rw [hn]; nlinarith) (by rw [hn]; nlinarith)) fun hc => ?_
    have := hc.2
    rw [hn] at this
    nlinarith

theorem collarShift_exp : Real.exp (collarShift τ) = 4 * ‖τ.value‖ := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  rw [collarShift, Real.exp_log (by positivity)]

theorem collarG_zero_left (hτ : 16 * ‖τ.value‖ ≤ 1)
    (f : complexFibreOpenSmoothLineZeroSubmodule
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    (hcol : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineCoefficient _ f (Sum.inr ()) z = 0) (θ : ℝ) :
    collarG τ (chartRep _ f (Sum.inr ())) 0 θ = 0 := by
  unfold collarG cylFrame
  rw [chartRep_eq_zero_of_boundary B τ S P e₁ e₂ he₁ he₂ hcharts hτ f hcol (Or.inl ?_), mul_zero]
  rw [zero_add, norm_cyl, collarShift_exp]

theorem collarG_zero_right (hτ : 16 * ‖τ.value‖ ≤ 1)
    (f : complexFibreOpenSmoothLineZeroSubmodule
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    (hcol : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineCoefficient _ f (Sum.inr ()) z = 0) (θ : ℝ) :
    collarG τ (chartRep _ f (Sum.inr ())) (collarLength τ) θ = 0 := by
  unfold collarG cylFrame
  rw [chartRep_eq_zero_of_boundary B τ S P e₁ e₂ he₁ he₂ hcharts hτ f hcol (Or.inr ?_), mul_zero]
  rw [collarLength, sub_add_cancel, norm_cyl, Real.exp_log (by norm_num)]

theorem cylinderC1_collarG
    (f : complexFibreOpenSmoothLineZeroSubmodule
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤) :
    CylinderC1 (1 / 2) (Real.log ‖τ.value‖ - collarShift τ) (0 - collarShift τ)
      (collarG τ (chartRep _ f (Sum.inr ()))) (collarGs τ (chartRep _ f (Sum.inr ())))
      (collarGθ τ (chartRep _ f (Sum.inr ()))) :=
  (cylinderC1_neck B τ S P e₁ e₂ he₁ he₂ hcharts f).shift (collarShift τ)

variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

set_option maxHeartbeats 1000000 in
/-- **The NS neck gap, uniformly in `τ`**: for a smooth section supported in the collar of the
neck chart, `(1/16) ‖ι u‖² ≤ q(u, u)` in the AtlasPort closed form of the flat-neck fibre. -/
theorem neck_poincare (hτ : 16 * ‖τ.value‖ ≤ 1)
    (f : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hsupp_dbar : ∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineDbarCoefficient _
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0)
    (hcol_dbar : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineDbarCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z = 0)
    (hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineCoefficient _
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0)
    (hcol : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z = 0) :
    1 / 16 * ‖(atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).ι
        (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f))‖ ^ 2 ≤
      (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).q
        (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f))
        (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f)) := by
  set F := atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ
  set u := Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f)
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have E0 := collar_qt_eq_cylEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ hτ 0 f hsupp_dbar
    hcol_dbar hsupp hcol
  have E1 := collar_qt_eq_cylEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ hτ 1 f hsupp_dbar
    hcol_dbar hsupp hcol
  rw [Krein.ClosedForm.qt_apply, real_inner_self_eq_norm_sq] at E0 E1
  have hshift : collarShift τ ≤ Real.log (1 / 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hL : 0 ≤ collarLength τ := by rw [collarLength]; linarith
  have ha : Real.log ‖τ.value‖ - collarShift τ < 0 := by
    rw [sub_neg, collarShift]; exact Real.log_lt_log ht (by linarith)
  have hb : collarLength τ < 0 - collarShift τ := by
    rw [collarLength]; have : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have key := cylEnergy_poincare
    (cylinderC1_collarG B τ S P e₁ e₂ he₁ he₂ hcharts
      (complexFibreLineEnergySectionEquiv _ _ _ _ f)) hL ha hb
    (collarG_zero_left B τ S P e₁ e₂ he₁ he₂ hcharts hτ _ hcol)
    (collarG_zero_right B τ S P e₁ e₂ he₁ he₂ hcharts hτ _ hcol)
  rw [← E0, ← E1] at key
  linarith

end Fibre

end ArithCoh.Jorgenson.Gluing.UniformGap
