module

public import RequestProject.Jorgenson.Surface.PaperJP1
public import RequestProject.Jorgenson.Degeneration.PlumbingFiniteAtlas

/-!
# The base P¹ for the genus-one (g₀ = 0, one node) plumbing

The fixed base is `P1.ProjLine = OnePoint ℂ` with the charted structure `{chartN, chartS}`
(`chartN = z`, `chartS = 1/z`), which is holomorphic (`P1.transition_mem_complexGroupoid`).

**Marked coordinates.** `BaseCharts` requires the closed unit disk inside both targets and
disjoint sources, which is impossible for the literal pair `z`, `1/z` (the unit disks
`|z| ≤ 1` and `|z| ≥ 1` meet). We therefore use the scaled pair

  `z₁ = 2z` on `|z| < 1`,   `z₂ = 2/z` on `|z| > 1` (including `∞ ↦ 0`),

marked at `0` and `∞`. Codex's gluing then identifies the neck point `z₁` (|τ| < |z₁| < 1)
with `z = z₁/2` (first branch) and with `z = 2z₁/τ` (second branch, `z₂ = 2/z = τ/z₁`); see
`TatePlumbingTorus` for the resulting multiplicative period `q = τ/4`.

Facts proved here:
* `tateBase : BaseCharts ProjLine`, `tateBase_first_mem`, `tateBase_second_mem` (both marked
  charts lie in the maximal holomorphic atlas);
* `tateBase_first_symm`, `tateBase_second_symm_ne`: `z₁⁻¹(w) = w/2`, `z₂⁻¹(w) = 2/w`;
* `mem_tateExterior_iff`: the fixed exterior is exactly the affine annulus `1/8 < |z| < 8`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Degeneration.Conformal

/-! ### The charted structure on P¹ -/

open Classical in
/-- `chartAt p` is `chartS` at `∞` and `chartN` elsewhere. -/
instance projLineChartedSpace : ChartedSpace ℂ ProjLine where
  atlas := Set.range p1Chart
  chartAt p := if p = OnePoint.infty then chartS else chartN
  mem_chart_source p := by
    split_ifs with h
    · rw [mem_chartS_source, h]
      exact OnePoint.infty_ne_coe _
    · exact mem_chartN_source.mpr h
  chart_mem_atlas p := by
    split_ifs
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

instance projLineIsManifold : IsManifold complexModel ∞ ProjLine where
  compatible := by
    rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
    exact transition_mem_complexGroupoid i j

theorem chartAt_finite {p : ProjLine} (hp : p ≠ OnePoint.infty) : chartAt ℂ p = chartN := by
  classical
  change (if p = OnePoint.infty then chartS else chartN) = chartN
  rw [if_neg hp]

theorem chartN_mem_maximalAtlas : chartN ∈ complexGroupoid.maximalAtlas ProjLine :=
  complexGroupoid.subset_maximalAtlas ⟨false, rfl⟩

theorem chartS_mem_maximalAtlas : chartS ∈ complexGroupoid.maximalAtlas ProjLine :=
  complexGroupoid.subset_maximalAtlas ⟨true, rfl⟩

/-! ### Scaled marked charts -/

/-- Multiplication by 2. -/
def scaleTwo : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

theorem scaleTwo_mem : scaleTwo ∈ complexGroupoid :=
  mem_complexGroupoid_of
    ((contDiff_const.mul contDiff_id).contDiffOn)
    ((contDiff_const.mul contDiff_id).contDiffOn)

/-- `c ↦ 2c`, restricted to `|2c| < 2`. -/
def scaledChart (c : OpenPartialHomeomorph ProjLine ℂ) : OpenPartialHomeomorph ProjLine ℂ :=
  (c.trans scaleTwo).trans (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℂ) 2) Metric.isOpen_ball)

theorem scaledChart_apply (c : OpenPartialHomeomorph ProjLine ℂ) (p : ProjLine) :
    scaledChart c p = 2 * c p := rfl

theorem scaledChart_symm_apply (c : OpenPartialHomeomorph ProjLine ℂ) (w : ℂ) :
    (scaledChart c).symm w = c.symm (2⁻¹ * w) := rfl

theorem mem_scaledChart_source {c : OpenPartialHomeomorph ProjLine ℂ} {p : ProjLine} :
    p ∈ (scaledChart c).source ↔ p ∈ c.source ∧ ‖c p‖ < 1 := by
  simp only [scaledChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source,
    scaleTwo, Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
    Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : ‖(2 : ℂ) * c p‖ < 2 := h2
    rw [norm_mul] at this
    norm_num at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    change ‖(2 : ℂ) * c p‖ < 2
    rw [norm_mul]
    norm_num
    exact h2

theorem scaledChart_target {c : OpenPartialHomeomorph ProjLine ℂ} (hc : c.target = univ) :
    (scaledChart c).target = Metric.ball (0 : ℂ) 2 := by
  ext w
  simp [scaledChart, scaleTwo, hc]

theorem scaledChart_mem {c : OpenPartialHomeomorph ProjLine ℂ}
    (hc : c ∈ complexGroupoid.maximalAtlas ProjLine) :
    scaledChart c ∈ complexGroupoid.maximalAtlas ProjLine := by
  have hg : scaleTwo.trans (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℂ) 2) Metric.isOpen_ball) ∈
      complexGroupoid :=
    complexGroupoid.trans scaleTwo_mem (ofSet_mem_contDiffGroupoid _)
  have he : scaledChart c = c.trans (scaleTwo.trans
      (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℂ) 2) Metric.isOpen_ball)) := by
    rw [scaledChart, OpenPartialHomeomorph.trans_assoc]
  rw [he]
  intro e' he'
  obtain ⟨h1, h2⟩ := hc e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact complexGroupoid.trans (complexGroupoid.symm hg) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact complexGroupoid.trans h2 hg

/-- The fixed marked base: `z₁ = 2z` at `0`, `z₂ = 2/z` at `∞`. -/
def tateBase : BaseCharts ProjLine where
  first := scaledChart chartN
  second := scaledChart chartS
  first_disk := by
    rw [scaledChart_target chartN_target]
    exact Metric.closedBall_subset_ball (by norm_num)
  second_disk := by
    rw [scaledChart_target chartS_target]
    exact Metric.closedBall_subset_ball (by norm_num)
  disjoint := by
    rw [Set.disjoint_left]
    intro p h1 h2
    rw [mem_scaledChart_source] at h1 h2
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_both h1.1 h2.1
    rw [chartN_coe] at h1
    rw [chartS_coe hz, norm_inv] at h2
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have := (inv_lt_one₀ hp).mp h2.2
    linarith [h1.2]

theorem tateBase_first_mem : tateBase.first ∈ complexGroupoid.maximalAtlas ProjLine :=
  scaledChart_mem chartN_mem_maximalAtlas

theorem tateBase_second_mem : tateBase.second ∈ complexGroupoid.maximalAtlas ProjLine :=
  scaledChart_mem chartS_mem_maximalAtlas

theorem tateBase_first_apply (p : ProjLine) : tateBase.first p = 2 * chartN p := rfl

theorem tateBase_second_apply (p : ProjLine) : tateBase.second p = 2 * chartS p := rfl

theorem tateBase_first_symm (w : ℂ) : tateBase.first.symm w = ((w / 2 : ℂ) : ProjLine) := by
  change chartN.symm (2⁻¹ * w) = _
  rw [chartN_symm_apply, div_eq_inv_mul]

theorem tateBase_second_symm_zero : tateBase.second.symm 0 = OnePoint.infty := by
  change chartS.symm (2⁻¹ * 0) = _
  rw [mul_zero, chartS_symm_apply, inv_zero]

theorem tateBase_second_symm_ne {w : ℂ} (hw : w ≠ 0) :
    tateBase.second.symm w = ((2 / w : ℂ) : ProjLine) := by
  change chartS.symm (2⁻¹ * w) = _
  rw [chartS_symm_apply_ne (mul_ne_zero (inv_ne_zero two_ne_zero) hw)]
  congr 1
  field_simp

/-! ### The fixed exterior is the annulus `1/8 < |z| < 8` -/

theorem infty_not_mem_exterior : OnePoint.infty ∉ (tateBase.exterior : Set ProjLine) := by
  intro h
  apply h
  right
  exact ⟨0, by simp, tateBase_second_symm_zero⟩

theorem coe_mem_tateExterior_iff (x : ℂ) :
    ((x : ℂ) : ProjLine) ∈ (tateBase.exterior : Set ProjLine) ↔ 1 / 8 < ‖x‖ ∧ ‖x‖ < 8 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hx
      push_neg at hx
      apply h
      left
      refine ⟨2 * x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
        norm_num
        linarith
      · rw [tateBase_first_symm]
        congr 1
        ring
    · by_contra hx
      push_neg at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      apply h
      right
      refine ⟨2 / x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_div]
        norm_num
        rw [div_le_iff₀ (by linarith)]
        linarith
      · rw [tateBase_second_symm_ne (div_ne_zero two_ne_zero hx0)]
        congr 1
        field_simp
  · rintro ⟨h1, h2⟩ (⟨w, hw, heq⟩ | ⟨w, hw, heq⟩)
    · rw [tateBase_first_symm] at heq
      have := OnePoint.coe_injective heq
      have hn : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      rw [← this, norm_div] at h1
      norm_num at h1
      linarith
    · by_cases hw0 : w = 0
      · subst hw0
        rw [tateBase_second_symm_zero] at heq
        exact OnePoint.infty_ne_coe _ heq
      · rw [tateBase_second_symm_ne hw0] at heq
        have := OnePoint.coe_injective heq
        have hn : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        rw [← this, norm_div] at h2
        norm_num at h2
        rw [div_lt_iff₀ hp] at h2
        linarith

theorem exists_coe_of_mem_exterior (x : tateBase.exterior) :
    ∃ z : ℂ, (x : ProjLine) = (z : ProjLine) ∧ 1 / 8 < ‖z‖ ∧ ‖z‖ < 8 := by
  obtain ⟨p, hp⟩ := x
  induction p using OnePoint.rec with
  | infty => exact absurd hp infty_not_mem_exterior
  | coe z => exact ⟨z, rfl, (coe_mem_tateExterior_iff z).mp hp⟩

theorem exterior_ne_infty (x : tateBase.exterior) : (x : ProjLine) ≠ OnePoint.infty := by
  intro h
  exact infty_not_mem_exterior (h ▸ x.2)

/-- The affine coordinate of an exterior point. -/
def extCoord (x : tateBase.exterior) : ℂ := chartN (x : ProjLine)

theorem coe_extCoord (x : tateBase.exterior) : ((extCoord x : ℂ) : ProjLine) = x := by
  obtain ⟨z, hz, -⟩ := exists_coe_of_mem_exterior x
  rw [extCoord, hz, chartN_coe]

theorem extCoord_bounds (x : tateBase.exterior) : 1 / 8 < ‖extCoord x‖ ∧ ‖extCoord x‖ < 8 := by
  obtain ⟨z, hz, h⟩ := exists_coe_of_mem_exterior x
  rw [extCoord, hz, chartN_coe]
  exact h

theorem extCoord_ne_zero (x : tateBase.exterior) : extCoord x ≠ 0 :=
  norm_pos_iff.mp (by linarith [(extCoord_bounds x).1])

theorem extCoord_injective : Function.Injective extCoord := by
  intro x y h
  apply Subtype.ext
  rw [← coe_extCoord x, ← coe_extCoord y, h]

theorem extCoord_continuous : Continuous extCoord := by
  apply chartN.continuousOn.comp_continuous continuous_subtype_val
  intro x
  exact mem_chartN_source.mpr (exterior_ne_infty x)

/-- The fixed finite atlas of the base used by `finitePlumbingAtlas`. -/
theorem p1Atlas_mem (i : p1Atlas.ι) : p1Atlas.chart i ∈ complexGroupoid.maximalAtlas ProjLine := by
  cases i
  · exact chartN_mem_maximalAtlas
  · exact chartS_mem_maximalAtlas

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
