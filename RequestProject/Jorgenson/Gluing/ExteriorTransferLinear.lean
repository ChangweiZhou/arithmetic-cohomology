module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferMap

/-!
# The exterior transfer, part 4: smoothness and the linear transfer `E` (T5/T6)

* `capCoeff₁_contDiffOn`, `capCoeff₂_contDiffOn`: the disk coefficients are smooth on the unit
  disk (the cutoffs vanish near the plumbing hole `|u| ≤ |τ|`);
* `transferFam_smooth`: the transferred chart family is smooth on every chart target (locally it
  is the exterior fibre coefficient, or a holomorphic frame times a disk coefficient);
* **`transferLin K₁ K₂ : FibSec →ₗ[ℝ] CapSec`** and its chart coefficients
  (`coeff_transferLin`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section Smooth

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
  (K₁ K₂ : TransferCutoff τ)

theorem neckCoeff_contDiffOn :
    ContDiffOn ℝ ∞ (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) τ.neck := by
  have h := coeff_contDiffOn f (Sum.inr ())
  have ht : (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ())).target = τ.neck := inr_target B τ S
  rw [ht] at h
  exact h

theorem cutoff_ofReal_contDiff (K : TransferCutoff τ) :
    ContDiff ℝ ∞ (fun u => (K.κ u : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp K.smooth

theorem cutoff_eventually_zero (K : TransferCutoff τ) {u : ℂ} (hu : ‖u‖ ≤ ‖τ.value‖) :
    ∀ᶠ v in 𝓝 u, K.κ v = 0 := by
  have hlt : ‖u‖ < K.a := hu.trans_lt K.ha
  have hopen : IsOpen {v : ℂ | ‖v‖ < K.a} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hlt] with v hv
  exact K.zero v (le_of_lt hv)

theorem capCoeff₁_contDiffOn :
    ContDiffOn ℝ ∞ (capCoeff₁ B S P e₁ e₂ he₁ he₂ hcharts f K₁) (Metric.ball 0 1) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : u ∈ τ.neck
  · exact (cutoff_ofReal_contDiff K₁).contDiffAt.mul
      ((neckCoeff_contDiffOn B S P e₁ e₂ he₁ he₂ hcharts f).contDiffAt
        (τ.neck.isOpen.mem_nhds hn))
  · have hle : ‖u‖ ≤ ‖τ.value‖ := by
      by_contra h
      exact hn ⟨lt_of_not_ge h, by simpa [Metric.mem_ball, dist_zero_right] using hu⟩
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [cutoff_eventually_zero K₁ hle] with v hv
    simp [capCoeff₁, hv]

theorem div_mem_neck {w : ℂ} (h₁ : ‖τ.value‖ < ‖w‖) (h₂ : ‖w‖ < 1) : τ.value / w ∈ τ.neck := by
  have hw : 0 < ‖w‖ := (norm_nonneg _).trans_lt h₁
  change ‖τ.value‖ < ‖τ.value / w‖ ∧ ‖τ.value / w‖ < 1
  rw [norm_div]
  have ht := norm_pos_iff.mpr τ.nonzero
  constructor
  · rw [lt_div_iff₀ hw]; nlinarith
  · rw [div_lt_iff₀ hw]; linarith

theorem capCoeff₂_contDiffOn :
    ContDiffOn ℝ ∞ (capCoeff₂ B S P e₁ e₂ he₁ he₂ hcharts f K₂) (Metric.ball 0 1) := by
  intro w hw
  have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : ‖τ.value‖ < ‖w‖
  · have hw0 : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)
    have hinv : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) w :=
      ((contDiffAt_inv ℂ hw0).restrict_scalars ℝ)
    have hd1 : ContDiffAt ℝ ∞ (fun w : ℂ => neckSpinRoot τ / w) w := by
      simpa [div_eq_mul_inv] using (contDiffAt_const (c := neckSpinRoot τ)).mul hinv
    have hd2 : ContDiffAt ℝ ∞ (fun w : ℂ => τ.value / w) w := by
      simpa [div_eq_mul_inv] using (contDiffAt_const (c := τ.value)).mul hinv
    have hF : ContDiffAt ℝ ∞ (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) (τ.value / w) :=
      (neckCoeff_contDiffOn B S P e₁ e₂ he₁ he₂ hcharts f).contDiffAt
        (τ.neck.isOpen.mem_nhds (div_mem_neck hn hw1))
    exact (cutoff_ofReal_contDiff K₂).contDiffAt.mul (hd1.mul (hF.comp w hd2))
  · have hle : ‖w‖ ≤ ‖τ.value‖ := le_of_not_gt hn
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [cutoff_eventually_zero K₂ hle] with v hv
    simp [capCoeff₂, hv]

/-- Local form of the transfer near a point of the first marked chart. -/
theorem transferFam_contDiffAt_first (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hf : (S.chart c).symm z ∈ B.first.source) (h1 : ‖B.first ((S.chart c).symm z)‖ < 1) :
    ContDiffAt ℝ ∞ (transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c) z := by
  set T := (S.chart c).symm.trans (S.chart e₁) with hTdef
  have hzT : z ∈ T.source := ⟨hz, by rw [he₁]; exact hf⟩
  have hTv : ∀ z', T z' = B.first ((S.chart c).symm z') := fun z' => by
    simp only [hTdef, OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₁]
  have hA := ((spinLineAtlas P).coeff_analytic c e₁ z hzT).contDiffAt.restrict_scalars ℝ
    (n := ∞)
  have hTa := ((spinLineAtlas P).transition_analytic c e₁ z hzT).contDiffAt.restrict_scalars ℝ
    (n := ∞)
  have hC : ContDiffAt ℝ ∞ (capCoeff₁ B S P e₁ e₂ he₁ he₂ hcharts f K₁) (T z) :=
    (capCoeff₁_contDiffOn B S P e₁ e₂ he₁ he₂ hcharts f K₁).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  have hprod := hA.mul (hC.comp z hTa)
  apply hprod.congr_of_eventuallyEq
  have hcT : ContinuousAt T z := T.continuousAt hzT
  have hball : ∀ᶠ z' in 𝓝 z, T z' ∈ Metric.ball (0 : ℂ) 1 :=
    hcT.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  filter_upwards [T.open_source.mem_nhds hzT, hball] with z' hz' hb
  have hf' : (S.chart c).symm z' ∈ B.first.source := by rw [← he₁]; exact hz'.2
  have h1' : ‖B.first ((S.chart c).symm z')‖ < 1 := by
    rw [← hTv]; simpa [Metric.mem_ball, dist_zero_right] using hb
  rw [transferFam_first B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hz'.1 hf' h1', Function.comp_apply, hTv]
  change _ = spinLineCoeff P c e₁ z' * _
  rw [spinLineCoeff_of_mem P c e₁ hz']

theorem transferFam_contDiffAt_second (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hf : (S.chart c).symm z ∈ B.second.source) (h1 : ‖B.second ((S.chart c).symm z)‖ < 1) :
    ContDiffAt ℝ ∞ (transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c) z := by
  set T := (S.chart c).symm.trans (S.chart e₂) with hTdef
  have hzT : z ∈ T.source := ⟨hz, by rw [he₂]; exact hf⟩
  have hTv : ∀ z', T z' = B.second ((S.chart c).symm z') := fun z' => by
    simp only [hTdef, OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₂]
  have hA := ((spinLineAtlas P).coeff_analytic c e₂ z hzT).contDiffAt.restrict_scalars ℝ
    (n := ∞)
  have hTa := ((spinLineAtlas P).transition_analytic c e₂ z hzT).contDiffAt.restrict_scalars ℝ
    (n := ∞)
  have hC : ContDiffAt ℝ ∞ (capCoeff₂ B S P e₁ e₂ he₁ he₂ hcharts f K₂) (T z) :=
    (capCoeff₂_contDiffOn B S P e₁ e₂ he₁ he₂ hcharts f K₂).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  have hprod := hA.mul (hC.comp z hTa)
  apply hprod.congr_of_eventuallyEq
  have hcT : ContinuousAt T z := T.continuousAt hzT
  have hball : ∀ᶠ z' in 𝓝 z, T z' ∈ Metric.ball (0 : ℂ) 1 :=
    hcT.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  filter_upwards [T.open_source.mem_nhds hzT, hball] with z' hz' hb
  have hf' : (S.chart c).symm z' ∈ B.second.source := by rw [← he₂]; exact hz'.2
  have h1' : ‖B.second ((S.chart c).symm z')‖ < 1 := by
    rw [← hTv]; simpa [Metric.mem_ball, dist_zero_right] using hb
  rw [transferFam_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hz'.1 hf' h1', Function.comp_apply, hTv]
  change _ = spinLineCoeff P c e₂ z' * _
  rw [spinLineCoeff_of_mem P c e₂ hz']

theorem transferFam_smooth :
    FamSmooth (spinLineAtlas P) (transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂) := by
  intro c z hz
  have hz' : z ∈ (S.chart c).target := hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : (S.chart c).symm z ∈ (B.exterior : Set X)
  · set V := (differentialChart B τ S (Sum.inl c)).target
    have hzV : z ∈ V := (inl_target_iff B τ S c z).2 ⟨hz', hx⟩
    have hc := (coeff_contDiffOn f (Sum.inl c)).contDiffAt
      ((differentialChart B τ S (Sum.inl c)).open_target.mem_nhds hzV)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(differentialChart B τ S (Sum.inl c)).open_target.mem_nhds hzV] with z' hz''
    exact transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c
      ((inl_target_iff B τ S c z').1 hz'').2
  · rcases not_exterior_cases B hx with ⟨hf, hn⟩ | ⟨hf, hn⟩
    · exact transferFam_contDiffAt_first B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hz' hf
        (by linarith)
    · exact transferFam_contDiffAt_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hz' hf
        (by linarith)

/-! ### Linearity -/

theorem transferFam_add (g : complexFibreOpenSmoothLineZeroSubmodule
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤) (c : S.ι) (z : ℂ) :
    transferFam B S P e₁ e₂ he₁ he₂ hcharts (f + g) K₁ K₂ c z =
      transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c z +
        transferFam B S P e₁ e₂ he₁ he₂ hcharts g K₁ K₂ c z := by
  classical
  unfold transferFam capCoeff₁ capCoeff₂ neckCoeff
  split_ifs <;> simp only [complexFibreOriginalLineCoefficient_add] <;> ring

theorem transferFam_smul (a : ℂ) (c : S.ι) (z : ℂ) :
    transferFam B S P e₁ e₂ he₁ he₂ hcharts (a • f) K₁ K₂ c z =
      a * transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c z := by
  classical
  unfold transferFam capCoeff₁ capCoeff₂ neckCoeff
  split_ifs <;> simp only [complexFibreOriginalLineCoefficient_smul] <;> ring

/-- The complex-linear transfer of smooth sections. -/
def transferSec :
    complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤
      →ₗ[ℂ] complexFibreOpenSmoothLineZeroSubmodule (spinLineAtlas P) ⊤ :=
  mkLinear (fun f => transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂)
    (fun f => transferFam_smooth B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂)
    (fun f => transferFam_descent B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂)
    (fun f g => transferFam_add B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ g)
    (fun a f => transferFam_smul B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ a)

theorem coeff_transferSec (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ f) c z =
      transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c z := by
  unfold transferSec
  exact coeff_mkLinear (𝔛 := spinLineAtlas P) _ _ _ _ _ f c hz

variable (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P)) (L : ℝ)

/-- **The real-linear exterior transfer** `E : FibSec →ₗ[ℝ] CapSec`. -/
def transferLin :
    FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L where
  toFun f := (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ (complexFibreLineEnergySectionEquiv _ _ _ _ f))
  map_add' f g := by
    rw [map_add, map_add, map_add]
  map_smul' r f := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul, map_smul, map_smul]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

theorem equiv_transferLin (f : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :
    complexFibreLineEnergySectionEquiv _ _ _ _
        (transferLin B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ A Pt Pc L f) =
      transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ (complexFibreLineEnergySectionEquiv _ _ _ _ f) :=
  LinearEquiv.apply_symm_apply _ _

end Smooth

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
