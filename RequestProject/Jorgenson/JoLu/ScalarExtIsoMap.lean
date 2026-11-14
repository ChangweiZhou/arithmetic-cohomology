module

public import RequestProject.Jorgenson.JoLu.ScalarCutHdelta
public import RequestProject.Jorgenson.Gluing.ExteriorTransfer
public import RequestProject.Jorgenson.Surface.AtlasScalarPolyakov

/-!
# Scalar exterior isometry, part 2: the scalar transfer and its reverse

The spin transfer `ExteriorTransfer.transferSec` is a chart family obeying the spin descent law.
On the **trivial line** a smooth section is the same as a function on the surface which is smooth
in every chart, so the scalar transfer is defined by a function on the base:

* generic (`IsScalarAtlas`): `secFn f`, the function of a section (`coeff_eq_secFn`), and
  `fnSection φ`, the section of a chart-smooth function (`coeff_fnSection`, `secFn_fnSection`);
* the charts of the scalar plumbing fibre (`metricChart`): `mInl_target_iff`, `mInl_symm`,
  `mInr_symm`, `mEI_eq_neck_first`, `mEI_eq_neck_second`;
* **`transferSec K₁ K₂`**: the base function `x ↦ f(x)` on the metric exterior,
  `κ₁(u) F(u)` (`u = B.first x`) and `κ₂(w) F(τ/w)` (`w = B.second x`) on the two half disks,
  `F` the neck coefficient (no spin frame, no phase);
* **`revSec`**: the fibre function `g` on the metric exterior and
  `λ₁(z) g_{e₁}(z) + λ₂(z) g_{e₂}(τ/z)` on the neck;
* `transfer_rev_eq`: `E (rev g) = g` off the cap disks.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarExtIso

/-! ### Sections of a scalar line atlas are functions -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (h𝔛 : IsScalarAtlas 𝔛)

/-- The function of a smooth section of a scalar line. -/
def secFn (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (p : 𝔐) : ℂ :=
  complexFibreOriginalLineCoefficient 𝔛 f (Classical.choose (complexFibreLineFrameChart_exists_at 𝔛 p))
    (complexFibreLineFrameChart 𝔛 (Classical.choose (complexFibreLineFrameChart_exists_at 𝔛 p)) p)

include h𝔛 in
theorem coeff_eq_secFn (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) {p : 𝔐}
    (hp : p ∈ (complexFibreLineFrameChart 𝔛 i).source) :
    complexFibreOriginalLineCoefficient 𝔛 f i (complexFibreLineFrameChart 𝔛 i p) = secFn f p := by
  set j := Classical.choose (complexFibreLineFrameChart_exists_at 𝔛 p)
  have hj : p ∈ (complexFibreLineFrameChart 𝔛 j).source :=
    Classical.choose_spec (complexFibreLineFrameChart_exists_at 𝔛 p)
  have hz : complexFibreLineFrameChart 𝔛 i p ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source := by
    refine ⟨(complexFibreLineFrameChart 𝔛 i).map_source hp, ?_⟩
    show (complexFibreLineFrameChart 𝔛 i).symm (complexFibreLineFrameChart 𝔛 i p) ∈
      (complexFibreLineFrameChart 𝔛 j).source
    rw [(complexFibreLineFrameChart 𝔛 i).left_inv hp]; exact hj
  rw [complexFibreOriginalLineCoefficient_transition 𝔛 f i j hz]
  have h1 : complexFibreLineFrameCoefficient 𝔛 i j (complexFibreLineFrameChart 𝔛 i p) = 1 :=
    h𝔛 i j _ hz
  rw [h1, one_mul]
  change complexFibreOriginalLineCoefficient 𝔛 f j (complexFibreLineFrameChart 𝔛 j
    ((complexFibreLineFrameChart 𝔛 i).symm (complexFibreLineFrameChart 𝔛 i p))) = _
  rw [(complexFibreLineFrameChart 𝔛 i).left_inv hp]
  rfl

include h𝔛 in
theorem coeff_eq_secFn' (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 f i z =
      secFn f ((complexFibreLineFrameChart 𝔛 i).symm z) := by
  have h := coeff_eq_secFn h𝔛 f i ((complexFibreLineFrameChart 𝔛 i).map_target hz)
  rwa [(complexFibreLineFrameChart 𝔛 i).right_inv hz] at h

include h𝔛 in
theorem secFn_add (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (p : 𝔐) :
    secFn (f + g) p = secFn f p + secFn g p := by
  unfold secFn
  rw [complexFibreOriginalLineCoefficient_add]

include h𝔛 in
theorem secFn_smul (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (p : 𝔐) :
    secFn (a • f) p = a * secFn f p := by
  unfold secFn
  rw [complexFibreOriginalLineCoefficient_smul]

/-- Smoothness of a function in every chart. -/
def FnSmooth (φ : 𝔐 → ℂ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun z => φ ((complexFibreLineFrameChart 𝔛 i).symm z))
    (complexFibreLineFrameChart 𝔛 i).target

include h𝔛 in
theorem fn_descent (φ : 𝔐 → ℂ) :
    FamDescent 𝔛 (fun i z => φ ((complexFibreLineFrameChart 𝔛 i).symm z)) := by
  intro i j z hz
  have h1 : complexFibreLineFrameCoefficient 𝔛 i j z = 1 := h𝔛 i j z hz
  rw [h1, one_mul]
  show φ ((complexFibreLineFrameChart 𝔛 i).symm z) = φ ((complexFibreLineFrameChart 𝔛 j).symm
    (complexFibreLineFrameChart 𝔛 j ((complexFibreLineFrameChart 𝔛 i).symm z)))
  have hz2 : (complexFibreLineFrameChart 𝔛 i).symm z ∈ (complexFibreLineFrameChart 𝔛 j).source :=
    hz.2
  rw [(complexFibreLineFrameChart 𝔛 j).left_inv hz2]

/-- **The section of a chart-smooth function.** -/
def fnSection (φ : 𝔐 → ℂ) (hs : FnSmooth (𝔛 := 𝔛) φ) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  mkSection _ hs (fn_descent h𝔛 φ)

theorem coeff_fnSection (φ : 𝔐 → ℂ) (hs : FnSmooth (𝔛 := 𝔛) φ) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 (fnSection h𝔛 φ hs) i z =
      φ ((complexFibreLineFrameChart 𝔛 i).symm z) :=
  coeff_mkSection _ _ _ i hz

theorem secFn_fnSection (φ : 𝔐 → ℂ) (hs : FnSmooth (𝔛 := 𝔛) φ) (p : 𝔐) :
    secFn (fnSection h𝔛 φ hs) p = φ p := by
  set j := Classical.choose (complexFibreLineFrameChart_exists_at 𝔛 p)
  have hj : p ∈ (complexFibreLineFrameChart 𝔛 j).source :=
    Classical.choose_spec (complexFibreLineFrameChart_exists_at 𝔛 p)
  unfold secFn
  rw [coeff_fnSection h𝔛 φ hs _ ((complexFibreLineFrameChart 𝔛 j).map_source hj),
    (complexFibreLineFrameChart 𝔛 j).left_inv hj]

variable {𝔐' : Type} [TopologicalSpace 𝔐'] [CompactSpace 𝔐'] [T2Space 𝔐'] {𝔜 : LineAtlas 𝔐'}

/-- **A complex-linear map of smooth sections from a linear family of chart-smooth functions.** -/
def fnLinear (Φ : complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ → 𝔐 → ℂ)
    (hs : ∀ f, FnSmooth (𝔛 := 𝔛) (Φ f)) (hadd : ∀ f g p, Φ (f + g) p = Φ f p + Φ g p)
    (hsmul : ∀ (a : ℂ) f p, Φ (a • f) p = a * Φ f p) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  mkLinear (fun f i z => Φ f ((complexFibreLineFrameChart 𝔛 i).symm z)) hs
    (fun f => fn_descent h𝔛 (Φ f)) (fun f g _ _ => hadd f g _) (fun a f _ _ => hsmul a f _)

theorem coeff_fnLinear (Φ : complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ → 𝔐 → ℂ)
    (hs : ∀ f, FnSmooth (𝔛 := 𝔛) (Φ f)) (hadd : ∀ f g p, Φ (f + g) p = Φ f p + Φ g p)
    (hsmul : ∀ (a : ℂ) f p, Φ (a • f) p = a * Φ f p) (f) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 (fnLinear h𝔛 Φ hs hadd hsmul f) i z =
      Φ f ((complexFibreLineFrameChart 𝔛 i).symm z) :=
  coeff_mkLinear _ _ _ _ _ f i hz

theorem secFn_fnLinear (Φ : complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ → 𝔐 → ℂ)
    (hs : ∀ f, FnSmooth (𝔛 := 𝔛) (Φ f)) (hadd : ∀ f g p, Φ (f + g) p = Φ f p + Φ g p)
    (hsmul : ∀ (a : ℂ) f p, Φ (a • f) p = a * Φ f p) (f) (p : 𝔐) :
    secFn (fnLinear h𝔛 Φ hs hadd hsmul f) p = Φ f p :=
  secFn_fnSection h𝔛 (Φ f) (hs f) p

end Generic

/-! ### The charts of the scalar plumbing fibre -/

section Charts

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

theorem plumbing_isScalar : IsScalarAtlas (plumbingLineAtlas B τ S hcharts hfirst hsecond A) := by
  unfold plumbingLineAtlas; exact scalarLineAtlas_isScalar _ _ _

theorem base_isScalar : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
  unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _

theorem fibChart_inl (c : S.ι) :
    complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inl c) =
      ((S.chart c).subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
        (metricExterior_openEmbedding B τ) := rfl

theorem fibChart_inr :
    complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ()) =
      (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
        (neck_openEmbedding B τ) := rfl

theorem baseChart (c : S.ι) :
    complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) c = S.chart c := rfl

theorem mInl_target_iff (c : S.ι) (z : ℂ) :
    z ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inl c)).target ↔ z ∈ metricExteriorCoords B S c := by
  rw [fibChart_inl, OpenPartialHomeomorph.lift_openEmbedding_target,
    OpenPartialHomeomorph.subtypeRestr_def]
  simp only [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

theorem mInl_symm (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inl c)).symm z = metricExteriorInclusion B τ ⟨(S.chart c).symm z, hz.2⟩ := by
  have ht : z ∈ ((S.chart c).subtypeRestr B.metricExterior_nonempty).target := by
    have := (S.chart c).map_subtype_source B.metricExterior_nonempty
      (x := ⟨(S.chart c).symm z, hz.2⟩) ((S.chart c).map_target hz.1)
    simpa [(S.chart c).right_inv hz.1] using this
  rw [fibChart_inl]
  change metricExteriorInclusion B τ (((S.chart c).subtypeRestr B.metricExterior_nonempty).symm z) = _
  have h := (S.chart c).subtypeRestr_symm_apply B.metricExterior_nonempty ht
  simp only [Function.comp_apply] at h
  congr 1
  exact Subtype.ext h

theorem mInl_apply (c : S.ι) (x : B.metricExterior) :
    complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inl c)
      (metricExteriorInclusion B τ x) = S.chart c x :=
  ZetaZeroGenus.metricChart_inl_apply B τ ⟨S.chart c, hcharts c⟩ x

theorem mInl_source_iff (c : S.ι) (x : B.metricExterior) :
    metricExteriorInclusion B τ x ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inl c)).source ↔
      (x : X) ∈ (S.chart c).source := by
  rw [fibChart_inl, OpenPartialHomeomorph.lift_openEmbedding_source,
    (metricExterior_openEmbedding B τ).injective.mem_set_image,
    OpenPartialHomeomorph.subtypeRestr_source]
  exact Iff.rfl

theorem mInr_target :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).target = τ.neck :=
  NeckTrace.plumbingLineAtlas_neck_target B τ S hcharts hfirst hsecond A

theorem mInr_symm {z : ℂ} (hz : z ∈ τ.neck) :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).symm z = neckInclusion B τ ⟨z, hz⟩ := by
  rw [fibChart_inr]
  change neckInclusion B τ ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm z) = _
  congr 1
  apply Subtype.ext
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv (by simpa using hz)

theorem mInr_apply (z : τ.neck) :
    complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())
      (neckInclusion B τ z) = (z : ℂ) := by
  rw [fibChart_inr, OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem mInr_source (z : τ.neck) :
    neckInclusion B τ z ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).source := by
  rw [fibChart_inr, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨z, by simp, rfl⟩

theorem mEI_eq (x : B.metricExterior) :
    metricExteriorInclusion B τ x = exteriorInclusion B τ (metricExteriorToExterior B x) := rfl

/-- First end gluing on the metric exterior. -/
theorem mEI_eq_neck_first (x : B.metricExterior) (hx : (x : X) ∈ B.first.source)
    (h1 : ‖B.first x‖ < 1) :
    metricExteriorInclusion B τ x = neckInclusion B τ
      ⟨B.first x, first_mem_neck B τ (metricExteriorToExterior B x) hx h1⟩ :=
  ext_eq_neck_first B τ (metricExteriorToExterior B x) hx h1

/-- Second end gluing on the metric exterior. -/
theorem mEI_eq_neck_second (x : B.metricExterior) (hx : (x : X) ∈ B.second.source)
    (h1 : ‖B.second x‖ < 1) :
    metricExteriorInclusion B τ x = neckInclusion B τ
      ⟨τ.value / B.second x, second_mem_neck B τ (metricExteriorToExterior B x) hx h1⟩ :=
  ext_eq_neck_second B τ (metricExteriorToExterior B x) hx h1

theorem mEI_neck_iff (z : τ.neck) (x : B.metricExterior) :
    metricExteriorInclusion B τ x = neckInclusion B τ z ↔
      (x : X) = B.first.symm (z : ℂ) ∨ (x : X) = B.second.symm (τ.value / (z : ℂ)) :=
  neck_eq_ext_iff B τ z (metricExteriorToExterior B x)

theorem not_metricExterior_cases {x : X} (hx : x ∉ (B.metricExterior : Set X)) :
    (x ∈ B.first.source ∧ ‖B.first x‖ ≤ 1 / 2) ∨ (x ∈ B.second.source ∧ ‖B.second x‖ ≤ 1 / 2) := by
  have h : x ∈ halfDeletedDisk B.first ∪ halfDeletedDisk B.second := by
    by_contra h'; exact hx h'
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · left
    have hut := half_disk_subset B.first_disk hu
    refine ⟨B.first.map_target hut, ?_⟩
    rw [B.first.right_inv hut]; simpa [Metric.mem_closedBall, dist_zero_right] using hu
  · right
    have hut := half_disk_subset B.second_disk hu
    refine ⟨B.second.map_target hut, ?_⟩
    rw [B.second.right_inv hut]; simpa [Metric.mem_closedBall, dist_zero_right] using hu

end Charts

/-! ### The transfer -/

section Transfer

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- Smooth sections of the scalar plumbing line. -/
abbrev FSec := complexFibreOpenSmoothLineZeroSubmodule (plumbingLineAtlas B τ S hcharts hfirst hsecond A) ⊤

/-- Smooth sections of the scalar base line. -/
abbrev CSec := complexFibreOpenSmoothLineZeroSubmodule (CitedInputs.baseLineAtlas S hcharts A) ⊤

variable (f : FSec B S hcharts hfirst hsecond A (τ := τ)) (K₁ K₂ : TransferCutoff τ)

/-- The neck coefficient of a scalar fibre section. -/
abbrev nC (z : ℂ) : ℂ :=
  complexFibreOriginalLineCoefficient (plumbingLineAtlas B τ S hcharts hfirst hsecond A) f
    (Sum.inr ()) z

theorem nC_eq_secFn {z : ℂ} (hz : z ∈ τ.neck) :
    nC B S hcharts hfirst hsecond A f z = secFn f (neckInclusion B τ ⟨z, hz⟩) := by
  have h := coeff_eq_secFn (plumbing_isScalar B τ S hcharts hfirst hsecond A) f (Sum.inr ())
    (mInr_source B τ S hcharts hfirst hsecond A ⟨z, hz⟩)
  rwa [mInr_apply] at h

theorem nC_contDiffOn : ContDiffOn ℝ ∞ (nC B S hcharts hfirst hsecond A f) τ.neck := by
  have h := coeff_contDiffOn f (Sum.inr ())
  rwa [mInr_target] at h

/-- The first-disk function `κ₁(u) F(u)`. -/
def sC₁ (u : ℂ) : ℂ := (K₁.κ u : ℂ) * nC B S hcharts hfirst hsecond A f u

/-- The second-disk function `κ₂(w) F(τ/w)`. -/
def sC₂ (w : ℂ) : ℂ := (K₂.κ w : ℂ) * nC B S hcharts hfirst hsecond A f (τ.value / w)

theorem sC₁_contDiffOn : ContDiffOn ℝ ∞ (sC₁ B S hcharts hfirst hsecond A f K₁) (Metric.ball 0 1) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : u ∈ τ.neck
  · exact (cutoff_ofReal_contDiff K₁).contDiffAt.mul
      ((nC_contDiffOn B S hcharts hfirst hsecond A f).contDiffAt (τ.neck.isOpen.mem_nhds hn))
  · have hle : ‖u‖ ≤ ‖τ.value‖ := by
      by_contra h
      exact hn ⟨lt_of_not_ge h, by simpa [Metric.mem_ball, dist_zero_right] using hu⟩
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [cutoff_eventually_zero K₁ hle] with v hv
    simp [sC₁, hv]

theorem sC₂_contDiffOn : ContDiffOn ℝ ∞ (sC₂ B S hcharts hfirst hsecond A f K₂) (Metric.ball 0 1) := by
  intro w hw
  have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : ‖τ.value‖ < ‖w‖
  · have hw0 : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)
    have hinv : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) w :=
      ((contDiffAt_inv ℂ hw0).restrict_scalars ℝ)
    have hd2 : ContDiffAt ℝ ∞ (fun w : ℂ => τ.value / w) w := by
      simpa [div_eq_mul_inv] using (contDiffAt_const (c := τ.value)).mul hinv
    have hF : ContDiffAt ℝ ∞ (nC B S hcharts hfirst hsecond A f) (τ.value / w) :=
      (nC_contDiffOn B S hcharts hfirst hsecond A f).contDiffAt
        (τ.neck.isOpen.mem_nhds (div_mem_neck hn hw1))
    exact (cutoff_ofReal_contDiff K₂).contDiffAt.mul (hF.comp w hd2)
  · have hle : ‖w‖ ≤ ‖τ.value‖ := le_of_not_gt hn
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [cutoff_eventually_zero K₂ hle] with v hv
    simp [sC₂, hv]

/-- **The transferred base function.** -/
def tFn (x : X) : ℂ := by
  classical
  exact if hx : x ∈ (B.metricExterior : Set X) then
      secFn f (metricExteriorInclusion B τ ⟨x, hx⟩)
    else if x ∈ B.first.source then sC₁ B S hcharts hfirst hsecond A f K₁ (B.first x)
    else sC₂ B S hcharts hfirst hsecond A f K₂ (B.second x)

theorem tFn_ext {x : X} (hx : x ∈ (B.metricExterior : Set X)) :
    tFn B S hcharts hfirst hsecond A f K₁ K₂ x =
      secFn f (metricExteriorInclusion B τ ⟨x, hx⟩) := by
  classical
  unfold tFn; rw [dif_pos hx]

theorem tFn_first {x : X} (hf : x ∈ B.first.source) (h1 : ‖B.first x‖ < 1) :
    tFn B S hcharts hfirst hsecond A f K₁ K₂ x = sC₁ B S hcharts hfirst hsecond A f K₁ (B.first x) := by
  classical
  by_cases hx : x ∈ (B.metricExterior : Set X)
  · have hn := ArithCoh.Jorgenson.Degeneration.Plumbing.metricExterior_first_norm B ⟨x, hx⟩ hf
    have hκ : K₁.κ (B.first x) = 1 := K₁.one _ (by simp only at hn; linarith)
    rw [tFn_ext B S hcharts hfirst hsecond A f K₁ K₂ hx,
      mEI_eq_neck_first B τ ⟨x, hx⟩ hf h1, ← nC_eq_secFn, sC₁, hκ]
    simp
  · unfold tFn; rw [dif_neg hx, if_pos hf]

theorem tFn_second {x : X} (hf : x ∈ B.second.source) (h1 : ‖B.second x‖ < 1) :
    tFn B S hcharts hfirst hsecond A f K₁ K₂ x =
      sC₂ B S hcharts hfirst hsecond A f K₂ (B.second x) := by
  classical
  by_cases hx : x ∈ (B.metricExterior : Set X)
  · have hn := ArithCoh.Jorgenson.Degeneration.Plumbing.metricExterior_second_norm B ⟨x, hx⟩ hf
    have hκ : K₂.κ (B.second x) = 1 := K₂.one _ (by simp only at hn; linarith)
    rw [tFn_ext B S hcharts hfirst hsecond A f K₁ K₂ hx,
      mEI_eq_neck_second B τ ⟨x, hx⟩ hf h1, ← nC_eq_secFn, sC₂, hκ]
    simp
  · have hn : x ∉ B.first.source := fun h => Set.disjoint_left.mp B.disjoint h hf
    unfold tFn; rw [dif_neg hx, if_neg hn]

/-- The transferred function in a base chart near a metric-exterior point is the fibre
coefficient in the corresponding exterior chart. -/
theorem tFn_chart_ext (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    tFn B S hcharts hfirst hsecond A f K₁ K₂ ((S.chart c).symm z) =
      complexFibreOriginalLineCoefficient (plumbingLineAtlas B τ S hcharts hfirst hsecond A) f
        (Sum.inl c) z := by
  rw [tFn_ext B S hcharts hfirst hsecond A f K₁ K₂ hz.2,
    coeff_eq_secFn' (plumbing_isScalar B τ S hcharts hfirst hsecond A) f (Sum.inl c)
      ((mInl_target_iff B τ S hcharts hfirst hsecond A c z).2 hz),
    mInl_symm B τ S hcharts hfirst hsecond A c hz]

include he₁ in
theorem tFn_contDiffAt_first (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hf : (S.chart c).symm z ∈ B.first.source) (h1 : ‖B.first ((S.chart c).symm z)‖ < 1) :
    ContDiffAt ℝ ∞ (fun z => tFn B S hcharts hfirst hsecond A f K₁ K₂ ((S.chart c).symm z)) z := by
  set T := (S.chart c).symm.trans (S.chart e₁) with hTdef
  have hzT : z ∈ T.source := ⟨hz, by rw [he₁]; exact hf⟩
  have hTv : ∀ z', T z' = B.first ((S.chart c).symm z') := fun z' => by
    simp only [hTdef, OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₁]
  have hTa := ((CitedInputs.baseLineAtlas S hcharts A).transition_analytic c e₁ z hzT).contDiffAt.restrict_scalars ℝ
    (n := ∞)
  have hC : ContDiffAt ℝ ∞ (sC₁ B S hcharts hfirst hsecond A f K₁) (T z) :=
    (sC₁_contDiffOn B S hcharts hfirst hsecond A f K₁).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  have hprod := hC.comp z hTa
  apply hprod.congr_of_eventuallyEq
  have hcT : ContinuousAt T z := T.continuousAt hzT
  have hball : ∀ᶠ z' in 𝓝 z, T z' ∈ Metric.ball (0 : ℂ) 1 :=
    hcT.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  filter_upwards [T.open_source.mem_nhds hzT, hball] with z' hz' hb
  have hf' : (S.chart c).symm z' ∈ B.first.source := by rw [← he₁]; exact hz'.2
  have h1' : ‖B.first ((S.chart c).symm z')‖ < 1 := by
    rw [← hTv]; simpa [Metric.mem_ball, dist_zero_right] using hb
  rw [tFn_first B S hcharts hfirst hsecond A f K₁ K₂ hf' h1', Function.comp_apply, hTv]

include he₂ in
theorem tFn_contDiffAt_second (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hf : (S.chart c).symm z ∈ B.second.source) (h1 : ‖B.second ((S.chart c).symm z)‖ < 1) :
    ContDiffAt ℝ ∞ (fun z => tFn B S hcharts hfirst hsecond A f K₁ K₂ ((S.chart c).symm z)) z := by
  set T := (S.chart c).symm.trans (S.chart e₂) with hTdef
  have hzT : z ∈ T.source := ⟨hz, by rw [he₂]; exact hf⟩
  have hTv : ∀ z', T z' = B.second ((S.chart c).symm z') := fun z' => by
    simp only [hTdef, OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₂]
  have hTa := ((CitedInputs.baseLineAtlas S hcharts A).transition_analytic c e₂ z hzT).contDiffAt.restrict_scalars ℝ
    (n := ∞)
  have hC : ContDiffAt ℝ ∞ (sC₂ B S hcharts hfirst hsecond A f K₂) (T z) :=
    (sC₂_contDiffOn B S hcharts hfirst hsecond A f K₂).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  have hprod := hC.comp z hTa
  apply hprod.congr_of_eventuallyEq
  have hcT : ContinuousAt T z := T.continuousAt hzT
  have hball : ∀ᶠ z' in 𝓝 z, T z' ∈ Metric.ball (0 : ℂ) 1 :=
    hcT.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [hTv]; simpa [Metric.mem_ball, dist_zero_right] using h1))
  filter_upwards [T.open_source.mem_nhds hzT, hball] with z' hz' hb
  have hf' : (S.chart c).symm z' ∈ B.second.source := by rw [← he₂]; exact hz'.2
  have h1' : ‖B.second ((S.chart c).symm z')‖ < 1 := by
    rw [← hTv]; simpa [Metric.mem_ball, dist_zero_right] using hb
  rw [tFn_second B S hcharts hfirst hsecond A f K₁ K₂ hf' h1', Function.comp_apply, hTv]

include he₁ he₂ in
theorem tFn_smooth :
    FnSmooth (𝔛 := CitedInputs.baseLineAtlas S hcharts A)
      (tFn B S hcharts hfirst hsecond A f K₁ K₂) := by
  intro c z hz
  have hz' : z ∈ (S.chart c).target := hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : (S.chart c).symm z ∈ (B.metricExterior : Set X)
  · have hzV : z ∈ metricExteriorCoords B S c := ⟨hz', hx⟩
    have hV := ZetaZeroGenus.metricExteriorCoords_isOpen B S c
    have hzt : z ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inl c)).target := (mInl_target_iff B τ S hcharts hfirst hsecond A c z).2 hzV
    have hc := (coeff_contDiffOn f (Sum.inl c)).contDiffAt
      ((complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inl c)).open_target.mem_nhds hzt)
    apply hc.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hzV] with z' hz''
    exact tFn_chart_ext B S hcharts hfirst hsecond A f K₁ K₂ c hz''
  · rcases not_metricExterior_cases B hx with ⟨hf, hn⟩ | ⟨hf, hn⟩
    · exact tFn_contDiffAt_first B S hcharts hfirst hsecond A e₁ he₁ f K₁ K₂ c hz' hf
        (by linarith)
    · exact tFn_contDiffAt_second B S hcharts hfirst hsecond A e₂ he₂ f K₁ K₂ c hz' hf
        (by linarith)

theorem tFn_add (g : FSec B S hcharts hfirst hsecond A (τ := τ)) (x : X) :
    tFn B S hcharts hfirst hsecond A (f + g) K₁ K₂ x =
      tFn B S hcharts hfirst hsecond A f K₁ K₂ x + tFn B S hcharts hfirst hsecond A g K₁ K₂ x := by
  classical
  unfold tFn sC₁ sC₂ nC
  split_ifs <;>
    simp only [secFn_add (plumbing_isScalar B τ S hcharts hfirst hsecond A),
      complexFibreOriginalLineCoefficient_add] <;> ring

theorem tFn_smul (a : ℂ) (x : X) :
    tFn B S hcharts hfirst hsecond A (a • f) K₁ K₂ x =
      a * tFn B S hcharts hfirst hsecond A f K₁ K₂ x := by
  classical
  unfold tFn sC₁ sC₂ nC
  split_ifs <;>
    simp only [secFn_smul (plumbing_isScalar B τ S hcharts hfirst hsecond A),
      complexFibreOriginalLineCoefficient_smul] <;> ring

/-- **The scalar transfer of smooth sections.** -/
def tSec : FSec B S hcharts hfirst hsecond A (τ := τ) →ₗ[ℂ] CSec S hcharts A :=
  fnLinear (base_isScalar S hcharts A) (fun f => tFn B S hcharts hfirst hsecond A f K₁ K₂)
    (fun f => tFn_smooth B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ K₂)
    (fun f g x => tFn_add B S hcharts hfirst hsecond A f K₁ K₂ g x)
    (fun a f x => tFn_smul B S hcharts hfirst hsecond A f K₁ K₂ a x)

theorem coeff_tSec (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target) :
    complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) c z =
      tFn B S hcharts hfirst hsecond A f K₁ K₂ ((S.chart c).symm z) :=
  coeff_fnLinear (base_isScalar S hcharts A) _ _ _ _ f c hz

theorem secFn_tSec (x : X) :
    secFn (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) x =
      tFn B S hcharts hfirst hsecond A f K₁ K₂ x :=
  secFn_fnLinear (base_isScalar S hcharts A) _ _ _ _ f x

include he₁ in
theorem first_target {u : ℂ} (hu : ‖u‖ < 1) : u ∈ (S.chart e₁).target := by
  rw [he₁]; exact B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.le)

include he₂ in
theorem second_target {w : ℂ} (hw : ‖w‖ < 1) : w ∈ (S.chart e₂).target := by
  rw [he₂]; exact B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw.le)

theorem coeff_tSec_first {u : ℂ} (hu : ‖u‖ < 1) :
    complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) e₁ u =
      sC₁ B S hcharts hfirst hsecond A f K₁ u := by
  have ht := first_target B S e₁ he₁ hu
  have hx1 : B.first ((S.chart e₁).symm u) = u := by
    rw [← he₁]; exact (S.chart e₁).right_inv ht
  have hf : (S.chart e₁).symm u ∈ B.first.source := by
    rw [← he₁]; exact (S.chart e₁).map_target ht
  rw [coeff_tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ K₂ e₁ ht,
    tFn_first B S hcharts hfirst hsecond A f K₁ K₂ hf (by rw [hx1]; exact hu), hx1]

theorem coeff_tSec_second {w : ℂ} (hw : ‖w‖ < 1) :
    complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) e₂ w =
      sC₂ B S hcharts hfirst hsecond A f K₂ w := by
  have ht := second_target B S e₂ he₂ hw
  have hx1 : B.second ((S.chart e₂).symm w) = w := by
    rw [← he₂]; exact (S.chart e₂).right_inv ht
  have hf : (S.chart e₂).symm w ∈ B.second.source := by
    rw [← he₂]; exact (S.chart e₂).map_target ht
  rw [coeff_tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ K₂ e₂ ht,
    tFn_second B S hcharts hfirst hsecond A f K₁ K₂ hf (by rw [hx1]; exact hw), hx1]

end Transfer

/-! ### The reverse transfer -/

section Reverse

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (g : CSec S hcharts A)

/-- The base coefficient. -/
abbrev bC (c : S.ι) (z : ℂ) : ℂ :=
  complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A) g c z

theorem bC_eq_secFn (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target) :
    bC S hcharts A g c z = secFn g ((S.chart c).symm z) :=
  coeff_eq_secFn' (base_isScalar S hcharts A) g c hz

/-- The reverse neck function `λ₁(z) g_{e₁}(z) + λ₂(z) g_{e₂}(τ/z)`. -/
def rN (ρ₁ ρ₂ : ℝ) (z : ℂ) : ℂ :=
  (revCut ρ₁ ρ₂ z : ℂ) * bC S hcharts A g e₁ z +
    ((1 - revCut ρ₁ ρ₂ z : ℝ) : ℂ) * bC S hcharts A g e₂ (τ.value / z)

include he₁ he₂ h₁ h₁₂ h₂ in
/-- **Consistency of the reverse neck function with `g` on the metric exterior.** -/
theorem rN_eq_secFn (z : τ.neck) (x : B.metricExterior)
    (hx : metricExteriorInclusion B τ x = neckInclusion B τ z) :
    rN S hcharts A e₁ e₂ g ρ₁ ρ₂ (τ := τ) z = secFn g (x : X) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂ (τ := τ)
  have hzt : (z : ℂ) ∈ B.first.target :=
    B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
  have hw1 := inverse_coordinate_lt_one τ z
  have hwt : τ.value / (z : ℂ) ∈ B.second.target :=
    B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
  rcases (mEI_neck_iff B τ z x).1 hx with hb | hb
  · have hs : (x : X) ∈ B.first.source := by rw [hb]; exact B.first.map_target hzt
    have hn := ArithCoh.Jorgenson.Degeneration.Plumbing.metricExterior_first_norm B x hs
    rw [hb, B.first.right_inv hzt] at hn
    rw [rN, revCut_one h₁ h₁₂ h₂ (by linarith), sub_self, bC_eq_secFn S hcharts A g e₁
      (by rw [he₁]; exact hzt), he₁, ← hb]
    simp
  · have hs : (x : X) ∈ B.second.source := by rw [hb]; exact B.second.map_target hwt
    have hn := ArithCoh.Jorgenson.Degeneration.Plumbing.metricExterior_second_norm B x hs
    rw [hb, B.second.right_inv hwt] at hn
    have hz0 : (z : ℂ) ≠ 0 := neck_ne_zero τ z
    have hzpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz0
    have hsmall : ‖(z : ℂ)‖ ≤ revM₁ ρ₁ ρ₂ := by
      rw [norm_div, lt_div_iff₀ hzpos] at hn
      nlinarith
    rw [rN, revCut_zero h₁ h₁₂ h₂ hsmall, bC_eq_secFn S hcharts A g e₂
      (by rw [he₂]; exact hwt), he₂, ← hb]
    simp

/-- **The reverse fibre function.** -/
def rFn (p : Fiber B τ) : ℂ := by
  classical
  exact if h : ∃ x : B.metricExterior, metricExteriorInclusion B τ x = p then
      secFn g ((Classical.choose h : B.metricExterior) : X)
    else rN S hcharts A e₁ e₂ g ρ₁ ρ₂ (τ := τ)
      (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inr ()) p)

theorem rFn_ext (x : B.metricExterior) :
    rFn B S hcharts hfirst hsecond A e₁ e₂ g (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (metricExteriorInclusion B τ x) = secFn g (x : X) := by
  classical
  have h : ∃ y : B.metricExterior, metricExteriorInclusion B τ y = metricExteriorInclusion B τ x :=
    ⟨x, rfl⟩
  unfold rFn
  rw [dif_pos h, show Classical.choose h = x from
    (metricExterior_openEmbedding B τ).injective (Classical.choose_spec h)]

include he₁ he₂ h₁ h₁₂ h₂ in
theorem rFn_neck (z : τ.neck) :
    rFn B S hcharts hfirst hsecond A e₁ e₂ g (ρ₁ := ρ₁) (ρ₂ := ρ₂) (neckInclusion B τ z) =
      rN S hcharts A e₁ e₂ g ρ₁ ρ₂ (τ := τ) z := by
  classical
  by_cases h : ∃ x : B.metricExterior, metricExteriorInclusion B τ x = neckInclusion B τ z
  · obtain ⟨x, hx⟩ := h
    rw [← hx, rFn_ext, rN_eq_secFn B S hcharts A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g z x hx]
  · unfold rFn
    rw [dif_neg h, mInr_apply]

include he₁ he₂ in
theorem rN_contDiffOn : ContDiffOn ℝ ∞ (rN S hcharts A e₁ e₂ g ρ₁ ρ₂ (τ := τ)) τ.neck := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hz0 : z ≠ 0 := neck_ne_zero τ ⟨z, hz⟩
  have hb1 : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz.2
  have h1 : ContDiffAt ℝ ∞ (bC S hcharts A g e₁) z :=
    (coeff_contDiffOn g e₁).contDiffAt ((S.chart e₁).open_target.mem_nhds
      (ball_sub_first_target B S e₁ he₁ hb1))
  have hw : τ.value / z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using inverse_coordinate_lt_one τ ⟨z, hz⟩
  have h2 : ContDiffAt ℝ ∞ (bC S hcharts A g e₂) (τ.value / z) :=
    (coeff_contDiffOn g e₂).contDiffAt ((S.chart e₂).open_target.mem_nhds
      (ball_sub_second_target B S e₂ he₂ hw))
  have hinv : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) z := (contDiffAt_inv ℂ hz0).restrict_scalars ℝ
  have hd : ContDiffAt ℝ ∞ (fun w : ℂ => τ.value / w) z := by
    simpa [div_eq_mul_inv] using (contDiffAt_const (c := τ.value)).mul hinv
  have hc : ContDiff ℝ ∞ (fun w : ℂ => (revCut ρ₁ ρ₂ w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (radialCut_contDiff _ _)
  have hc2 : ContDiff ℝ ∞ (fun w : ℂ => ((1 - revCut ρ₁ ρ₂ w : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (radialCut_contDiff _ _))
  exact (hc.contDiffAt.mul h1).add (hc2.contDiffAt.mul (h2.comp z hd))

include he₁ he₂ h₁ h₁₂ h₂ in
theorem rFn_smooth :
    FnSmooth (𝔛 := plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (rFn B S hcharts hfirst hsecond A e₁ e₂ g (ρ₁ := ρ₁) (ρ₂ := ρ₂)) := by
  rintro (c | u)
  · intro z hz
    have hzV := (mInl_target_iff B τ S hcharts hfirst hsecond A c z).1 hz
    apply ContDiffAt.contDiffWithinAt
    have hV := ZetaZeroGenus.metricExteriorCoords_isOpen B S c
    have hc := (coeff_contDiffOn g c).contDiffAt ((S.chart c).open_target.mem_nhds hzV.1)
    apply hc.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hzV] with z' hz'
    rw [mInl_symm B τ S hcharts hfirst hsecond A c hz', rFn_ext]
    exact (bC_eq_secFn S hcharts A g c hz'.1).symm
  · cases u
    rw [mInr_target]
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ((rN_contDiffOn B S hcharts A e₁ e₂ he₁ he₂ g).contDiffAt
      (τ.neck.isOpen.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [τ.neck.isOpen.mem_nhds hz] with z' hz'
    change rFn B S hcharts hfirst hsecond A e₁ e₂ g ((complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).symm z') = _
    rw [mInr_symm B τ S hcharts hfirst hsecond A hz',
      rFn_neck B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g ⟨z', hz'⟩]

/-- **The reverse transfer** of a smooth base section. -/
def rSec : FSec B S hcharts hfirst hsecond A (τ := τ) :=
  fnSection (plumbing_isScalar B τ S hcharts hfirst hsecond A)
    (rFn B S hcharts hfirst hsecond A e₁ e₂ g (ρ₁ := ρ₁) (ρ₂ := ρ₂))
    (rFn_smooth B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g)

theorem secFn_rSec (p : Fiber B τ) :
    secFn (rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g) p =
      rFn B S hcharts hfirst hsecond A e₁ e₂ g (ρ₁ := ρ₁) (ρ₂ := ρ₂) p :=
  secFn_fnSection _ _ _ p

theorem nC_rSec {z : ℂ} (hz : z ∈ τ.neck) :
    nC B S hcharts hfirst hsecond A (rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g) z =
      rN S hcharts A e₁ e₂ g ρ₁ ρ₂ (τ := τ) z := by
  rw [nC_eq_secFn B S hcharts hfirst hsecond A _ hz, secFn_rSec,
    rFn_neck B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g]

/-- The good set where `E (rev g) = g`. -/
def goodSet (ρ₁ ρ₂ : ℝ) : Set X :=
  (B.metricExterior : Set X) ∪
    ((B.first.source ∩ B.first ⁻¹' {v : ℂ | revM₂ ρ₁ ρ₂ < ‖v‖ ∧ ‖v‖ < 1}) ∪
      (B.second.source ∩ B.second ⁻¹' {v : ℂ | ‖τ.value‖ / revM₁ ρ₁ ρ₂ < ‖v‖ ∧ ‖v‖ < 1}))

theorem goodSet_isOpen : IsOpen (goodSet B (τ := τ) ρ₁ ρ₂) := by
  refine B.metricExterior.isOpen.union (IsOpen.union ?_ ?_)
  · exact B.first.continuousOn.isOpen_inter_preimage B.first.open_source
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  · exact B.second.continuousOn.isOpen_inter_preimage B.second.open_source
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))

include he₁ he₂ h₁ h₁₂ h₂ in
/-- **`E (rev g) = g` on the good set.** -/
theorem tFn_rSec {x : X} (hx : x ∈ goodSet B (τ := τ) ρ₁ ρ₂) :
    tFn B S hcharts hfirst hsecond A (rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g)
      (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂) x = secFn g x := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂ (τ := τ)
  rcases hx with hx | ⟨hf, hm, h1⟩ | ⟨hf, hm, h1⟩
  · rw [tFn_ext B S hcharts hfirst hsecond A _ _ _ hx, secFn_rSec, rFn_ext]
  · set u := B.first x with hu
    have hun : u ∈ τ.neck := ⟨by linarith, h1⟩
    rw [tFn_first B S hcharts hfirst hsecond A _ _ _ hf h1, sC₁,
      firstCut_one τ h₁ h₁₂ h₂ (by linarith), nC_rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂
        h₁ h₁₂ h₂ g hun, rN, revCut_one h₁ h₁₂ h₂ hm.le, sub_self,
      bC_eq_secFn S hcharts A g e₁ (first_target B S e₁ he₁ h1), he₁, hu, B.first.left_inv hf]
    simp
  · set w := B.second x with hwdef
    have hm1 : 0 < revM₁ ρ₁ ρ₂ := by linarith
    have hwpos : 0 < ‖w‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hm1.le) hm
    have hτw : ‖τ.value‖ < ‖w‖ := by
      have : ‖τ.value‖ < ‖τ.value‖ / revM₁ ρ₁ ρ₂ := by
        rw [lt_div_iff₀ hm1]; nlinarith
      linarith
    have hκ : ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) ≤ ‖w‖ := by
      have : ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖τ.value‖ / revM₁ ρ₁ ρ₂ :=
        div_lt_div_of_pos_left r6 hm1 r2
      linarith
    have hsmall : ‖τ.value / w‖ ≤ revM₁ ρ₁ ρ₂ := by
      rw [norm_div, div_le_iff₀ hwpos]
      rw [div_lt_iff₀ hm1] at hm
      linarith
    have hn : τ.value / w ∈ τ.neck := div_mem_neck hτw h1
    rw [tFn_second B S hcharts hfirst hsecond A _ _ _ hf h1, sC₂,
      secondCut_one τ h₁ h₁₂ h₂ hκ, nC_rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂
        h₁ h₁₂ h₂ g hn, rN, revCut_zero h₁ h₁₂ h₂ hsmall, div_div_cancel₀ τ.nonzero,
      bC_eq_secFn S hcharts A g e₂ (second_target B S e₂ he₂ h1), he₂, hwdef,
      B.second.left_inv hf]
    simp

include he₁ he₂ h₁ h₁₂ h₂ in
/-- **`E (rev g) = g` near every point outside the cap disks** (base chart `c`). -/
theorem tSec_rSec_ev (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (h1 : z ∉ CollarDtN.regionPull (CitedInputs.baseLineAtlas S hcharts A) e₁ (Metric.ball 0 ρ₂) c)
    (h2 : z ∉ CollarDtN.regionPull (CitedInputs.baseLineAtlas S hcharts A) e₂
      (Metric.ball 0 (‖τ.value‖ / ρ₁)) c) :
    complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂)
          (secondCut τ h₁ h₁₂ h₂) (rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g))
        c =ᶠ[𝓝 z] bC S hcharts A g c := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂ (τ := τ)
  have hgood : (S.chart c).symm z ∈ goodSet B (τ := τ) ρ₁ ρ₂ := by
    by_cases hx : (S.chart c).symm z ∈ (B.metricExterior : Set X)
    · exact Or.inl hx
    · rcases not_metricExterior_cases B hx with ⟨hf, hn⟩ | ⟨hf, hn⟩
      · refine Or.inr (Or.inl ⟨hf, ?_, by linarith⟩)
        have hge : ρ₂ ≤ ‖B.first ((S.chart c).symm z)‖ := by
          by_contra hlt
          refine h1 ⟨⟨hz, by change (S.chart c).symm z ∈ (S.chart e₁).source; rw [he₁]; exact hf⟩,
            ?_⟩
          change S.chart e₁ ((S.chart c).symm z) ∈ Metric.ball (0 : ℂ) ρ₂
          rw [he₁]; simpa [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hlt
        linarith
      · refine Or.inr (Or.inr ⟨hf, ?_, by linarith⟩)
        have hge : ‖τ.value‖ / ρ₁ ≤ ‖B.second ((S.chart c).symm z)‖ := by
          by_contra hlt
          refine h2 ⟨⟨hz, by change (S.chart c).symm z ∈ (S.chart e₂).source; rw [he₂]; exact hf⟩,
            ?_⟩
          change S.chart e₂ ((S.chart c).symm z) ∈ Metric.ball (0 : ℂ) (‖τ.value‖ / ρ₁)
          rw [he₂]; simpa [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hlt
        have hlt : ‖τ.value‖ / revM₁ ρ₁ ρ₂ < ‖τ.value‖ / ρ₁ :=
          div_lt_div_of_pos_left r6 (by linarith) r1
        linarith
  have hopen : IsOpen ((S.chart c).target ∩ (S.chart c).symm ⁻¹' goodSet B (τ := τ) ρ₁ ρ₂) :=
    (S.chart c).isOpen_inter_preimage_symm (goodSet_isOpen B)
  filter_upwards [hopen.mem_nhds ⟨hz, hgood⟩] with w hw
  rw [coeff_tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ _ _ _ c hw.1,
    tFn_rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ g hw.2,
    bC_eq_secFn S hcharts A g c hw.1]

end Reverse

end ArithCoh.Jorgenson.JoLu.ScalarExtIso
