module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferSection

/-!
# The exterior transfer, part 3: the transfer map `E` (T5/T6)

For a smooth section `f` of the plumbing spin line (`plumbingSpinLineAtlas`), the section
`transferSec K₁ K₂ f` of the base spin line (`spinLineAtlas P`) is, in a base chart `c` at a
point `x = c⁻¹(z)`,

* the fibre coefficient in the exterior chart `inl c` when `x ∈ B.exterior`;
* `P.change e₁ c x · κ₁(u) F(u)` (`u = B.first x`) on the first deleted disk;
* `P.change e₂ c x · κ₂(w) (√(-τ)/w) F(τ/w)` (`w = B.second x`) on the second deleted disk,

`F` the neck coefficient of `f` and `κᵢ` cutoffs (`TransferCutoff`: smooth, `= 1` for `|u| > ¼`,
`= 0` near `|u| ≤ |τ|`). On every chart the three descriptions are consistent
(`transferFam_ext`, `transferFam_first`, `transferFam_second`): the spin coefficients of the
plumbing line are `P.change e₁ c` at the first end (`fibChange_inr_first`) and
`P.change e₂ c · √(-τ)/w` at the second (`fibChange_inr_second`, the `neckSpinForward` frame).

`transferLin K₁ K₂ : FibSec →ₗ[ℝ] CapSec` is the real-linear transfer.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-- A transfer cutoff: smooth, `= 1` for `|u| > ¼`, `= 0` on `|u| ≤ a` for some `a > |τ|`. -/
structure TransferCutoff (τ : Parameter) where
  κ : ℂ → ℝ
  smooth : ContDiff ℝ ∞ κ
  a : ℝ
  ha : ‖τ.value‖ < a
  zero : ∀ u, ‖u‖ ≤ a → κ u = 0
  one : ∀ u, 1 / 4 < ‖u‖ → κ u = 1

section Map

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

/-! ### Spin coefficients of the plumbing line at the two ends -/

theorem ext_mem_inr_source_first (x : B.exterior) (hx : (x : X) ∈ B.first.source)
    (h1 : ‖B.first x‖ < 1) :
    exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inr ())).source := by
  rw [ext_eq_neck_first B τ x hx h1]; exact inr_source B τ S _

theorem ext_mem_inr_source_second (x : B.exterior) (hx : (x : X) ∈ B.second.source)
    (h1 : ‖B.second x‖ < 1) :
    exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inr ())).source := by
  rw [ext_eq_neck_second B τ x hx h1]; exact inr_source B τ S _

theorem fibChange_inr_first (c : S.ι) (x : B.exterior) (hc : (x : X) ∈ (S.chart c).source)
    (hx : (x : X) ∈ B.first.source) (h1 : ‖B.first x‖ < 1) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl c) (exteriorInclusion B τ x) =
      P.change e₁ c x := by
  have hov : x ∈ (overlap B τ).source := Or.inl (firstBranch_mem_source B τ x hx h1)
  have he : (x : X) ∈ (S.chart e₁).source := he₁ ▸ hx
  have sN := ext_mem_inr_source_first B τ S x hx h1
  have sC : exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inl c)).source :=
    (inl_source_iff B τ S c x).2 hc
  have sE : exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inl e₁)).source :=
    (inl_source_iff B τ S e₁ x).2 he
  have h1' : plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inl e₁) (Sum.inr ())
      (exteriorInclusion B τ x) = 1 := by
    rw [plumbingSpinChange_neck B τ S P e₁ e₂ he₁ he₂ e₁ x hov,
      spinClutching_first B τ S P e₁ e₂ e₁ x (firstBranch_mem_source B τ x hx h1)]
    exact P.self e₁ _ he
  have h2 := plumbingSpinChange_comp B τ S P e₁ e₂ he₁ he₂ (Sum.inl e₁) (Sum.inr ()) (Sum.inl e₁)
    (exteriorInclusion B τ x) ⟨⟨sE, sN⟩, sE⟩
  rw [h1', mul_one, plumbingSpinChange_self B τ S P e₁ e₂ he₁ he₂ _ _ sE] at h2
  have h3 := plumbingSpinChange_comp B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl e₁) (Sum.inl c)
    (exteriorInclusion B τ x) ⟨⟨sN, sE⟩, sC⟩
  rw [h2, mul_one, plumbingSpinChange_exterior B τ S P e₁ e₂ he₁ he₂ e₁ c x ⟨he, hc⟩] at h3
  exact h3.symm

theorem fibChange_inr_second (c : S.ι) (x : B.exterior) (hc : (x : X) ∈ (S.chart c).source)
    (hx : (x : X) ∈ B.second.source) (h1 : ‖B.second x‖ < 1) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl c) (exteriorInclusion B τ x) =
      P.change e₂ c x * (neckSpinRoot τ / B.second x) := by
  have hov : x ∈ (overlap B τ).source := Or.inr (secondBranch_mem_source B τ x hx h1)
  have he : (x : X) ∈ (S.chart e₂).source := he₂ ▸ hx
  have sN := ext_mem_inr_source_second B τ S x hx h1
  have sC : exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inl c)).source :=
    (inl_source_iff B τ S c x).2 hc
  have sE : exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inl e₂)).source :=
    (inl_source_iff B τ S e₂ x).2 he
  have hw := second_ne_zero B x hx
  have hr := neckSpinRoot_ne_zero τ
  have h1' : plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inl e₂) (Sum.inr ())
      (exteriorInclusion B τ x) = B.second x / neckSpinRoot τ := by
    rw [plumbingSpinChange_neck B τ S P e₁ e₂ he₁ he₂ e₂ x hov,
      spinClutching_second B τ S P e₁ e₂ e₂ x (secondBranch_mem_source B τ x hx h1),
      P.self e₂ _ he, mul_one]
  have h2 := plumbingSpinChange_comp B τ S P e₁ e₂ he₁ he₂ (Sum.inl e₂) (Sum.inr ()) (Sum.inl e₂)
    (exteriorInclusion B τ x) ⟨⟨sE, sN⟩, sE⟩
  rw [h1', plumbingSpinChange_self B τ S P e₁ e₂ he₁ he₂ _ _ sE] at h2
  have h2' : plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl e₂)
      (exteriorInclusion B τ x) = neckSpinRoot τ / B.second x := by
    field_simp at h2 ⊢; linear_combination h2
  have h3 := plumbingSpinChange_comp B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl e₂) (Sum.inl c)
    (exteriorInclusion B τ x) ⟨⟨sN, sE⟩, sC⟩
  rw [h2', plumbingSpinChange_exterior B τ S P e₁ e₂ he₁ he₂ e₂ c x ⟨he, hc⟩] at h3
  exact h3.symm

/-! ### Fibre coefficients in the exterior charts -/


variable (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

/-- The neck coefficient of a fibre section. -/
abbrev neckCoeff (z : ℂ) : ℂ :=
  complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
    (Sum.inr ()) z

theorem fibCoeff_inl_first (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hx : (S.chart c).symm z ∈ (B.exterior : Set X)) (hf : (S.chart c).symm z ∈ B.first.source)
    (h1 : ‖B.first ((S.chart c).symm z)‖ < 1) :
    complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
        (Sum.inl c) z =
      P.change e₁ c ((S.chart c).symm z) *
        neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (B.first ((S.chart c).symm z)) := by
  set x : B.exterior := ⟨(S.chart c).symm z, hx⟩
  have hsym := inl_symm B τ S c hz hx
  have hT : z ∈ (transition (differentialChart B τ S) (Sum.inl c) (Sum.inr ())).source := by
    refine ⟨(inl_target_iff B τ S c z).2 ⟨hz, hx⟩, ?_⟩
    show (differentialChart B τ S (Sum.inl c)).symm z ∈
      (differentialChart B τ S (Sum.inr ())).source
    rw [hsym]
    exact ext_mem_inr_source_first B τ S x hf h1
  rw [complexFibreOriginalLineCoefficient_transition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f (Sum.inl c) (Sum.inr ()) hT]
  have hc : complexFibreLineFrameCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inl c) (Sum.inr ()) z = P.change e₁ c ((S.chart c).symm z) := by
    refine (spinLineCoeff_of_mem (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inl c)
      _ hT).trans ?_
    change plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl c)
      ((differentialChart B τ S (Sum.inl c)).symm z) = _
    rw [hsym]
    exact fibChange_inr_first B τ S P e₁ e₂ he₁ he₂ c x ((S.chart c).map_target hz) hf h1
  have hv : ((complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inl c)).symm.trans (complexFibreLineFrameChart
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ()))) z =
      B.first ((S.chart c).symm z) := by
    change differentialChart B τ S (Sum.inr ()) ((differentialChart B τ S (Sum.inl c)).symm z) = _
    rw [hsym, ext_eq_neck_first B τ x hf h1, inr_apply]
  rw [hc, hv]

theorem fibCoeff_inl_second (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hx : (S.chart c).symm z ∈ (B.exterior : Set X)) (hf : (S.chart c).symm z ∈ B.second.source)
    (h1 : ‖B.second ((S.chart c).symm z)‖ < 1) :
    complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
        (Sum.inl c) z =
      P.change e₂ c ((S.chart c).symm z) * ((neckSpinRoot τ / B.second ((S.chart c).symm z)) *
        neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (τ.value / B.second ((S.chart c).symm z))) := by
  set x : B.exterior := ⟨(S.chart c).symm z, hx⟩
  have hsym := inl_symm B τ S c hz hx
  have hT : z ∈ (transition (differentialChart B τ S) (Sum.inl c) (Sum.inr ())).source := by
    refine ⟨(inl_target_iff B τ S c z).2 ⟨hz, hx⟩, ?_⟩
    show (differentialChart B τ S (Sum.inl c)).symm z ∈
      (differentialChart B τ S (Sum.inr ())).source
    rw [hsym]
    exact ext_mem_inr_source_second B τ S x hf h1
  rw [complexFibreOriginalLineCoefficient_transition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f (Sum.inl c) (Sum.inr ()) hT]
  have hc : complexFibreLineFrameCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inl c) (Sum.inr ()) z =
        P.change e₂ c ((S.chart c).symm z) * (neckSpinRoot τ / B.second ((S.chart c).symm z)) := by
    refine (spinLineCoeff_of_mem (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inl c)
      _ hT).trans ?_
    change plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inr ()) (Sum.inl c)
      ((differentialChart B τ S (Sum.inl c)).symm z) = _
    rw [hsym]
    exact fibChange_inr_second B τ S P e₁ e₂ he₁ he₂ c x ((S.chart c).map_target hz) hf h1
  have hv : ((complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inl c)).symm.trans (complexFibreLineFrameChart
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ()))) z =
      τ.value / B.second ((S.chart c).symm z) := by
    change differentialChart B τ S (Sum.inr ()) ((differentialChart B τ S (Sum.inl c)).symm z) = _
    rw [hsym, ext_eq_neck_second B τ x hf h1, inr_apply]
  rw [hc, hv, mul_assoc]

theorem fibCoeff_inl_inl (c d : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hx : (S.chart c).symm z ∈ (B.exterior : Set X)) (hd : (S.chart c).symm z ∈ (S.chart d).source) :
    complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
        (Sum.inl c) z =
      P.change d c ((S.chart c).symm z) *
        complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
          (Sum.inl d) (S.chart d ((S.chart c).symm z)) := by
  set x : B.exterior := ⟨(S.chart c).symm z, hx⟩
  have hsym := inl_symm B τ S c hz hx
  have hT : z ∈ (transition (differentialChart B τ S) (Sum.inl c) (Sum.inl d)).source := by
    refine ⟨(inl_target_iff B τ S c z).2 ⟨hz, hx⟩, ?_⟩
    show (differentialChart B τ S (Sum.inl c)).symm z ∈
      (differentialChart B τ S (Sum.inl d)).source
    rw [hsym]
    exact (inl_source_iff B τ S d x).2 hd
  rw [complexFibreOriginalLineCoefficient_transition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f (Sum.inl c) (Sum.inl d) hT]
  have hc : complexFibreLineFrameCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inl c) (Sum.inl d) z = P.change d c ((S.chart c).symm z) := by
    refine (spinLineCoeff_of_mem (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inl c)
      _ hT).trans ?_
    change plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (Sum.inl d) (Sum.inl c)
      ((differentialChart B τ S (Sum.inl c)).symm z) = _
    rw [hsym]
    exact plumbingSpinChange_exterior B τ S P e₁ e₂ he₁ he₂ d c x
      ⟨hd, (S.chart c).map_target hz⟩
  have hv : ((complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inl c)).symm.trans (complexFibreLineFrameChart
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inl d))) z =
      S.chart d ((S.chart c).symm z) := by
    change differentialChart B τ S (Sum.inl d) ((differentialChart B τ S (Sum.inl c)).symm z) = _
    rw [hsym, inl_apply]
  rw [hc, hv]

/-! ### The transferred chart family -/

variable {τ} (K₁ K₂ : TransferCutoff τ)

/-- The first-disk coefficient `κ₁(u) F(u)`. -/
def capCoeff₁ (u : ℂ) : ℂ := (K₁.κ u : ℂ) * neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f u

/-- The second-disk coefficient `κ₂(w) (√(-τ)/w) F(τ/w)`. -/
def capCoeff₂ (w : ℂ) : ℂ :=
  (K₂.κ w : ℂ) * ((neckSpinRoot τ / w) * neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (τ.value / w))

/-- **The transferred chart family.** -/
def transferFam (c : S.ι) (z : ℂ) : ℂ := by
  classical
  exact if (S.chart c).symm z ∈ (B.exterior : Set X) then
      complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
        (Sum.inl c) z
    else if (S.chart c).symm z ∈ B.first.source then
      P.change e₁ c ((S.chart c).symm z) *
        capCoeff₁ B S P e₁ e₂ he₁ he₂ hcharts f K₁ (B.first ((S.chart c).symm z))
    else
      P.change e₂ c ((S.chart c).symm z) *
        capCoeff₂ B S P e₁ e₂ he₁ he₂ hcharts f K₂ (B.second ((S.chart c).symm z))

theorem transferFam_ext (c : S.ι) {z : ℂ} (hx : (S.chart c).symm z ∈ (B.exterior : Set X)) :
    transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c z =
      complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
        (Sum.inl c) z := by
  classical
  unfold transferFam
  rw [if_pos hx]

theorem not_exterior_cases {x : X} (hx : x ∉ (B.exterior : Set X)) :
    (x ∈ B.first.source ∧ ‖B.first x‖ ≤ 1 / 4) ∨ (x ∈ B.second.source ∧ ‖B.second x‖ ≤ 1 / 4) := by
  have h : x ∈ deletedDisk B.first ∪ deletedDisk B.second := by
    by_contra h'; exact hx h'
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · left
    have hut := quarter_disk_subset B.first_disk hu
    refine ⟨B.first.map_target hut, ?_⟩
    rw [B.first.right_inv hut]; simpa [Metric.mem_closedBall, dist_zero_right] using hu
  · right
    have hut := quarter_disk_subset B.second_disk hu
    refine ⟨B.second.map_target hut, ?_⟩
    rw [B.second.right_inv hut]; simpa [Metric.mem_closedBall, dist_zero_right] using hu

theorem transferFam_first (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hf : (S.chart c).symm z ∈ B.first.source) (h1 : ‖B.first ((S.chart c).symm z)‖ < 1) :
    transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c z =
      P.change e₁ c ((S.chart c).symm z) *
        capCoeff₁ B S P e₁ e₂ he₁ he₂ hcharts f K₁ (B.first ((S.chart c).symm z)) := by
  classical
  by_cases hx : (S.chart c).symm z ∈ (B.exterior : Set X)
  · rw [transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hx,
      fibCoeff_inl_first B τ S P e₁ e₂ he₁ he₂ hcharts f c hz hx hf h1, capCoeff₁,
      K₁.one _ (B.exterior_norm_first ⟨_, hx⟩ hf)]
    simp
  · unfold transferFam
    rw [if_neg hx, if_pos hf]

theorem transferFam_second (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hf : (S.chart c).symm z ∈ B.second.source) (h1 : ‖B.second ((S.chart c).symm z)‖ < 1) :
    transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c z =
      P.change e₂ c ((S.chart c).symm z) *
        capCoeff₂ B S P e₁ e₂ he₁ he₂ hcharts f K₂ (B.second ((S.chart c).symm z)) := by
  classical
  by_cases hx : (S.chart c).symm z ∈ (B.exterior : Set X)
  · rw [transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hx,
      fibCoeff_inl_second B τ S P e₁ e₂ he₁ he₂ hcharts f c hz hx hf h1, capCoeff₂,
      K₂.one _ (B.exterior_norm_second ⟨_, hx⟩ hf)]
    simp
  · have hn : (S.chart c).symm z ∉ B.first.source :=
      fun h => Set.disjoint_left.mp B.disjoint h hf
    unfold transferFam
    rw [if_neg hx, if_neg hn]

/-! ### Descent -/

theorem transferFam_descent :
    FamDescent (spinLineAtlas P) (transferFam B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂) := by
  intro c d z hz
  have hzc : z ∈ (S.chart c).target := hz.1
  have hxd : (S.chart c).symm z ∈ (S.chart d).source := hz.2
  have hxc : (S.chart c).symm z ∈ (S.chart c).source := (S.chart c).map_target hzc
  set x := (S.chart c).symm z with hxdef
  have hT : ((complexFibreLineFrameChart (spinLineAtlas P) c).symm.trans
      (complexFibreLineFrameChart (spinLineAtlas P) d)) z = S.chart d x := rfl
  have hTt : S.chart d x ∈ (S.chart d).target := (S.chart d).map_source hxd
  have hback : (S.chart d).symm (S.chart d x) = x := (S.chart d).left_inv hxd
  have hcoef : complexFibreLineFrameCoefficient (spinLineAtlas P) c d z = P.change d c x :=
    spinLineCoeff_of_mem P c d hz
  rw [hT, hcoef]
  by_cases hx : x ∈ (B.exterior : Set X)
  · rw [transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hx,
      transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ d (by rw [hback]; exact hx),
      fibCoeff_inl_inl B τ S P e₁ e₂ he₁ he₂ hcharts f c d hzc hx hxd]
  · rcases not_exterior_cases B hx with ⟨hf, hn⟩ | ⟨hf, hn⟩
    · have h1 : ‖B.first x‖ < 1 := by linarith
      rw [transferFam_first B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hzc hf h1,
        transferFam_first B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ d hTt (by rw [hback]; exact hf)
          (by rw [hback]; exact h1), hback, ← mul_assoc,
        P.comp e₁ d c x ⟨⟨he₁ ▸ hf, hxd⟩, hxc⟩]
    · have h1 : ‖B.second x‖ < 1 := by linarith
      rw [transferFam_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hzc hf h1,
        transferFam_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ d hTt (by rw [hback]; exact hf)
          (by rw [hback]; exact h1), hback, ← mul_assoc,
        P.comp e₂ d c x ⟨⟨he₂ ▸ hf, hxd⟩, hxc⟩]

end Map

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
