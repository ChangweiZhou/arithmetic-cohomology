module

public import RequestProject.Jorgenson.Degeneration.TateSpinBase
public import RequestProject.Jorgenson.Degeneration.TateSpinFrame
public import RequestProject.Jorgenson.Degeneration.TatePlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAnalyticData
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinBundleTransition

/-!
# Codex's spin line on `Fiber tateBase τ` against the flat torus spin frame

Base data: `tateP1Atlas`, `tateP1Spin` (S = O(−1)), `e₁ = tateE1`, `e₂ = tateE2`.
Codex's spin atlas on the fibre is `tateFiberSpin τ = plumbingSpinAtlas tateBase τ …` on the
charts `tateD τ = differentialChart tateBase τ tateP1Atlas` (exterior charts `inl i`, neck chart
`inr ()`).

**The comparison functions** (`δ = tateDelta τ`; `x, y` the lift in torus chart `k`):

* neck chart: `tateNeckFrame τ k p = C_n · frameCore(Φ p, z₁)`, `C_n² = 2πi`;
* reference exterior chart `chartN` (coordinate `z`, `u = 2z`):
  `tateExtFrame τ k p = C_e · frameCore(Φ p, 2z)`, `C_e² = πi`;
* other exterior charts: `tateFrame τ (inl i) k = change (inl i) (inl Nref) · tateExtFrame`.

`tateFrame τ a k p` is the transition from Codex's frame `(dz_a)^{1/2}` to the torus frame of
`torusSpin true δ` in chart `k`.

* `tateFrame_comp` (cocycle against Codex's transitions). Its only nontrivial case is
  `tateNeck_key`, the identity across the two gluing branches. On the second branch it uses
  `ρ = 2i exp(πi(τ′ − δ))` (`neckSpinRoot_eq`).
* `tateFrame_change` (cocycle against the torus character).
* `tateFrame_sq`: `tateFrame² = dz_a/dζ_k`, the transition derivative in the combined atlas
  `tateSpinCombinedAtlas` (Codex's charts ⊕ pulled-back torus charts).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.Differentials

/-! ### Codex's data for the Tate base -/

/-- Codex's spin atlas on the fibre, for the base spin structure `tateP1Spin` (S = O(−1)). -/
def tateFiberSpin (τ : Parameter) :=
  plumbingSpinAtlas tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
    tateP1_hcharts

/-- Codex's spin line (`LineAtlas`) on the fibre. -/
def tateFiberSpinLine (τ : Parameter) :=
  plumbingSpinLineAtlas tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
    tateP1_hcharts

/-- Codex's spin charts on the fibre. -/
abbrev tateD (τ : Parameter) : tateP1Atlas.ι ⊕ Unit → OpenPartialHomeomorph (Fiber tateBase τ) ℂ :=
  differentialChart tateBase τ tateP1Atlas

theorem mem_tateD_inl_source (τ : Parameter) (i : tateP1Atlas.ι) {p : Fiber tateBase τ} :
    p ∈ (tateD τ (.inl i)).source ↔
      ∃ x : tateBase.exterior, (x : ProjLine) ∈ (tateP1Chart i).source ∧
        exteriorInclusion tateBase τ x = p := by
  simp only [tateD, differentialChart, liftedChart, openAtlas, restrictionChart,
    OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.subtypeRestr_source,
    mem_image, mem_preimage]
  rfl

theorem tateD_inl_apply (τ : Parameter) (i : tateP1Atlas.ι) (x : tateBase.exterior) :
    tateD τ (.inl i) (exteriorInclusion tateBase τ x) = tateP1Chart i x := by
  simp only [tateD, differentialChart, liftedChart, openAtlas, restrictionChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem mem_tateD_inr_source (τ : Parameter) {p : Fiber tateBase τ} :
    p ∈ (tateD τ (.inr ())).source ↔ ∃ z : τ.neck, neckInclusion tateBase τ z = p := by
  simp only [tateD, differentialChart, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    mem_image]
  constructor
  · rintro ⟨z, -, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, mem_univ _, hz⟩

theorem tateD_inr_apply (τ : Parameter) (z : τ.neck) :
    tateD τ (.inr ()) (neckInclusion tateBase τ z) = z := by
  simp only [tateD, differentialChart, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem exterior_mem_tateD_Nref (τ : Parameter) (x : tateBase.exterior) :
    exteriorInclusion tateBase τ x ∈ (tateD τ (.inl tateNref)).source :=
  (mem_tateD_inl_source τ tateNref).mpr
    ⟨x, mem_chartN_source.mpr (exterior_ne_infty x), rfl⟩

theorem tateD_inl_source_subset (τ : Parameter) (i : tateP1Atlas.ι) :
    (tateD τ (.inl i)).source ⊆ (tateD τ (.inl tateNref)).source := by
  intro p hp
  obtain ⟨x, -, rfl⟩ := (mem_tateD_inl_source τ i).mp hp
  exact exterior_mem_tateD_Nref τ x

theorem tateD_Nref_eq_fiberChart (τ : Parameter) (x : tateBase.exterior) :
    tateD τ (.inl tateNref) = fiberChart tateBase τ (.inl x) := by
  simp only [tateD, differentialChart, liftedChart, openAtlas, restrictionChart, fiberChart,
    chartAt_finite (exterior_ne_infty x)]
  rfl

theorem tateD_neck_eq_fiberChart (τ : Parameter) :
    tateD τ (.inr ()) = fiberChart tateBase τ (.inr ()) := rfl

theorem tateD_mem_maximalAtlas (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) :
    letI := fiberChartedSpace tateBase τ
    tateD τ a ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
  letI := fiberChartedSpace tateBase τ
  letI := fiber_isManifold tateBase τ tateBase_first_mem tateBase_second_mem
  cases a with
  | inl i =>
    exact lifted_base_chart_mem_maximalAtlas tateBase τ tateBase_first_mem tateBase_second_mem
      (tateP1Chart i) (tateP1Chart_mem i)
  | inr u =>
    apply complexGroupoid.subset_maximalAtlas
    exact Set.mem_range_self (Sum.inr ())

/-! ### The combined atlas -/

/-- Codex's spin charts together with the pulled-back torus charts. -/
abbrev tateCombChart (τ : Parameter) :
    (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool) → OpenPartialHomeomorph (Fiber tateBase τ) ℂ :=
  Sum.elim (tateD τ) (tateChart τ)

theorem tateCombChart_holo (τ : Parameter) (α β : (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool)) :
    transition (tateCombChart τ) α β ∈ complexGroupoid := by
  letI := fiberChartedSpace tateBase τ
  have hm : ∀ α : (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool),
      tateCombChart τ α ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
    rintro (a | k)
    · exact tateD_mem_maximalAtlas τ a
    · exact tateChart_mem_maximalAtlas τ k
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hm α) (hm β)

/-- The combined finite holomorphic atlas of the fibre. -/
def tateSpinCombinedAtlas (τ : Parameter) : FiniteHolAtlas (Fiber tateBase τ) where
  ι := (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool)
  fintype := by letI := tateP1Atlas.fintype; infer_instance
  chart := tateCombChart τ
  cover p := by
    obtain ⟨a, ha⟩ := (plumbingDifferentialAtlas tateBase τ tateP1Atlas tateP1_hcharts
      tateBase_first_mem tateBase_second_mem).cover p
    exact ⟨.inl a, ha⟩
  holo := tateCombChart_holo τ

/-! ### The frame functions -/

/-- The affine coordinate `z` (reference chart `chartN`). -/
def tateZN (τ : Parameter) (p : Fiber tateBase τ) : ℂ := tateD τ (.inl tateNref) p

/-- The neck coordinate `z₁`. -/
def tateZn (τ : Parameter) (p : Fiber tateBase τ) : ℂ := tateD τ (.inr ()) p

theorem tateZN_exterior (τ : Parameter) (x : tateBase.exterior) :
    tateZN τ (exteriorInclusion tateBase τ x) = extCoord x := by
  rw [tateZN, tateD_inl_apply]
  simp [tateP1Chart_apply, chartSigma, p1Chart, extCoord]

theorem tateZn_neck (τ : Parameter) (z : τ.neck) :
    tateZn τ (neckInclusion tateBase τ z) = z := tateD_inr_apply τ z

/-- The exterior comparison function in the reference chart `chartN`. -/
def tateExtFrame (τ : Parameter) (k : Bool × Bool) (p : Fiber tateBase τ) : ℂ :=
  extFrameConst * frameCore τ (tateDelta τ) k (tateMap τ p) (2 * tateZN τ p)

/-- The neck comparison function. -/
def tateNeckFrame (τ : Parameter) (k : Bool × Bool) (p : Fiber tateBase τ) : ℂ :=
  neckFrameConst * frameCore τ (tateDelta τ) k (tateMap τ p) (tateZn τ p)

/-- The comparison function from Codex's frame in chart `a` to the torus frame in chart `k`. -/
def tateFrame (τ : Parameter) : tateP1Atlas.ι ⊕ Unit → Bool × Bool → Fiber tateBase τ → ℂ
  | .inl i, k => fun p => (tateFiberSpin τ).change (.inl i) (.inl tateNref) p * tateExtFrame τ k p
  | .inr _, k => tateNeckFrame τ k

/-! ### Codex's neck transition from the reference chart -/

theorem tateFiberSpin_change_neck (τ : Parameter) (i : tateP1Atlas.ι) (x : tateBase.exterior)
    (hx : x ∈ (overlap tateBase τ).source) :
    (tateFiberSpin τ).change (.inl i) (.inr ()) (exteriorInclusion tateBase τ x) =
      spinClutching tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 i x := by
  have h1 := plumbingSpinAtlas_actual_transition tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2
    tateP1_he₁ tateP1_he₂ tateP1_hcharts (.inl i) (.inr ()) (exteriorInclusion tateBase τ x) 1
  have h2 := plumbingSpinBundleCore_neck_transition tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2
    tateP1_he₁ tateP1_he₂ i x hx 1
  rw [h2, mul_one, mul_one] at h1
  exact h1.symm

/-- **The identity across the two gluing branches.** -/
theorem tateNeck_key (τ : Parameter) (k : Bool × Bool) (x : tateBase.exterior)
    (hx : x ∈ (overlap tateBase τ).source) :
    tateNeckFrame τ k (exteriorInclusion tateBase τ x) *
        (tateFiberSpin τ).change (.inl tateNref) (.inr ()) (exteriorInclusion tateBase τ x) =
      tateExtFrame τ k (exteriorInclusion tateBase τ x) := by
  have hglue : exteriorInclusion tateBase τ x = neckInclusion tateBase τ (overlap tateBase τ x) :=
    (OpenGluing.left_eq_right (overlap tateBase τ) x _).mpr ⟨hx, rfl⟩
  have hw := extCoord_ne_zero x
  rw [tateFiberSpin_change_neck τ tateNref x hx]
  unfold tateNeckFrame tateExtFrame
  rw [tateZN_exterior]
  have hzn : tateZn τ (exteriorInclusion tateBase τ x) = overlap tateBase τ x := by
    rw [hglue, tateZn_neck]
  rw [hzn]
  set P := tateMap τ (exteriorInclusion tateBase τ x)
  rw [overlap_source] at hx
  rcases hx with h1 | h2
  · rw [spinClutching_first tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateNref x h1,
      tateP1Spin_Nref_e1, overlap_first tateBase τ x h1, firstBranch_apply tateBase τ x h1,
      tateBase_first_apply]
    have : 2 * chartN (x : ProjLine) = 2 * extCoord x := rfl
    rw [this, extFrameConst]
    field_simp
  · rw [spinClutching_second tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateNref x h2,
      tateP1Spin_Nref_e2, overlap_second tateBase τ x h2, secondBranch_apply tateBase τ x h2,
      tateBase_second_apply]
    have hN : chartN (x : ProjLine) = extCoord x := rfl
    have hS : chartS (x : ProjLine) = (extCoord x)⁻¹ := by
      rw [← coe_extCoord x, chartS_coe hw]
    have hq : τ.value / (2 * chartS (x : ProjLine)) = tateQ τ * (2 * extCoord x) := by
      rw [hS, tateQ]
      field_simp
      ring
    rw [hq, frameCore_mul_q τ _ k P (mul_ne_zero two_ne_zero hw), hN, hS, neckSpinRoot_eq,
      extFrameConst]
    have he := Complex.exp_ne_zero (π * Complex.I * (tatePeriod τ - (bit (tateDelta τ) : ℂ)))
    have hs := sqrt_two_ne_zero_complex
    field_simp

/-! ### Cocycle identities of the frame functions -/

theorem exists_overlap_of_mem (τ : Parameter) (i : tateP1Atlas.ι) {p : Fiber tateBase τ}
    (hp : p ∈ (tateD τ (.inl i)).source ∩ (tateD τ (.inr ())).source) :
    ∃ x : tateBase.exterior, exteriorInclusion tateBase τ x = p ∧
      x ∈ (overlap tateBase τ).source := by
  obtain ⟨x, -, rfl⟩ := (mem_tateD_inl_source τ i).mp hp.1
  obtain ⟨z, hz⟩ := (mem_tateD_inr_source τ).mp hp.2
  exact ⟨x, rfl, (exteriorInclusion_mem_neck_range tateBase τ x).mp ⟨z, hz⟩⟩

theorem tateExtFrame_ne_zero (τ : Parameter) (k : Bool × Bool) (p : Fiber tateBase τ) :
    tateExtFrame τ k p ≠ 0 :=
  mul_ne_zero (div_ne_zero neckFrameConst_ne_zero sqrt_two_ne_zero_complex)
    (frameCore_ne_zero _ _ _ _ _)

theorem tateNeckFrame_ne_zero (τ : Parameter) (k : Bool × Bool) (p : Fiber tateBase τ) :
    tateNeckFrame τ k p ≠ 0 :=
  mul_ne_zero neckFrameConst_ne_zero (frameCore_ne_zero _ _ _ _ _)

theorem tateFrame_ne_zero (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool)
    {p : Fiber tateBase τ} (hp : p ∈ (tateD τ a).source) : tateFrame τ a k p ≠ 0 := by
  cases a with
  | inl i =>
    exact mul_ne_zero ((tateFiberSpin τ).change_ne_zero (.inl i) (.inl tateNref) p
      ⟨hp, tateD_inl_source_subset τ i hp⟩) (tateExtFrame_ne_zero τ k p)
  | inr u => exact tateNeckFrame_ne_zero τ k p

/-- **Cocycle against Codex's transitions.** -/
theorem tateFrame_comp (τ : Parameter) (a b : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool)
    {p : Fiber tateBase τ} (hp : p ∈ (tateD τ a).source ∩ (tateD τ b).source) :
    tateFrame τ b k p * (tateFiberSpin τ).change a b p = tateFrame τ a k p := by
  set Pf := tateFiberSpin τ
  cases a with
  | inl i =>
    have hN : p ∈ (tateD τ (.inl tateNref)).source := tateD_inl_source_subset τ i hp.1
    cases b with
    | inl j =>
      have h := Pf.comp (.inl i) (.inl j) (.inl tateNref) p ⟨⟨hp.1, hp.2⟩, hN⟩
      change (Pf.change (.inl j) (.inl tateNref) p * tateExtFrame τ k p) * Pf.change (.inl i) (.inl j) p =
        Pf.change (.inl i) (.inl tateNref) p * tateExtFrame τ k p
      linear_combination tateExtFrame τ k p * h
    | inr u =>
      cases u
      obtain ⟨x, rfl, hx⟩ := exists_overlap_of_mem τ i hp
      have h := Pf.comp (.inl i) (.inl tateNref) (.inr ()) (exteriorInclusion tateBase τ x)
        ⟨⟨hp.1, hN⟩, hp.2⟩
      have hk := tateNeck_key τ k x hx
      change tateNeckFrame τ k _ * Pf.change (.inl i) (.inr ()) _ =
        Pf.change (.inl i) (.inl tateNref) _ * tateExtFrame τ k _
      rw [← h, ← hk]
      ring
  | inr u =>
    cases u
    cases b with
    | inl j =>
      have hN : p ∈ (tateD τ (.inl tateNref)).source := tateD_inl_source_subset τ j hp.2
      obtain ⟨x, rfl, hx⟩ := exists_overlap_of_mem τ j ⟨hp.2, hp.1⟩
      have h := Pf.comp (.inr ()) (.inl j) (.inl tateNref) (exteriorInclusion tateBase τ x)
        ⟨⟨hp.1, hp.2⟩, hN⟩
      have hinv := Pf.change_inverse (.inl tateNref) (.inr ()) (exteriorInclusion tateBase τ x)
        ⟨hN, hp.1⟩
      have hk := tateNeck_key τ k x hx
      change (Pf.change (.inl j) (.inl tateNref) _ * tateExtFrame τ k _) * Pf.change (.inr ()) (.inl j) _ =
        tateNeckFrame τ k _
      rw [← hk]
      linear_combination (tateNeckFrame τ k (exteriorInclusion tateBase τ x) *
          Pf.change (.inl tateNref) (.inr ()) (exteriorInclusion tateBase τ x)) * h +
        tateNeckFrame τ k (exteriorInclusion tateBase τ x) * hinv
    | inr u =>
      cases u
      change tateNeckFrame τ k p * Pf.change (.inr ()) (.inr ()) p = tateNeckFrame τ k p
      rw [Pf.self (.inr ()) p hp.1, mul_one]

/-- **Cocycle against the torus character** `charExp true δ`. -/
theorem tateFrame_change (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k l : Bool × Bool)
    (p : Fiber tateBase τ) :
    tateFrame τ a l p =
      charExp true (tateDelta τ) (lift l (tateMap τ p) - lift k (tateMap τ p)) * tateFrame τ a k p := by
  cases a with
  | inl i =>
    change _ * (extFrameConst * _) = _ * (_ * (extFrameConst * _))
    rw [frameCore_change τ (tateDelta τ) k l]
    ring
  | inr u =>
    change neckFrameConst * _ = _ * (neckFrameConst * _)
    rw [frameCore_change τ (tateDelta τ) k l]
    ring

/-! ### Continuity -/

theorem tateFrame_continuousOn (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool) :
    ContinuousOn (tateFrame τ a k) ((tateD τ a).source ∩ (tateChart τ k).source) := by
  have hF : ContinuousOn (tateMap τ) ((tateD τ a).source ∩ (tateChart τ k).source) :=
    (tateMap_continuous τ).continuousOn
  have hFs : MapsTo (tateMap τ) ((tateD τ a).source ∩ (tateChart τ k).source)
      (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source :=
    fun p hp => (mem_tateChart_source τ k).mp hp.2
  cases a with
  | inl i =>
    have hsub : (tateD τ (.inl i)).source ∩ (tateChart τ k).source ⊆
        (tateD τ (.inl i)).source ∩ (tateD τ (.inl tateNref)).source :=
      fun p hp => ⟨hp.1, tateD_inl_source_subset τ i hp.1⟩
    have hU : ContinuousOn (fun p => 2 * tateZN τ p)
        ((tateD τ (.inl i)).source ∩ (tateChart τ k).source) :=
      continuousOn_const.mul ((tateD τ (.inl tateNref)).continuousOn.mono
        fun p hp => tateD_inl_source_subset τ i hp.1)
    have hU0 : ∀ p ∈ (tateD τ (.inl i)).source ∩ (tateChart τ k).source, 2 * tateZN τ p ≠ 0 := by
      intro p hp
      obtain ⟨x, -, rfl⟩ := (mem_tateD_inl_source τ i).mp hp.1
      rw [tateZN_exterior]
      exact mul_ne_zero two_ne_zero (extCoord_ne_zero x)
    exact (((tateFiberSpin τ).change_continuousOn (.inl i) (.inl tateNref)).mono hsub).mul
      (continuousOn_const.mul (frameCore_continuousOn τ (tateDelta τ) k hF hFs hU hU0))
  | inr u =>
    cases u
    have hU : ContinuousOn (tateZn τ) ((tateD τ (.inr ())).source ∩ (tateChart τ k).source) :=
      (tateD τ (.inr ())).continuousOn.mono fun p hp => hp.1
    have hU0 : ∀ p ∈ (tateD τ (.inr ())).source ∩ (tateChart τ k).source, tateZn τ p ≠ 0 := by
      intro p hp
      obtain ⟨z, rfl⟩ := (mem_tateD_inr_source τ).mp hp.1
      rw [tateZn_neck]
      exact neck_ne_zero τ z
    exact continuousOn_const.mul (frameCore_continuousOn τ (tateDelta τ) k hF hFs hU hU0)

/-! ### Squares: `tateFrame² = dz_a/dζ_k` -/

theorem mem_tateComb_transition_source (τ : Parameter)
    (α β : (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool)) {p : Fiber tateBase τ}
    (hp : p ∈ (tateCombChart τ α).source ∩ (tateCombChart τ β).source) :
    tateCombChart τ α p ∈ (transition (tateCombChart τ) α β).source := by
  refine ⟨(tateCombChart τ α).map_source hp.1, ?_⟩
  change (tateCombChart τ α).symm (tateCombChart τ α p) ∈ (tateCombChart τ β).source
  rw [(tateCombChart τ α).left_inv hp.1]
  exact hp.2

theorem tateComb_transition_apply (τ : Parameter)
    (α β : (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool)) {p : Fiber tateBase τ}
    (hp : p ∈ (tateCombChart τ α).source) :
    transition (tateCombChart τ) α β (tateCombChart τ α p) = tateCombChart τ β p := by
  change tateCombChart τ β ((tateCombChart τ α).symm (tateCombChart τ α p)) = _
  rw [(tateCombChart τ α).left_inv hp]

/-- `dζ_k/dz = 1/(2πi z)` in the reference chart `chartN`. -/
theorem tateComb_deriv_Nref (τ : Parameter) (k : Bool × Bool) {p : Fiber tateBase τ}
    (hp : p ∈ (tateD τ (.inl tateNref)).source ∩ (tateChart τ k).source) :
    deriv (transition (tateCombChart τ) (.inl (.inl tateNref)) (.inr k)) (tateZN τ p) =
      1 / (2 * π * Complex.I * tateZN τ p) := by
  obtain ⟨x, -, rfl⟩ := (mem_tateD_inl_source τ tateNref).mp hp.1
  have hz := mem_tateComb_transition_source τ (.inl (.inl tateNref)) (.inr k) hp
  change deriv ((tateD τ (.inl tateNref)).symm.trans (tateChart τ k))
    (tateD τ (.inl tateNref) (exteriorInclusion tateBase τ x)) = _
  change tateD τ (.inl tateNref) (exteriorInclusion tateBase τ x) ∈
    ((tateD τ (.inl tateNref)).symm.trans (tateChart τ k)).source at hz
  rw [tateZN]
  rw [tateD_Nref_eq_fiberChart τ x] at hz ⊢
  exact (tate_fiberChart_transition_hasDerivAt τ k (.inl x) hz).deriv

/-- `dζ_k/dz₁ = 1/(2πi z₁)` in the neck chart. -/
theorem tateComb_deriv_neck (τ : Parameter) (k : Bool × Bool) {p : Fiber tateBase τ}
    (hp : p ∈ (tateD τ (.inr ())).source ∩ (tateChart τ k).source) :
    deriv (transition (tateCombChart τ) (.inl (.inr ())) (.inr k)) (tateZn τ p) =
      1 / (2 * π * Complex.I * tateZn τ p) := by
  have hz := mem_tateComb_transition_source τ (.inl (.inr ())) (.inr k) hp
  exact (tate_fiberChart_transition_hasDerivAt τ k (.inr ()) hz).deriv

theorem tateExtFrame_sq (τ : Parameter) (k : Bool × Bool) {p : Fiber tateBase τ}
    (hp : p ∈ (tateD τ (.inl tateNref)).source ∩ (tateChart τ k).source) :
    tateExtFrame τ k p ^ 2 = 2 * π * Complex.I * tateZN τ p := by
  obtain ⟨x, -, rfl⟩ := (mem_tateD_inl_source τ tateNref).mp hp.1
  rw [tateExtFrame, mul_pow, extFrameConst_sq, frameCore_sq τ _ k ((mem_tateChart_source τ k).mp hp.2)
    (by rw [tateZN_exterior]; exact mul_ne_zero two_ne_zero (extCoord_ne_zero x))
    (by rw [tateZN_exterior, tateMap_exterior])]
  ring

theorem tateNeckFrame_sq (τ : Parameter) (k : Bool × Bool) {p : Fiber tateBase τ}
    (hp : p ∈ (tateD τ (.inr ())).source ∩ (tateChart τ k).source) :
    tateNeckFrame τ k p ^ 2 = 2 * π * Complex.I * tateZn τ p := by
  obtain ⟨z, rfl⟩ := (mem_tateD_inr_source τ).mp hp.1
  rw [tateNeckFrame, mul_pow, neckFrameConst_sq, frameCore_sq τ _ k ((mem_tateChart_source τ k).mp hp.2)
    (by rw [tateZn_neck]; exact neck_ne_zero τ z) (by rw [tateZn_neck, tateMap_neck])]

/-- From `dζ/dz = 1/(2πi z)` to `dz/dζ = 2πi z`. -/
theorem tateComb_deriv_back (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool)
    {p : Fiber tateBase τ} (hp : p ∈ (tateD τ a).source ∩ (tateChart τ k).source) {w : ℂ}
    (hw : w ≠ 0)
    (h : deriv (transition (tateCombChart τ) (.inl a) (.inr k)) (tateD τ a p) = 1 / w) :
    deriv (transition (tateCombChart τ) (.inr k) (.inl a)) (tateChart τ k p) = w := by
  have hz := mem_tateComb_transition_source τ (.inl a) (.inr k) hp
  have hi := transition_deriv_inverse (tateCombChart τ) (tateCombChart_holo τ) (.inl a) (.inr k) hz
  rw [tateComb_transition_apply τ (.inl a) (.inr k) hp.1] at hi
  change deriv (transition (tateCombChart τ) (.inr k) (.inl a)) (tateChart τ k p) *
    deriv (transition (tateCombChart τ) (.inl a) (.inr k)) (tateD τ a p) = 1 at hi
  rw [h] at hi
  field_simp at hi
  exact hi

/-- **`tateFrame² = dz_a/dζ_k`.** -/
theorem tateFrame_sq (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool)
    {p : Fiber tateBase τ} (hp : p ∈ (tateD τ a).source ∩ (tateChart τ k).source) :
    tateFrame τ a k p ^ 2 =
      deriv (transition (tateCombChart τ) (.inr k) (.inl a)) (tateChart τ k p) := by
  cases a with
  | inl i =>
    have hN : p ∈ (tateD τ (.inl tateNref)).source := tateD_inl_source_subset τ i hp.1
    have hNk : p ∈ (tateD τ (.inl tateNref)).source ∩ (tateChart τ k).source := ⟨hN, hp.2⟩
    have hz0 : tateZN τ p ≠ 0 := by
      obtain ⟨x, -, rfl⟩ := (mem_tateD_inl_source τ i).mp hp.1
      rw [tateZN_exterior]
      exact extCoord_ne_zero x
    have hback := tateComb_deriv_back τ (.inl tateNref) k hNk
      (mul_ne_zero two_pi_I_ne_zero hz0) (tateComb_deriv_Nref τ k hNk)
    have hc := transition_deriv_cocycle (tateCombChart τ) (tateCombChart_holo τ) (.inr k)
      (.inl (.inl tateNref)) (.inl (.inl i))
      (mem_tateComb_transition_source τ (.inr k) (.inl (.inl tateNref)) ⟨hp.2, hN⟩)
      (mem_tateComb_transition_source τ (.inr k) (.inl (.inl i)) ⟨hp.2, hp.1⟩)
    rw [tateComb_transition_apply τ (.inr k) (.inl (.inl tateNref)) hp.2] at hc
    change deriv (transition (tateCombChart τ) (.inr k) (.inl (.inl i))) (tateChart τ k p) =
      deriv (transition (tateD τ) (.inl tateNref) (.inl i)) (tateD τ (.inl tateNref) p) *
        deriv (transition (tateCombChart τ) (.inr k) (.inl (.inl tateNref))) (tateChart τ k p) at hc
    have hsq := (tateFiberSpin τ).square (.inl i) (.inl tateNref) p ⟨hp.1, hN⟩
    change _ = deriv (transition (tateD τ) (.inl tateNref) (.inl i)) (tateD τ (.inl tateNref) p) at hsq
    rw [hc, ← hsq, hback]
    change ((tateFiberSpin τ).change (.inl i) (.inl tateNref) p * tateExtFrame τ k p) ^ 2 = _
    rw [mul_pow, tateExtFrame_sq τ k hNk]
  | inr u =>
    cases u
    have hz0 : tateZn τ p ≠ 0 := by
      obtain ⟨z, rfl⟩ := (mem_tateD_inr_source τ).mp hp.1
      rw [tateZn_neck]
      exact neck_ne_zero τ z
    rw [tateComb_deriv_back τ (.inr ()) k hp (mul_ne_zero two_pi_I_ne_zero hz0)
      (tateComb_deriv_neck τ k hp)]
    exact tateNeckFrame_sq τ k hp

/-- The inverse direction: `tateFrame⁻² = dζ_k/dz_a`. -/
theorem tateFrame_inv_sq (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool)
    {p : Fiber tateBase τ} (hp : p ∈ (tateD τ a).source ∩ (tateChart τ k).source) :
    (tateFrame τ a k p)⁻¹ ^ 2 =
      deriv (transition (tateCombChart τ) (.inl a) (.inr k)) (tateD τ a p) := by
  have hz := mem_tateComb_transition_source τ (.inl a) (.inr k) hp
  have hi := transition_deriv_inverse (tateCombChart τ) (tateCombChart_holo τ) (.inl a) (.inr k) hz
  rw [tateComb_transition_apply τ (.inl a) (.inr k) hp.1] at hi
  change deriv (transition (tateCombChart τ) (.inr k) (.inl a)) (tateChart τ k p) *
    deriv (transition (tateCombChart τ) (.inl a) (.inr k)) (tateD τ a p) = 1 at hi
  rw [← tateFrame_sq τ a k hp] at hi
  have hne := tateFrame_ne_zero τ a k hp.1
  rw [inv_pow, eq_comm]
  exact eq_inv_of_mul_eq_one_right hi

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
