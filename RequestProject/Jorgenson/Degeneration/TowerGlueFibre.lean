module

public import RequestProject.Jorgenson.Degeneration.TowerGlueAnnulus
public import RequestProject.Jorgenson.Degeneration.TowerGlueCutoff
public import RequestProject.Jorgenson.Degeneration.TowerIntersectionSpike1
public import RequestProject.Jorgenson.Degeneration.FibreMarkingCoreLoop
public import RequestProject.Jorgenson.Degeneration.FibreMarkingExterior
public import RequestProject.Jorgenson.Degeneration.PlumbingDifferentialOverlap
public import RequestProject.Jorgenson.Degeneration.LiftCompletionExtend
public import RequestProject.Jorgenson.Degeneration.PlumbingCompactness
public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingCycle

/-!
# Tower gluing (N5, N6): (S1) on the plumbing fibre from (S1) on the base
-/

@[expose] public noncomputable section

open Set Complex Filter Metric TopologicalSpace
open scoped Topology ContDiff

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.TowerGlue

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.FibreMarking ArithCoh.Jorgenson.Degeneration.LiftCompletion
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

universe u

/-! ### Segments -/

/-- **FTC along a segment** with a primitive along the curve. -/
theorem segment_ftc {a : ℂ → ℂ →L[ℝ] ℝ} {s : Set ℂ} (ha : ContinuousOn a s) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) s) {F : ℂ → ℝ}
    (hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasFDerivAt F (a (γ t)) (γ t)) :
    ∫ t in (0 : ℝ)..1, a (γ t) (deriv γ t) = F (γ 1) - F (γ 0) := by
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hi : IntervalIntegrable (fun t => a (γ t) (deriv γ t)) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable
      ((ha.comp hγ.continuous.continuousOn hmem).clm_apply hγ'.continuousOn)
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => F (γ t)) (a (γ t) (deriv γ t)) t := by
    intro t ht
    have := (hF t ht).comp_hasDerivAt t ((hγ.differentiable one_ne_zero t).hasDerivAt)
    simpa using this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi

/-! ### The fibre charts -/

section Fibre

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}

theorem fib_inl_target (i : S.ι) :
    ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).target =
      ((openAtlas S R.exterior R.exterior_nonempty).chart i).target := rfl

theorem fib_inl_symm (i : S.ι) (w : ℂ) :
    ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).symm w =
      exteriorInclusion R τ (((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w) := rfl

theorem fib_inr_target :
    ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).target =
      (τ.neck : Set ℂ) :=
  Opens.openPartialHomeomorphSubtypeCoe_target _ τ.neck_nonempty

theorem fib_inr_symm {z : ℂ} (hz : z ∈ (τ.neck : Set ℂ)) :
    ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm z =
      neckInclusion R τ ⟨z, hz⟩ := by
  change neckInclusion R τ ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm z) = _
  congr 1
  apply Subtype.ext
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv
    (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hz)

/-- **The neck primitive**: a closed form with zero core period is exact on the neck. -/
theorem exists_neckPrimitive
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hα : α.IsClosedForm)
    (hcore : α.chainPeriod (coreChartChain R τ S hcharts hfirst hsecond) = 0) :
    ∃ ψ : ℂ → ℝ, NeckSmooth τ ψ ∧
      ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z := by
  have hT : ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inr ())).target = annulus ‖τ.value‖ 1 := fib_inr_target
  have hsm : ContDiffOn ℝ ∞ (α.coeff (Sum.inr ())) (annulus ‖τ.value‖ 1) := hT ▸ α.smooth _
  have hdiff : DifferentiableOn ℝ (α.coeff (Sum.inr ())) (annulus ‖τ.value‖ 1) :=
    hsm.differentiableOn (by simp)
  have hcl : ∀ z ∈ annulus ‖τ.value‖ 1, ∀ u v,
      fderiv ℝ (α.coeff (Sum.inr ())) z u v = fderiv ℝ (α.coeff (Sum.inr ())) z v u :=
    fun z hz u v => hα (Sum.inr ()) z (hT ▸ hz) u v
  have hper : ∫ t in (0 : ℝ)..1, α.coeff (Sum.inr ()) (circ τ.coreRadius t)
      (circ τ.coreRadius t * ((2 * Real.pi : ℝ) * I)) = 0 := by
    have h : α.chainPeriod (coreChartChain R τ S hcharts hfirst hsecond) =
        ∫ t in (0 : ℝ)..1, α.coeff (Sum.inr ()) (circ τ.coreRadius t)
          (circ τ.coreRadius t * ((2 * Real.pi : ℝ) * I)) := by
      unfold SmoothRealForm.chainPeriod
      rw [Fin.sum_univ_one]
      refine intervalIntegral.integral_congr (μ := MeasureTheory.volume) fun t _ => ?_
      change α.coeff (Sum.inr ()) (corePoint τ t) (deriv (corePoint τ) t) = _
      rw [corePoint_deriv, corePoint_eq]
      rfl
    rw [← h, hcore]
  obtain ⟨ψ, hψ⟩ := exists_primitive_annulus (norm_pos_iff.mpr τ.nonzero) hdiff hcl
    ⟨τ.norm_lt_coreRadius, by linarith [τ.coreRadius_lt_quarter]⟩ hper
  refine ⟨ψ, ?_, hψ⟩
  have hopen : IsOpen (annulus ‖τ.value‖ 1) := isOpen_annulus _ _
  refine (contDiffOn_infty_iff_fderiv_of_isOpen hopen).2
    ⟨fun z hz => (hψ z hz).differentiableAt.differentiableWithinAt, ?_⟩
  exact hsm.congr fun z hz => (hψ z hz).fderiv

/-- The fibre transition from an exterior chart to the neck chart, read through the overlap. -/
theorem fib_cross_equiv (i : S.ι) :
    transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)
      (Sum.inr ()) ≈ differentialReadTransition R τ S i :=
  OpenGluing.cross_lift_transition (overlap R τ) ((S.chart i).subtypeRestr R.exterior_nonempty)
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)

theorem fib_cross_source (i : S.ι) {w : ℂ}
    (hw : w ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target)
    (hx : ((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w ∈ (overlap R τ).source) :
    w ∈ (transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)
      (Sum.inr ())).source := by
  rw [(fib_cross_equiv i).1]
  refine ⟨hw, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
  exact ⟨hx, by simp⟩

theorem fib_cross_eventually (i : S.ι) {w : ℂ}
    (hw : w ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target)
    (hx : ((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w ∈ (overlap R τ).source) :
    (transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)
      (Sum.inr ()) : ℂ → ℂ) =ᶠ[𝓝 w] differentialReadTransition R τ S i := by
  have hs := fib_cross_source (hcharts := hcharts) (hfirst := hfirst) (hsecond := hsecond) i hw hx
  filter_upwards [(transition _ _ _).open_source.mem_nhds hs] with w' hw'
  exact (fib_cross_equiv i).2 hw'

theorem differentialRead_apply (i : S.ι) (w : ℂ) :
    differentialReadTransition R τ S i w =
      ((overlap R τ (((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w) : τ.neck) : ℂ) :=
  rfl

/-- On the first branch the fibre transition is the first marked coordinate. -/
theorem fib_cross_first (i : S.ι) {w : ℂ}
    (hw : w ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target)
    (hx : ((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w ∈ (firstBranch R τ).source) :
    (transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)
      (Sum.inr ()) : ℂ → ℂ) =ᶠ[𝓝 w] fun w' => R.first ((S.chart i).symm w') := by
  set f := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hx' : f.symm w ∈ (overlap R τ).source := by rw [overlap_source]; exact Or.inl hx
  have hm : ∀ᶠ w' in 𝓝 w, w' ∈ f.target ∩ f.symm ⁻¹' (firstBranch R τ).source :=
    (f.isOpen_inter_preimage_symm (firstBranch R τ).open_source).mem_nhds ⟨hw, hx⟩
  filter_upwards [fib_cross_eventually (hcharts := hcharts) (hfirst := hfirst)
    (hsecond := hsecond) i hw hx', hm] with w' h1 h2
  rw [h1, differentialRead_apply, overlap_first R τ _ h2.2, firstBranch_apply R τ _ h2.2,
    openChart_symm_val S R.exterior R.exterior_nonempty i h2.1]

/-- On the second branch the fibre transition is `τ / u`, `u` the second marked coordinate. -/
theorem fib_cross_second (i : S.ι) {w : ℂ}
    (hw : w ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target)
    (hx : ((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w ∈
      (secondBranch R τ).source) :
    (transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)
      (Sum.inr ()) : ℂ → ℂ) =ᶠ[𝓝 w] fun w' => τ.value / R.second ((S.chart i).symm w') := by
  set f := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hx' : f.symm w ∈ (overlap R τ).source := by rw [overlap_source]; exact Or.inr hx
  have hm : ∀ᶠ w' in 𝓝 w, w' ∈ f.target ∩ f.symm ⁻¹' (secondBranch R τ).source :=
    (f.isOpen_inter_preimage_symm (secondBranch R τ).open_source).mem_nhds ⟨hw, hx⟩
  filter_upwards [fib_cross_eventually (hcharts := hcharts) (hfirst := hfirst)
    (hsecond := hsecond) i hw hx', hm] with w' h1 h2
  rw [h1, differentialRead_apply, overlap_second R τ _ h2.2, secondBranch_apply R τ _ h2.2,
    openChart_symm_val S R.exterior R.exterior_nonempty i h2.1]

/-- **Exterior coefficients through a neck primitive.** If near `w` a function `g` is `ψ ∘ T`
(`T` the fibre transition to the neck chart, `ψ` a neck primitive of `α`), then the exterior
coefficient of `α` at `w` is `dg`. -/
theorem coeff_inl_eq_fderiv
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    {ψ : ℂ → ℝ} (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    {i : S.ι} {w : ℂ}
    (hw : w ∈ (transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inl i) (Sum.inr ())).source) {g : ℂ → ℝ}
    (hg : g =ᶠ[𝓝 w] ψ ∘ transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inl i) (Sum.inr ())) :
    α.coeff (Sum.inl i) w = fderiv ℝ g w := by
  have hTw : transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inl i) (Sum.inr ()) w ∈ (τ.neck : Set ℂ) := by
    have h := ((transition _ _ _).map_source hw).1
    rwa [fib_inr_target] at h
  have hTd := transition_hasDerivAt _ (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).holo
    (Sum.inl i) (Sum.inr ()) hw
  rw [hg.fderiv_eq, ((hψ _ hTw).comp w (hTd.differentiableAt.restrictScalars ℝ).hasFDerivAt).fderiv,
    fderiv_eq_deriv_smul_one' hTd.differentiableAt]
  exact α.cocycle (Sum.inl i) (Sum.inr ()) w hw

end Fibre

/-! ### Descending the form to the base -/

section Descend

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}
  {e₁ e₂ : S.ι}

open scoped Classical in
variable (R τ) in
/-- The function on the base whose differential is the descended form near the two disks. -/
def gL (ψ : ℂ → ℝ) (x : X) : ℝ :=
  if x ∈ R.first.source then capOuter τ ψ (R.first x)
  else if x ∈ R.second.source then capInner τ ψ (R.second x) else 0

variable (R) in
/-- The open unit disk of the first marked chart. -/
def reg₁ : Set X := R.first.source ∩ R.first ⁻¹' ball 0 1

variable (R) in
/-- The open unit disk of the second marked chart. -/
def reg₂ : Set X := R.second.source ∩ R.second ⁻¹' ball 0 1

theorem isOpen_reg₁ : IsOpen (reg₁ R) := R.first.isOpen_inter_preimage isOpen_ball

theorem isOpen_reg₂ : IsOpen (reg₂ R) := R.second.isOpen_inter_preimage isOpen_ball

/-- Every point outside the exterior lies in one of the two unit disks. -/
theorem mem_reg_of_not_exterior {x : X} (hx : x ∉ (R.exterior : Set X)) : x ∈ reg₁ R ∪ reg₂ R := by
  have h : x ∈ deletedDisk R.first ∪ deletedDisk R.second := by
    by_contra h'
    exact hx h'
  rcases h with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · have hzt := quarter_disk_subset R.first_disk hz
    refine Or.inl ⟨R.first.map_target hzt, ?_⟩
    simp only [mem_preimage, R.first.right_inv hzt, mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith
  · have hzt := quarter_disk_subset R.second_disk hz
    refine Or.inr ⟨R.second.map_target hzt, ?_⟩
    simp only [mem_preimage, R.second.right_inv hzt, mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith

theorem gL_eventually_first {ψ : ℂ → ℝ} {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ R.first.source) :
    (gL R τ ψ ∘ (S.chart i).symm) =ᶠ[𝓝 w]
      fun w' => capOuter τ ψ (R.first ((S.chart i).symm w')) := by
  filter_upwards [((S.chart i).isOpen_inter_preimage_symm R.first.open_source).mem_nhds
    ⟨hw, hx⟩] with w' hw'
  have h1 : (S.chart i).symm w' ∈ R.first.source := hw'.2
  simp only [Function.comp_apply, gL]
  rw [if_pos h1]

theorem gL_eventually_second {ψ : ℂ → ℝ} {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ R.second.source) :
    (gL R τ ψ ∘ (S.chart i).symm) =ᶠ[𝓝 w]
      fun w' => capInner τ ψ (R.second ((S.chart i).symm w')) := by
  filter_upwards [((S.chart i).isOpen_inter_preimage_symm R.second.open_source).mem_nhds
    ⟨hw, hx⟩] with w' hw'
  have h1 : (S.chart i).symm w' ∈ R.second.source := hw'.2
  simp only [Function.comp_apply, gL]
  rw [if_neg (disjoint_right.mp R.disjoint h1), if_pos h1]

theorem first_comp_symm (he₁ : S.chart e₁ = R.first) (i : S.ι) :
    (fun w => R.first ((S.chart i).symm w)) = transition S.chart i e₁ := by
  funext w
  change R.first ((S.chart i).symm w) = S.chart e₁ ((S.chart i).symm w)
  rw [he₁]

theorem second_comp_symm (he₂ : S.chart e₂ = R.second) (i : S.ι) :
    (fun w => R.second ((S.chart i).symm w)) = transition S.chart i e₂ := by
  funext w
  change R.second ((S.chart i).symm w) = S.chart e₂ ((S.chart i).symm w)
  rw [he₂]

theorem transition_contDiffAt {i j : S.ι} {w : ℂ} (hw : w ∈ (transition S.chart i j).source) :
    ContDiffAt ℝ ∞ (transition S.chart i j) w :=
  (((groupoid_contDiff (S.holo i j)).contDiffAt
    ((transition S.chart i j).open_source.mem_nhds hw))).restrict_scalars ℝ

theorem contDiffAt_gL (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    {ψ : ℂ → ℝ} (hψs : NeckSmooth τ ψ) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ reg₁ R ∪ reg₂ R) :
    ContDiffAt ℝ ∞ (gL R τ ψ ∘ (S.chart i).symm) w := by
  rcases hx with hx | hx
  · have hsrc : w ∈ (transition S.chart i e₁).source := ⟨hw, by rw [he₁]; exact hx.1⟩
    have hT := transition_contDiffAt hsrc
    have hn : ‖transition S.chart i e₁ w‖ < 1 := by
      rw [← first_comp_symm he₁]; simpa [mem_ball_zero_iff] using hx.2
    have h := (contDiffAt_capOuter hψs hn).comp w hT
    refine h.congr_of_eventuallyEq ?_
    have h2 := gL_eventually_first (τ := τ) (ψ := ψ) hw hx.1
    have h3 : (fun w' => capOuter τ ψ (R.first ((S.chart i).symm w'))) =
        capOuter τ ψ ∘ transition S.chart i e₁ := by
      rw [← first_comp_symm he₁]; rfl
    exact h3 ▸ h2
  · have hsrc : w ∈ (transition S.chart i e₂).source := ⟨hw, by rw [he₂]; exact hx.1⟩
    have hT := transition_contDiffAt hsrc
    have hn : ‖transition S.chart i e₂ w‖ < 1 := by
      rw [← second_comp_symm he₂]; simpa [mem_ball_zero_iff] using hx.2
    have h := (contDiffAt_capInner hψs hn).comp w hT
    refine h.congr_of_eventuallyEq ?_
    have h2 := gL_eventually_second (τ := τ) (ψ := ψ) hw hx.1
    have h3 : (fun w' => capInner τ ψ (R.second ((S.chart i).symm w'))) =
        capInner τ ψ ∘ transition S.chart i e₂ := by
      rw [← second_comp_symm he₂]; rfl
    exact h3 ▸ h2

theorem first_comp_symm_continuousAt (he₁ : S.chart e₁ = R.first) {i : S.ι} {w : ℂ}
    (hw : w ∈ (S.chart i).target) (hx : (S.chart i).symm w ∈ R.first.source) :
    ContinuousAt (fun w' => R.first ((S.chart i).symm w')) w := by
  rw [first_comp_symm he₁]
  exact (transition_contDiffAt (show w ∈ (transition S.chart i e₁).source from
    ⟨hw, by rw [he₁]; exact hx⟩)).continuousAt

theorem second_comp_symm_continuousAt (he₂ : S.chart e₂ = R.second) {i : S.ι} {w : ℂ}
    (hw : w ∈ (S.chart i).target) (hx : (S.chart i).symm w ∈ R.second.source) :
    ContinuousAt (fun w' => R.second ((S.chart i).symm w')) w := by
  rw [second_comp_symm he₂]
  exact (transition_contDiffAt (show w ∈ (transition S.chart i e₂).source from
    ⟨hw, by rw [he₂]; exact hx⟩)).continuousAt

/-- **On the exterior the fibre form is `d gL`** near the two disks. -/
theorem coeff_inl_eq_fderiv_gL (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    {ψ : ℂ → ℝ} (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hxE : (S.chart i).symm w ∈ (R.exterior : Set X)) (hx : (S.chart i).symm w ∈ reg₁ R ∪ reg₂ R) :
    α.coeff (Sum.inl i) w = fderiv ℝ (gL R τ ψ ∘ (S.chart i).symm) w := by
  set f := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hwf : w ∈ f.target := (mem_openAtlas_target _).2 ⟨hw, hxE⟩
  have hval : ((f.symm w : R.exterior) : X) = (S.chart i).symm w :=
    openChart_symm_val S R.exterior R.exterior_nonempty i hwf
  rcases hx with hx | hx
  · have hb : f.symm w ∈ (firstBranch R τ).source :=
      firstBranch_mem_source R τ _ (by rw [hval]; exact hx.1)
        (by rw [hval]; simpa [mem_ball_zero_iff] using hx.2)
    have hov : f.symm w ∈ (overlap R τ).source := by rw [overlap_source]; exact Or.inl hb
    have hs := fib_cross_source (hcharts := hcharts) (hfirst := hfirst) (hsecond := hsecond)
      i hwf hov
    apply coeff_inl_eq_fderiv α hψ hs
    have hF := fib_cross_first (hcharts := hcharts) (hfirst := hfirst) (hsecond := hsecond)
      i hwf hb
    have h1 := gL_eventually_first (τ := τ) (ψ := ψ) hw hx.1
    have hq : 1 / 4 < ‖R.first ((S.chart i).symm w)‖ := by
      rw [← hval]; exact R.exterior_norm_first _ (by rw [hval]; exact hx.1)
    have h2 := (capOuter_eventuallyEq (τ := τ) (ψ := ψ) hq).comp_tendsto
      (first_comp_symm_continuousAt he₁ hw hx.1)
    exact h1.trans (h2.trans (hF.symm.fun_comp ψ))
  · have hb : f.symm w ∈ (secondBranch R τ).source :=
      secondBranch_mem_source R τ _ (by rw [hval]; exact hx.1)
        (by rw [hval]; simpa [mem_ball_zero_iff] using hx.2)
    have hov : f.symm w ∈ (overlap R τ).source := by rw [overlap_source]; exact Or.inr hb
    have hs := fib_cross_source (hcharts := hcharts) (hfirst := hfirst) (hsecond := hsecond)
      i hwf hov
    apply coeff_inl_eq_fderiv α hψ hs
    have hF := fib_cross_second (hcharts := hcharts) (hfirst := hfirst) (hsecond := hsecond)
      i hwf hb
    have h1 := gL_eventually_second (τ := τ) (ψ := ψ) hw hx.1
    have hq : 1 / 4 < ‖R.second ((S.chart i).symm w)‖ := by
      rw [← hval]; exact R.exterior_norm_second _ (by rw [hval]; exact hx.1)
    have h2 := (capInner_eventuallyEq (τ := τ) (ψ := ψ) hq).comp_tendsto
      (second_comp_symm_continuousAt he₂ hw hx.1)
    exact h1.trans (h2.trans (hF.symm.fun_comp ψ))

open scoped Classical in
variable (R) in
/-- The chart coefficients of the descended form: the fibre form on the exterior, `d gL` on the
two disks. -/
def coeffL (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (ψ : ℂ → ℝ) (i : S.ι) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  if (S.chart i).symm w ∈ (R.exterior : Set X) then α.coeff (Sum.inl i) w
  else fderiv ℝ (gL R τ ψ ∘ (S.chart i).symm) w

variable (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
  {ψ : ℂ → ℝ}

theorem coeffL_of_ext {i : S.ι} {w : ℂ} (hxE : (S.chart i).symm w ∈ (R.exterior : Set X)) :
    coeffL R α ψ i w = α.coeff (Sum.inl i) w := by
  rw [coeffL, if_pos hxE]

theorem coeffL_eventually_ext {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hxE : (S.chart i).symm w ∈ (R.exterior : Set X)) :
    coeffL R α ψ i =ᶠ[𝓝 w] α.coeff (Sum.inl i) := by
  filter_upwards [((S.chart i).isOpen_inter_preimage_symm R.exterior.isOpen).mem_nhds
    ⟨hw, hxE⟩] with w' hw'
  exact coeffL_of_ext α hw'.2

theorem coeffL_eventually_reg (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ reg₁ R ∪ reg₂ R) :
    coeffL R α ψ i =ᶠ[𝓝 w] fderiv ℝ (gL R τ ψ ∘ (S.chart i).symm) := by
  filter_upwards [((S.chart i).isOpen_inter_preimage_symm (isOpen_reg₁.union isOpen_reg₂)).mem_nhds
    ⟨hw, hx⟩] with w' hw'
  by_cases hxE : (S.chart i).symm w' ∈ (R.exterior : Set X)
  · rw [coeffL_of_ext α hxE]
    exact coeff_inl_eq_fderiv_gL he₁ he₂ α hψ hw'.1 hxE hw'.2
  · rw [coeffL, if_neg hxE]

theorem contDiffAt_coeffL (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target) :
    ContDiffAt ℝ ∞ (coeffL R α ψ i) w := by
  by_cases hxE : (S.chart i).symm w ∈ (R.exterior : Set X)
  · have hwf : w ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target :=
      (mem_openAtlas_target _).2 ⟨hw, hxE⟩
    have h := (α.smooth (Sum.inl i)).contDiffAt
      (((openAtlas S R.exterior R.exterior_nonempty).chart i).open_target.mem_nhds hwf)
    exact h.congr_of_eventuallyEq (coeffL_eventually_ext α hw hxE)
  · have hx := mem_reg_of_not_exterior hxE
    have h := (contDiffAt_gL he₁ he₂ hψs hw hx).fderiv_right (m := ∞) le_rfl
    exact h.congr_of_eventuallyEq (coeffL_eventually_reg α he₁ he₂ hψ hw hx)

theorem coeffL_closed (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hα : α.IsClosedForm)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target) (v v' : ℂ) :
    fderiv ℝ (coeffL R α ψ i) w v v' = fderiv ℝ (coeffL R α ψ i) w v' v := by
  by_cases hxE : (S.chart i).symm w ∈ (R.exterior : Set X)
  · have hwf : w ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target :=
      (mem_openAtlas_target _).2 ⟨hw, hxE⟩
    rw [(coeffL_eventually_ext α hw hxE).fderiv_eq]
    exact hα (Sum.inl i) w hwf v v'
  · have hx := mem_reg_of_not_exterior hxE
    rw [(coeffL_eventually_reg α he₁ he₂ hψ hw hx).fderiv_eq]
    exact (contDiffAt_gL he₁ he₂ hψs hw hx).isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out) v v'

theorem coeffL_cocycle (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψs : NeckSmooth τ ψ) (i j : S.ι) (w : ℂ) (hw : w ∈ (transition S.chart i j).source) :
    coeffL R α ψ i w = (coeffL R α ψ j (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
  set T := transition S.chart i j
  have hx' : (S.chart j).symm (T w) = (S.chart i).symm w := (S.chart j).left_inv hw.2
  have hTw : T w ∈ (S.chart j).target := (T.map_source hw).1
  by_cases hxE : (S.chart i).symm w ∈ (R.exterior : Set X)
  · rw [coeffL_of_ext α hxE, coeffL_of_ext α (by rw [hx']; exact hxE)]
    set O := transition (openAtlas S R.exterior R.exterior_nonempty).chart i j
    set V := (S.chart i).target ∩ (S.chart i).symm ⁻¹' (R.exterior : Set X)
    have heq : O ≈ T.restr V :=
      (S.chart i).subtypeRestr_symm_trans_subtypeRestr R.exterior_nonempty (S.chart j)
    have hV : IsOpen V := (S.chart i).isOpen_inter_preimage_symm R.exterior.isOpen
    have hr : w ∈ O.source := by
      rw [heq.1, OpenPartialHomeomorph.restr_source, hV.interior_eq]
      exact ⟨hw, hw.1, hxE⟩
    have hev : (O : ℂ → ℂ) =ᶠ[𝓝 w] T := by
      filter_upwards [O.open_source.mem_nhds hr] with w' hw'
      exact heq.2 hw'
    have hPO := exteriorTransition_eq R τ S hcharts hfirst hsecond i j
    have hrP : w ∈ (transition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
        (Sum.inl i) (Sum.inl j)).source := by rw [hPO]; exact hr
    have h := α.cocycle (Sum.inl i) (Sum.inl j) w hrP
    rw [hPO, hev.deriv_eq, heq.2 hr] at h
    exact h
  · have hx := mem_reg_of_not_exterior hxE
    rw [coeffL, if_neg hxE, coeffL, if_neg (by rw [hx']; exact hxE)]
    have hτ := transition_hasDerivAt S.chart S.holo i j hw
    have hg : DifferentiableAt ℝ (gL R τ ψ ∘ (S.chart j).symm) (T w) :=
      (contDiffAt_gL he₁ he₂ hψs hTw (by rw [hx']; exact hx)).differentiableAt (by simp)
    rw [(comp_symm_eventuallyEq_transition (gL R τ ψ) i j hw).fderiv_eq,
      ← fderiv_eq_deriv_smul_one' hτ.differentiableAt]
    exact fderiv_comp w hg (hτ.differentiableAt.restrictScalars ℝ)

variable (R) in
/-- **The descended form** on the base: the fibre form `α` on the exterior, and `d gL` on the
two unit disks, where `gL` is built from a neck primitive `ψ` of `α` cut off in the pure neck. -/
def descendForm (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) : SmoothRealForm S where
  coeff := coeffL R α ψ
  smooth _ := fun _ hw => (contDiffAt_coeffL α he₁ he₂ hψ hψs hw).contDiffWithinAt
  cocycle := coeffL_cocycle α he₁ he₂ hψs

theorem descendForm_isClosedForm (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hα : α.IsClosedForm)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) : (descendForm R α he₁ he₂ hψ hψs).IsClosedForm :=
  fun _ _ hw v v' => coeffL_closed α he₁ he₂ hα hψ hψs hw v v'

/-- **Periods of the descended form on exterior chains** are the fibre periods on the pushed
chains. -/
theorem chainPeriod_descendForm (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) {n : ℕ} (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n) :
    (descendForm R α he₁ he₂ hψ hψs).chainPeriod (toBaseChain S R.exterior R.exterior_nonempty C) =
      α.chainPeriod (exteriorChartChain τ hcharts hfirst hsecond C) := by
  unfold SmoothRealForm.chainPeriod
  refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t ht => ?_
  have hm := C.mem k ht
  have hxE : (S.chart (C.index k)).symm (C.curve k t) ∈ (R.exterior : Set X) :=
    ((mem_openAtlas_target _).1 hm).2
  change coeffL R α ψ (C.index k) (C.curve k t) (deriv (C.curve k) t) =
    α.coeff (Sum.inl (C.index k)) (C.curve k t) (deriv (C.curve k) t)
  rw [coeffL_of_ext α hxE]

end Descend

/-! ### Telescoping -/

theorem fin_sum_succ_sub_castSucc {n : ℕ} (s : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (s k.succ - s k.castSucc) = s (Fin.last n) - s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun k => s k.castSucc)
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-! ### Gluing the primitive -/

section Glue

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}
  {e₁ e₂ : S.ι}

open scoped Classical in
variable (R τ) in
/-- The glued function on the fibre: `G − c` on the exterior, `ψ` on the rest of the neck. -/
def glueFun (G : X → ℝ) (c : ℝ) (ψ : ℂ → ℝ) (p : Fiber R τ) : ℝ :=
  if h : ∃ x, exteriorInclusion R τ x = p then G (h.choose : X) - c
  else if h' : ∃ z, neckInclusion R τ z = p then ψ (h'.choose : ℂ) else 0

theorem glueFun_ext (G : X → ℝ) (c : ℝ) (ψ : ℂ → ℝ) (x : R.exterior) :
    glueFun R τ G c ψ (exteriorInclusion R τ x) = G x - c := by
  have h : ∃ x', exteriorInclusion R τ x' = exteriorInclusion R τ x := ⟨x, rfl⟩
  rw [glueFun, dif_pos h, (exterior_openEmbedding R τ).injective h.choose_spec]

theorem glueFun_neck_of_not (G : X → ℝ) (c : ℝ) (ψ : ℂ → ℝ) (z : τ.neck)
    (hz : ¬ ∃ x, exteriorInclusion R τ x = neckInclusion R τ z) :
    glueFun R τ G c ψ (neckInclusion R τ z) = ψ z := by
  have h : ∃ z', neckInclusion R τ z' = neckInclusion R τ z := ⟨z, rfl⟩
  rw [glueFun, dif_neg hz, dif_pos h, (neck_openEmbedding R τ).injective h.choose_spec]

/-- The constants of the base primitive on the two disks. -/
theorem base_const_first
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    {ψ : ℂ → ℝ} (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) {G : X → ℝ}
    (hG : ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (G ∘ (S.chart i).symm) ((descendForm R α he₁ he₂ hψ hψs).coeff i z) z)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    G (R.first.symm z) = G (R.first.symm 0) + capOuter τ ψ z := by
  have hball : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (S.chart e₁).target := fun w hw => by
    rw [he₁]; exact R.first_disk (ball_subset_closedBall hw)
  have hd : ∀ w ∈ ball (0 : ℂ) 1,
      HasFDerivAt (fun w => G (R.first.symm w) - capOuter τ ψ w) (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    have hwt := hball w hw
    have h1 := hG e₁ w hwt
    have hxr : (S.chart e₁).symm w ∈ reg₁ R := by
      have hwt' : w ∈ R.first.target := he₁ ▸ hwt
      refine ⟨by rw [he₁]; exact R.first.map_target hwt', ?_⟩
      simp only [mem_preimage, he₁, R.first.right_inv hwt']
      exact hw
    have hx : (S.chart e₁).symm w ∈ reg₁ R ∪ reg₂ R := Or.inl hxr
    have h2 : (descendForm R α he₁ he₂ hψ hψs).coeff e₁ w =
        fderiv ℝ (gL R τ ψ ∘ (S.chart e₁).symm) w :=
      (coeffL_eventually_reg α he₁ he₂ hψ hwt hx).self_of_nhds
    have h3 : (gL R τ ψ ∘ (S.chart e₁).symm) =ᶠ[𝓝 w] capOuter τ ψ := by
      have h := gL_eventually_first (R := R) (τ := τ) (ψ := ψ) hwt hxr.1
      filter_upwards [h, (S.chart e₁).open_target.mem_nhds hwt] with w' h' hw'
      rw [h']
      have hw'' : w' ∈ R.first.target := he₁ ▸ hw'
      simp only [he₁, R.first.right_inv hw'']
    rw [h2, h3.fderiv_eq] at h1
    have hco := (contDiffAt_capOuter hψs (mem_ball_zero_iff.mp hw)).differentiableAt
      (by simp)
    have h4 := h1.sub hco.hasFDerivAt
    rw [sub_self] at h4
    have hfun : (fun w => G (R.first.symm w) - capOuter τ ψ w) =
        (G ∘ (S.chart e₁).symm) - capOuter τ ψ := by
      funext w; simp [he₁]
    rw [hfun]
    exact h4
  have hc := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).fderiv) hz (mem_ball_self one_pos)
  simp only [capOuter_zero, sub_zero] at hc
  linarith

theorem base_const_second
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    {ψ : ℂ → ℝ} (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ) {G : X → ℝ}
    (hG : ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (G ∘ (S.chart i).symm) ((descendForm R α he₁ he₂ hψ hψs).coeff i z) z)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    G (R.second.symm z) = G (R.second.symm 0) + capInner τ ψ z := by
  have hball : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (S.chart e₂).target := fun w hw => by
    rw [he₂]; exact R.second_disk (ball_subset_closedBall hw)
  have hd : ∀ w ∈ ball (0 : ℂ) 1,
      HasFDerivAt (fun w => G (R.second.symm w) - capInner τ ψ w) (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    have hwt := hball w hw
    have h1 := hG e₂ w hwt
    have hxr : (S.chart e₂).symm w ∈ reg₂ R := by
      have hwt' : w ∈ R.second.target := he₂ ▸ hwt
      refine ⟨by rw [he₂]; exact R.second.map_target hwt', ?_⟩
      simp only [mem_preimage, he₂, R.second.right_inv hwt']
      exact hw
    have hx : (S.chart e₂).symm w ∈ reg₁ R ∪ reg₂ R := Or.inr hxr
    have h2 : (descendForm R α he₁ he₂ hψ hψs).coeff e₂ w =
        fderiv ℝ (gL R τ ψ ∘ (S.chart e₂).symm) w :=
      (coeffL_eventually_reg α he₁ he₂ hψ hwt hx).self_of_nhds
    have h3 : (gL R τ ψ ∘ (S.chart e₂).symm) =ᶠ[𝓝 w] capInner τ ψ := by
      have h := gL_eventually_second (R := R) (τ := τ) (ψ := ψ) hwt hxr.1
      filter_upwards [h, (S.chart e₂).open_target.mem_nhds hwt] with w' h' hw'
      rw [h']
      have hw'' : w' ∈ R.second.target := he₂ ▸ hw'
      simp only [he₂, R.second.right_inv hw'']
    rw [h2, h3.fderiv_eq] at h1
    have hco := (contDiffAt_capInner hψs (mem_ball_zero_iff.mp hw)).differentiableAt
      (by simp)
    have h4 := h1.sub hco.hasFDerivAt
    rw [sub_self] at h4
    have hfun : (fun w => G (R.second.symm w) - capInner τ ψ w) =
        (G ∘ (S.chart e₂).symm) - capInner τ ψ := by
      funext w; simp [he₂]
    rw [hfun]
    exact h4
  have hc := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).fderiv) hz (mem_ball_self one_pos)
  simp only [capInner_zero, sub_zero] at hc
  linarith

variable {G : X → ℝ} {c₁ c₂ : ℝ} {ψ : ℂ → ℝ}

/-- **Values of the base primitive at identified points.** -/
theorem ext_eq_neck_value
    (hc₁ : ∀ z ∈ ball (0 : ℂ) 1, G (R.first.symm z) = c₁ + capOuter τ ψ z)
    (hc₂ : ∀ z ∈ ball (0 : ℂ) 1, G (R.second.symm z) = c₂ + capInner τ ψ z)
    {x : R.exterior} {z : τ.neck} (h : exteriorInclusion R τ x = neckInclusion R τ z) :
    ((x : X) ∈ R.first.source ∧ G x = c₁ + ψ z) ∨
      ((x : X) ∈ R.second.source ∧ G x = c₂ + ψ z ∧ ‖(z : ℂ)‖ < 1 / 4) := by
  obtain ⟨hs, he⟩ := (OpenGluing.left_eq_right (overlap R τ) x z).mp h
  rw [overlap_source] at hs
  rcases hs with hb | hb
  · left
    have hxs := firstBranch_source R τ x hb
    have hz : (z : ℂ) = R.first x := by rw [← he, overlap_first R τ x hb, firstBranch_apply R τ x hb]
    have hq := R.exterior_norm_first x hxs.1
    refine ⟨hxs.1, ?_⟩
    have h1 := hc₁ (R.first x) (mem_ball_zero_iff.mpr hxs.2)
    rw [R.first.left_inv hxs.1] at h1
    rw [h1, hz, (capOuter_eventuallyEq (τ := τ) (ψ := ψ) hq).self_of_nhds]
  · right
    have hxs := secondBranch_source R τ x hb
    have hz : (z : ℂ) = τ.value / R.second x := by
      rw [← he, overlap_second R τ x hb, secondBranch_apply R τ x hb]
    have hq := R.exterior_norm_second x hxs.1
    refine ⟨hxs.1, ?_, ?_⟩
    · have h1 := hc₂ (R.second x) (mem_ball_zero_iff.mpr hxs.2)
      rw [R.second.left_inv hxs.1] at h1
      rw [h1, hz, (capInner_eventuallyEq (τ := τ) (ψ := ψ) hq).self_of_nhds]
    · have hzt : z ∈ (secondBranch R τ).target := by
        rw [← he, overlap_second R τ x hb]
        exact (secondBranch R τ).map_source hb
      exact secondBranch_target_norm R τ z hzt

theorem glueFun_neck_outer
    (hc₁ : ∀ z ∈ ball (0 : ℂ) 1, G (R.first.symm z) = c₁ + capOuter τ ψ z)
    (hc₂ : ∀ z ∈ ball (0 : ℂ) 1, G (R.second.symm z) = c₂ + capInner τ ψ z)
    (z : τ.neck) (hz : 1 / 4 < ‖(z : ℂ)‖) :
    glueFun R τ G c₁ ψ (neckInclusion R τ z) = ψ z := by
  by_cases h : ∃ x, exteriorInclusion R τ x = neckInclusion R τ z
  · obtain ⟨x, hx⟩ := h
    rw [← hx, glueFun_ext]
    rcases ext_eq_neck_value hc₁ hc₂ hx with ⟨_, h1⟩ | ⟨_, _, h1⟩
    · linarith
    · linarith
  · exact glueFun_neck_of_not G c₁ ψ z h

theorem glueFun_neck_inner
    (hc₁ : ∀ z ∈ ball (0 : ℂ) 1, G (R.first.symm z) = c₁ + capOuter τ ψ z)
    (hc₂ : ∀ z ∈ ball (0 : ℂ) 1, G (R.second.symm z) = c₂ + capInner τ ψ z)
    (z : τ.neck) (hz : 1 / 4 < ‖τ.value / (z : ℂ)‖) :
    glueFun R τ G c₁ ψ (neckInclusion R τ z) = c₂ - c₁ + ψ z := by
  have hzt : τ.value / (z : ℂ) ∈ R.second.target :=
    R.second_disk (by simpa [mem_closedBall, dist_zero_right] using
      (inverse_coordinate_lt_one τ z).le)
  let x : R.exterior := ⟨R.second.symm (τ.value / z),
    R.second_outer_mem_exterior (R.second.map_target hzt) (by rw [R.second.right_inv hzt]; exact hz)⟩
  obtain ⟨hs, heq⟩ := (second_graph R τ x z).mpr rfl
  have hxz : exteriorInclusion R τ x = neckInclusion R τ z := by
    rw [glue_second R τ x hs, heq]
  rw [← hxz, glueFun_ext]
  rcases ext_eq_neck_value hc₁ hc₂ hxz with ⟨h1, _⟩ | ⟨_, h1, _⟩
  · exact absurd (R.second.map_target hzt) (disjoint_left.mp R.disjoint h1)
  · rw [h1]; ring

theorem glueFun_neck_of_eq
    (hc₁ : ∀ z ∈ ball (0 : ℂ) 1, G (R.first.symm z) = c₁ + capOuter τ ψ z)
    (hc₂ : ∀ z ∈ ball (0 : ℂ) 1, G (R.second.symm z) = c₂ + capInner τ ψ z)
    (hc : c₁ = c₂) (z : τ.neck) :
    glueFun R τ G c₁ ψ (neckInclusion R τ z) = ψ z := by
  by_cases h : ∃ x, exteriorInclusion R τ x = neckInclusion R τ z
  · obtain ⟨x, hx⟩ := h
    rw [← hx, glueFun_ext]
    rcases ext_eq_neck_value hc₁ hc₂ hx with ⟨_, h1⟩ | ⟨_, h1, _⟩
    · linarith
    · rw [h1, hc]; ring
  · exact glueFun_neck_of_not G c₁ ψ z h

theorem glueFun_hasFDerivAt_inl
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ)
    (hG : ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (G ∘ (S.chart i).symm) ((descendForm R α he₁ he₂ hψ hψs).coeff i z) z)
    (c : ℝ) (i : S.ι) {w : ℂ}
    (hw : w ∈ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).target) :
    HasFDerivAt (glueFun R τ G c ψ ∘
      ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).symm)
      (α.coeff (Sum.inl i) w) w := by
  have hw' := (mem_openAtlas_target _).1 hw
  have h1 := hG i w hw'.1
  change HasFDerivAt _ (coeffL R α ψ i w) w at h1
  rw [coeffL_of_ext α hw'.2] at h1
  refine (h1.sub_const c).congr_of_eventuallyEq ?_
  filter_upwards [((openAtlas S R.exterior R.exterior_nonempty).chart i).open_target.mem_nhds hw]
    with w' hw''
  simp only [Function.comp_apply, fib_inl_symm, glueFun_ext]
  rw [openChart_symm_val S R.exterior R.exterior_nonempty i hw'']

theorem glueFun_hasFDerivAt_inr
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hc₁ : ∀ z ∈ ball (0 : ℂ) 1, G (R.first.symm z) = c₁ + capOuter τ ψ z)
    (hc₂ : ∀ z ∈ ball (0 : ℂ) 1, G (R.second.symm z) = c₂ + capInner τ ψ z)
    (hc : c₁ = c₂) {w : ℂ}
    (hw : w ∈ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).target) :
    HasFDerivAt (glueFun R τ G c₁ ψ ∘
      ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm)
      (α.coeff (Sum.inr ()) w) w := by
  rw [fib_inr_target] at hw
  refine (hψ w hw).congr_of_eventuallyEq ?_
  filter_upwards [τ.neck.isOpen.mem_nhds hw] with w' hw'
  simp only [Function.comp_apply, fib_inr_symm hw']
  exact glueFun_neck_of_eq hc₁ hc₂ hc ⟨w', hw'⟩

/-- **The new B-period is the jump of the base primitive between the two disks.** -/
theorem chainPeriod_newLoop
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    (hψ : ∀ z ∈ (τ.neck : Set ℂ), HasFDerivAt ψ (α.coeff (Sum.inr ()) z) z)
    (hψs : NeckSmooth τ ψ)
    (hG : ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (G ∘ (S.chart i).symm) ((descendForm R α he₁ he₂ hψ hψs).coeff i z) z)
    (hc₁ : ∀ z ∈ ball (0 : ℂ) 1, G (R.first.symm z) = c₁ + capOuter τ ψ z)
    (hc₂ : ∀ z ∈ ball (0 : ℂ) 1, G (R.second.symm z) = c₂ + capInner τ ψ z)
    (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hbi : ∀ k : Fin b.len, ∃ i, b.chain.index k.castSucc = Sum.inl i)
    (hbl : b.chain.index (Fin.last b.len) = Sum.inr ())
    (hz₀ : 1 / 4 < ‖b.chain.curve (Fin.last b.len) 0‖)
    (hz₁ : 1 / 4 < ‖τ.value / b.chain.curve (Fin.last b.len) 1‖) :
    α.chainPeriod b.chain = c₁ - c₂ := by
  set Φ := glueFun R τ G c₁ ψ
  set pt : Fin (b.len + 1) → ℝ → Fiber R τ :=
    fun k t => ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (b.chain.index k)).symm (b.chain.curve k t) with hpt
  have hseg : ∀ k : Fin b.len,
      ∫ t in (0 : ℝ)..1, α.coeff (b.chain.index k.castSucc) (b.chain.curve k.castSucc t)
        (deriv (b.chain.curve k.castSucc) t) = Φ (pt k.castSucc 1) - Φ (pt k.castSucc 0) := by
    intro k
    obtain ⟨i, hi⟩ := hbi k
    have hmem := b.chain.mem k.castSucc
    simp only [hpt]
    rw [hi] at hmem ⊢
    exact segment_ftc (α.smooth _).continuousOn (b.chain.smooth _) hmem
      (fun t ht => glueFun_hasFDerivAt_inl α he₁ he₂ hψ hψs hG c₁ i (hmem ht))
  have hmemL := b.chain.mem (Fin.last b.len)
  rw [hbl, fib_inr_target] at hmemL
  have hlast : ∫ t in (0 : ℝ)..1, α.coeff (b.chain.index (Fin.last b.len))
      (b.chain.curve (Fin.last b.len) t) (deriv (b.chain.curve (Fin.last b.len)) t) =
      ψ (b.chain.curve (Fin.last b.len) 1) - ψ (b.chain.curve (Fin.last b.len) 0) := by
    rw [hbl]
    have hc : ContinuousOn (α.coeff (Sum.inr ())) (τ.neck : Set ℂ) := by
      have := (α.smooth (Sum.inr ())).continuousOn
      rwa [fib_inr_target] at this
    exact segment_ftc hc (b.chain.smooth _) hmemL (fun t ht => hψ _ (hmemL ht))
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp
  have hptL0 : pt (Fin.last b.len) 0 = neckInclusion R τ ⟨_, hmemL h0⟩ := by
    simp only [hpt, hbl]; exact fib_inr_symm _
  have hptL1 : pt (Fin.last b.len) 1 = neckInclusion R τ ⟨_, hmemL h1⟩ := by
    simp only [hpt, hbl]; exact fib_inr_symm _
  have hs0 : pt 0 0 = pt (Fin.last b.len) 1 := b.closed.symm
  have hjoin : ∀ k : Fin b.len, pt k.castSucc 1 = pt k.succ 0 := fun k => b.chain.join k
  have hsum : ∑ k : Fin b.len, (Φ (pt k.castSucc 1) - Φ (pt k.castSucc 0)) =
      Φ (pt (Fin.last b.len) 0) - Φ (pt 0 0) := by
    simp only [hjoin]
    exact fin_sum_succ_sub_castSucc (fun k => Φ (pt k 0))
  have hA : Φ (neckInclusion R τ ⟨_, hmemL h0⟩) = ψ (b.chain.curve (Fin.last b.len) 0) :=
    glueFun_neck_outer hc₁ hc₂ _ hz₀
  have hB : Φ (neckInclusion R τ ⟨_, hmemL h1⟩) = c₂ - c₁ + ψ (b.chain.curve (Fin.last b.len) 1) :=
    glueFun_neck_inner hc₁ hc₂ _ hz₁
  unfold SmoothRealForm.chainPeriod
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun k _ => hseg k, hsum, hlast, hs0,
    hptL0, hptL1, hA, hB]
  ring

end Glue

/-! ### (S1) on the fibre -/

section Main

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}
  {e₁ e₂ : S.ι}

/-- An exterior loop read in the base atlas. -/
def baseChartLoop (γ : ChartLoop (openAtlas S R.exterior R.exterior_nonempty)) : ChartLoop S where
  len := γ.len
  chain := toBaseChain S R.exterior R.exterior_nonempty γ.chain
  closed := by rw [toBaseChain_start, toBaseChain_finish, γ.closed]

variable (τ hcharts hfirst hsecond) in
/-- An exterior loop pushed into the plumbing fibre. -/
def pushChartLoop (γ : ChartLoop (openAtlas S R.exterior R.exterior_nonempty)) :
    ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) where
  len := γ.len
  chain := exteriorChartChain τ hcharts hfirst hsecond γ.chain
  closed := by
    simpa only [exteriorChartChain_finish, exteriorChartChain_start] using
      congrArg (exteriorInclusion R τ) γ.closed

variable (R τ S hcharts hfirst hsecond) in
/-- The core circle as a chart loop of the fibre. -/
def coreChartLoop : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) where
  len := 0
  chain := coreChartChain R τ S hcharts hfirst hsecond
  closed := coreChartChain_closed R τ S hcharts hfirst hsecond

/-- **A new B-loop**: a closed chain of the fibre whose segments are exterior segments followed by
one neck segment from a point of the first overlap (`|z| > 1/4`) to a point of the second
overlap (`|τ/z| > 1/4`). -/
structure IsNewLoop (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) :
    Prop where
  exterior : ∀ k : Fin b.len, ∃ i, b.chain.index k.castSucc = Sum.inl i
  neck : b.chain.index (Fin.last b.len) = Sum.inr ()
  start_outer : 1 / 4 < ‖b.chain.curve (Fin.last b.len) 0‖
  finish_inner : 1 / 4 < ‖τ.value / b.chain.curve (Fin.last b.len) 1‖

/-- **(S1) glued from the base to the fibre, unbundled.** Let `α` be a closed `C^∞` real form on
the plumbing fibre whose periods vanish on the pushed exterior loops `C x`, on the core circle and
on a new B-loop `b`. If (S1) holds on the base for the loops `C x`, then `α` is exact. -/
theorem exists_primitive_fibre (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    {κ : Type} (C : κ → ChartLoop (openAtlas S R.exterior R.exterior_nonempty))
    (hS1 : SmoothExactRel S fun x => baseChartLoop (C x))
    (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) (hb : IsNewLoop b)
    (α : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hα : α.IsClosedForm)
    (hold : ∀ x, α.chainPeriod (exteriorChartChain τ hcharts hfirst hsecond (C x).chain) = 0)
    (hcore : α.chainPeriod (coreChartChain R τ S hcharts hfirst hsecond) = 0)
    (hnew : α.chainPeriod b.chain = 0) :
    ∃ φ : Fiber R τ → ℝ, ∀ a, ∀ w ∈ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      a).target, HasFDerivAt (φ ∘ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
        a).symm) (α.coeff a w) w := by
  obtain ⟨ψ, hψs, hψ⟩ := exists_neckPrimitive α hα hcore
  obtain ⟨G, hG⟩ := hS1 (descendForm R α he₁ he₂ hψ hψs)
    (descendForm_isClosedForm α he₁ he₂ hα hψ hψs) fun x => by
      change (descendForm R α he₁ he₂ hψ hψs).chainPeriod
        (toBaseChain S R.exterior R.exterior_nonempty (C x).chain) = 0
      rw [chainPeriod_descendForm]
      exact hold x
  have hc₁ := fun z (hz : z ∈ ball (0 : ℂ) 1) => base_const_first α he₁ he₂ hψ hψs hG hz
  have hc₂ := fun z (hz : z ∈ ball (0 : ℂ) 1) => base_const_second α he₁ he₂ hψ hψs hG hz
  have hper := chainPeriod_newLoop α he₁ he₂ hψ hψs hG hc₁ hc₂ b hb.exterior hb.neck
    hb.start_outer hb.finish_inner
  rw [hnew] at hper
  have hc : G (R.first.symm 0) = G (R.second.symm 0) := by linarith
  refine ⟨glueFun R τ G (G (R.first.symm 0)) ψ, fun a w hw => ?_⟩
  rcases a with i | ⟨⟩
  · exact glueFun_hasFDerivAt_inl α he₁ he₂ hψ hψs hG _ i hw
  · exact glueFun_hasFDerivAt_inr α hψ hc₁ hc₂ hc hw

/-- The fibre loops: the pushed exterior loops, the core circle (`0`) and the new B-loop (`1`). -/
def fibreLoops {κ : Type} (C : κ → ChartLoop (openAtlas S R.exterior R.exterior_nonempty))
    (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) :
    κ ⊕ Fin 2 → ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) :=
  Sum.elim (fun x => pushChartLoop τ hcharts hfirst hsecond (C x))
    ![coreChartLoop R τ S hcharts hfirst hsecond, b]

/-- **`s1_fibre_of_s1_base`: (S1) on the plumbed fibre from (S1) on the base.** If every closed
`C^∞` real form on the base whose periods vanish on the exterior loops `C x` is exact, then every
closed `C^∞` real form on the fibre `Fiber R τ` whose periods vanish on the pushed loops, the core
circle and a new B-loop `b` is exact. -/
theorem s1_fibre_of_s1_base (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    {κ : Type} (C : κ → ChartLoop (openAtlas S R.exterior R.exterior_nonempty))
    (hS1 : SmoothExactRel S fun x => baseChartLoop (C x))
    (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) (hb : IsNewLoop b) :
    SmoothExactRel (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) (fibreLoops C b) :=
  fun α hα hper => exists_primitive_fibre he₁ he₂ C hS1 b hb α hα (fun x => hper (Sum.inl x))
    (hper (Sum.inr 0)) (hper (Sum.inr 1))

/-- **(S1) on the fibre for any family of loops containing the fibre loops** (up to periods). -/
theorem smoothExactRel_fibre_of_periods (he₁ : S.chart e₁ = R.first)
    (he₂ : S.chart e₂ = R.second)
    {κ : Type} (C : κ → ChartLoop (openAtlas S R.exterior R.exterior_nonempty))
    (hS1 : SmoothExactRel S fun x => baseChartLoop (C x))
    (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) (hb : IsNewLoop b)
    {κ' : Type} (γ : κ' → ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hγ : ∀ y : κ ⊕ Fin 2, ∃ y', ∀ α : SmoothRealForm
      (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond),
        α.chainPeriod (γ y').chain = α.chainPeriod (fibreLoops C b y).chain) :
    SmoothExactRel (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) γ := by
  intro α hα hper
  refine s1_fibre_of_s1_base he₁ he₂ C hS1 b hb α hα fun y => ?_
  obtain ⟨y', hy'⟩ := hγ y
  rw [← hy' α]
  exact hper y'

end Main

end ArithCoh.Jorgenson.Degeneration.TowerGlue
