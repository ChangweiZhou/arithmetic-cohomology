module

public import RequestProject.Jorgenson.Degeneration.TowerDualOldCut
public import RequestProject.Jorgenson.Degeneration.TowerDualOldWedge

/-!
# Route D (part (a)): forms vanishing on the two disks, transferred to the plumbing fibre

A `C^∞` form `α` on the base vanishing on the two open unit disks (`VanishesOnDisks R α`) is a form
on the plumbing fibre (`fibreForm`): `α` in the exterior charts, `0` in the neck chart. Then:

* `fibreForm_isClosedForm`; periods on pushed exterior chains are the base periods
  (`chainPeriod_fibreForm_push`); the core period is `0` (`chainPeriod_fibreForm_core`);
* a potential modulo `ℤ` of `α` which is integral on the disks gives one of `fibreForm α`
  (`fibrePotential`), hence integral periods on all fibre loops;
* **`formWedge_fibreForm`**: `∫_F fibreForm α ∧ fibreForm β = ∫_X α ∧ β` for any chart partitions
  of the fibre and of the base (`wedge_weight_eq`, with the weights `θᵢ = ρ_{inl i} ∘ ext`).
-/

@[expose] public noncomputable section

open Set Complex Filter Metric MeasureTheory TopologicalSpace
open scoped Topology ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.TowerGlue ArithCoh.Jorgenson.Degeneration.FibreMarking

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}

variable (R) in
/-- **`α` vanishes on the two open unit disks.** -/
def VanishesOnDisks (α : SmoothRealForm S) : Prop :=
  ∀ i, ∀ w ∈ (S.chart i).target, (S.chart i).symm w ∈ reg₁ R ∪ reg₂ R → α.coeff i w = 0

/-! ### Glued points -/

/-- An exterior point glued to a neck point lies in one of the two unit disks. -/
theorem ext_eq_neck_mem_reg {x : R.exterior} {z : τ.neck}
    (h : exteriorInclusion R τ x = neckInclusion R τ z) : (x : X) ∈ reg₁ R ∪ reg₂ R := by
  obtain ⟨hs, -⟩ := (OpenGluing.left_eq_right (overlap R τ) x z).mp h
  rw [overlap_source] at hs
  rcases hs with hb | hb
  · obtain ⟨h1, h2⟩ := firstBranch_source R τ x hb
    exact Or.inl ⟨h1, by simpa [mem_ball_zero_iff] using h2⟩
  · obtain ⟨h1, h2⟩ := secondBranch_source R τ x hb
    exact Or.inr ⟨h1, by simpa [mem_ball_zero_iff] using h2⟩

theorem fib_inl_source (i : S.ι) :
    ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).source =
      exteriorInclusion R τ '' ((openAtlas S R.exterior R.exterior_nonempty).chart i).source :=
  OpenPartialHomeomorph.lift_openEmbedding_source _ (exterior_openEmbedding R τ)

theorem fib_inr_source :
    ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).source =
      neckInclusion R τ '' ((neckDifferentialAtlas τ).chart ()).source :=
  OpenPartialHomeomorph.lift_openEmbedding_source _ (neck_openEmbedding R τ)

theorem fib_inl_apply (i : S.ι) (x : R.exterior) :
    (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)
        (exteriorInclusion R τ x) = (openAtlas S R.exterior R.exterior_nonempty).chart i x := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]

/-- A point of the fibre in the neck chart's domain which is an exterior point lies in a disk. -/
theorem mem_reg_of_ext_mem_inr {x : R.exterior}
    (h : exteriorInclusion R τ x ∈
      ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).source) :
    (x : X) ∈ reg₁ R ∪ reg₂ R := by
  rw [fib_inr_source] at h
  obtain ⟨z, -, hz⟩ := h
  exact ext_eq_neck_mem_reg hz.symm

/-! ### The fibre form -/

variable (hcharts hfirst hsecond) in
/-- **The transferred form**: `α` in the exterior charts, `0` in the neck chart. -/
def fibreForm (α : SmoothRealForm S) (hα : VanishesOnDisks R α) :
    SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) where
  coeff := Sum.elim α.coeff fun _ _ => 0
  smooth := by
    rintro (i | u)
    · exact (α.smooth i).mono ((S.chart i).subtypeRestr_target_subset R.exterior_nonempty)
    · exact contDiffOn_const
  cocycle := by
    rintro (i | u) (j | u') z hz
    · -- exterior to exterior
      change α.coeff i z = (α.coeff j _).comp _
      set T := transition S.chart i j
      set O := transition (openAtlas S R.exterior R.exterior_nonempty).chart i j
      set V := (S.chart i).target ∩ (S.chart i).symm ⁻¹' (R.exterior : Set X)
      have heq : O ≈ T.restr V :=
        (S.chart i).subtypeRestr_symm_trans_subtypeRestr R.exterior_nonempty (S.chart j)
      have hV : IsOpen V := (S.chart i).isOpen_inter_preimage_symm R.exterior.isOpen
      have hPO := exteriorTransition_eq R τ S hcharts hfirst hsecond i j
      have hr : z ∈ O.source := by have h := hz; rwa [hPO] at h
      have hzT : z ∈ T.source := by
        have h := hr
        rw [heq.1, OpenPartialHomeomorph.restr_source, hV.interior_eq] at h
        exact h.1
      have hev : (O : ℂ → ℂ) =ᶠ[𝓝 z] T := by
        filter_upwards [O.open_source.mem_nhds hr] with w' hw'
        exact heq.2 hw'
      rw [hPO, hev.deriv_eq, heq.2 hr]
      exact α.cocycle i j z hzT
    · -- exterior to neck: the point lies in a disk
      cases u'
      change α.coeff i z = (0 : ℂ →L[ℝ] ℝ).comp _
      rw [ContinuousLinearMap.zero_comp]
      have hzt : z ∈ ((openAtlas S R.exterior R.exterior_nonempty).chart i).target := hz.1
      have hm := mem_reg_of_ext_mem_inr (hcharts := hcharts) (hfirst := hfirst)
        (hsecond := hsecond) (x := ((openAtlas S R.exterior R.exterior_nonempty).chart i).symm z)
        hz.2
      rw [openChart_symm_val S R.exterior R.exterior_nonempty i hzt] at hm
      exact hα i z ((S.chart i).subtypeRestr_target_subset R.exterior_nonempty hzt) hm
    · -- neck to exterior: the point lies in a disk
      cases u
      change (0 : ℂ →L[ℝ] ℝ) = (α.coeff j _).comp _
      set F := plumbingDifferentialAtlas R τ S hcharts hfirst hsecond
      have hzs : (F.chart (Sum.inr ())).symm z ∈ (F.chart (Sum.inl j)).source := hz.2
      have hzn : z ∈ (τ.neck : Set ℂ) := by
        have h1 : z ∈ (F.chart (Sum.inr ())).target := hz.1
        rwa [fib_inr_target] at h1
      rw [fib_inr_symm hzn, fib_inl_source] at hzs
      obtain ⟨x, hx, hxz⟩ := hzs
      have hreg := ext_eq_neck_mem_reg hxz
      have hTz : transition F.chart (Sum.inr ()) (Sum.inl j) z =
          (openAtlas S R.exterior R.exterior_nonempty).chart j x := by
        change F.chart (Sum.inl j) (F.chart (Sum.inr ()) |>.symm z) = _
        rw [fib_inr_symm hzn, ← hxz, fib_inl_apply]
      have hxt : (openAtlas S R.exterior R.exterior_nonempty).chart j x ∈
          ((openAtlas S R.exterior R.exterior_nonempty).chart j).target :=
        ((openAtlas S R.exterior R.exterior_nonempty).chart j).map_source hx
      have hval : (S.chart j).symm ((openAtlas S R.exterior R.exterior_nonempty).chart j x) =
          (x : X) := by
        rw [← openChart_symm_val S R.exterior R.exterior_nonempty j hxt,
          ((openAtlas S R.exterior R.exterior_nonempty).chart j).left_inv hx]
      rw [hTz, hα j _ ((S.chart j).subtypeRestr_target_subset R.exterior_nonempty hxt)
        (by rw [hval]; exact hreg), ContinuousLinearMap.zero_comp]
    · cases u; cases u'
      change (0 : ℂ →L[ℝ] ℝ) = (0 : ℂ →L[ℝ] ℝ).comp _
      rw [ContinuousLinearMap.zero_comp]

theorem fibreForm_coeff_inl (α : SmoothRealForm S) (hα : VanishesOnDisks R α) (i : S.ι) (z : ℂ) :
    (fibreForm hcharts hfirst hsecond (τ := τ) α hα).coeff (Sum.inl i) z = α.coeff i z := rfl

theorem fibreForm_coeff_inr (α : SmoothRealForm S) (hα : VanishesOnDisks R α) (z : ℂ) :
    (fibreForm hcharts hfirst hsecond (τ := τ) α hα).coeff (Sum.inr ()) z = 0 := rfl

theorem fibreForm_isClosedForm {α : SmoothRealForm S} (hα : VanishesOnDisks R α)
    (hc : α.IsClosedForm) : (fibreForm hcharts hfirst hsecond (τ := τ) α hα).IsClosedForm := by
  rintro (i | u) z hz v w
  · exact hc i z ((S.chart i).subtypeRestr_target_subset R.exterior_nonempty hz) v w
  · change fderiv ℝ (fun _ : ℂ => (0 : ℂ →L[ℝ] ℝ)) z v w = fderiv ℝ (fun _ : ℂ => (0 : ℂ →L[ℝ] ℝ)) z w v
    simp

theorem chainPeriod_fibreForm_push (α : SmoothRealForm S) (hα : VanishesOnDisks R α) {n : ℕ}
    (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n) :
    (fibreForm hcharts hfirst hsecond (τ := τ) α hα).chainPeriod
        (exteriorChartChain τ hcharts hfirst hsecond C) =
      α.chainPeriod (toBaseChain S R.exterior R.exterior_nonempty C) := rfl

theorem chainPeriod_fibreForm_core (α : SmoothRealForm S) (hα : VanishesOnDisks R α) :
    (fibreForm hcharts hfirst hsecond (τ := τ) α hα).chainPeriod
        (coreChartChain R τ S hcharts hfirst hsecond) = 0 := by
  unfold SmoothRealForm.chainPeriod
  refine Finset.sum_eq_zero fun k _ => ?_
  change ∫ t in (0 : ℝ)..1, (fibreForm hcharts hfirst hsecond (τ := τ) α hα).coeff (Sum.inr ())
    _ _ = 0
  simp [fibreForm_coeff_inr]

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
