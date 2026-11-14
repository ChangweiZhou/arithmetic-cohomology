module

public import RequestProject.Jorgenson.Degeneration.TowerDualOldFibre

/-!
# Route D (part (a)): potentials and cup products of transferred forms

* `fibrePotential`: a potential modulo `ℤ` of `α` which is integral on the two unit disks is a
  potential of `fibreForm α` (`Φ ∘ ext` on the exterior, `0` on the pure neck); hence
  `chainPeriod_fibreForm_int`: integral periods on all fibre loops;
* **`formWedge_fibreForm`**: `∫_F fibreForm α ∧ fibreForm β = ∫_X α ∧ β`, any partitions.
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
  ArithCoh.Jorgenson.Degeneration.LiftCompletion

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}

/-! ### Potentials -/

open scoped Classical in
variable (R τ) in
/-- A function on the base read on the fibre: `Ψ ∘ ext` on the exterior, `0` elsewhere. -/
def fibreFn (Ψ : X → ℝ) (p : Fiber R τ) : ℝ :=
  if h : ∃ x, exteriorInclusion R τ x = p then Ψ (h.choose : X) else 0

theorem fibreFn_ext (Ψ : X → ℝ) (x : R.exterior) :
    fibreFn R τ Ψ (exteriorInclusion R τ x) = Ψ x := by
  have h : ∃ x', exteriorInclusion R τ x' = exteriorInclusion R τ x := ⟨x, rfl⟩
  rw [fibreFn, dif_pos h, (exterior_openEmbedding R τ).injective h.choose_spec]

/-- **The potential of the transferred form.** -/
def fibrePotential {α : SmoothRealForm S} (hα : VanishesOnDisks R α) (Φ : ModPotential α)
    (hΦ : ∀ p ∈ reg₁ R ∪ reg₂ R, ∃ n : ℤ, Φ.Φ p = n) :
    ModPotential (fibreForm hcharts hfirst hsecond (τ := τ) α hα) where
  Φ := fibreFn R τ Φ.Φ
  loc := by
    rintro (i | u) z hz
    · set f := (openAtlas S R.exterior R.exterior_nonempty).chart i
      have hzf : z ∈ f.target := hz
      have hzS : z ∈ (S.chart i).target :=
        (S.chart i).subtypeRestr_target_subset R.exterior_nonempty hzf
      obtain ⟨r, hr, g, hball, hg, hn⟩ := Φ.loc i z hzS
      obtain ⟨r', hr', hr'f⟩ := Metric.isOpen_iff.mp f.open_target z hzf
      have hsub : ball z (min r r') ⊆ ball z r := ball_subset_ball (min_le_left _ _)
      have hsub' : ball z (min r r') ⊆ f.target :=
        (ball_subset_ball (min_le_right _ _)).trans hr'f
      refine ⟨min r r', lt_min hr hr', g, hsub', fun w hw => hg w (hsub hw), fun w hw => ?_⟩
      obtain ⟨n, hn⟩ := hn w (hsub hw)
      refine ⟨n, ?_⟩
      rw [← hn, fib_inl_symm, fibreFn_ext, openChart_symm_val S R.exterior R.exterior_nonempty i
        (hsub' hw)]
    · cases u
      have hzn : z ∈ (τ.neck : Set ℂ) := by
        have h1 : z ∈ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
          (Sum.inr ())).target := hz
        rwa [fib_inr_target] at h1
      obtain ⟨r, hr, hrn⟩ := Metric.isOpen_iff.mp τ.neck.isOpen z hzn
      refine ⟨r, hr, fun _ => 0, ?_, fun w _ => hasFDerivAt_const _ _, fun w hw => ?_⟩
      · rw [fib_inr_target]; exact hrn
      · rw [fib_inr_symm (hrn hw), fibreFn]
        split_ifs with h
        · obtain ⟨n, hn⟩ := hΦ _ (ext_eq_neck_mem_reg h.choose_spec)
          exact ⟨n, by rw [hn]; ring⟩
        · exact ⟨0, by simp⟩

/-- **Integral periods of the transferred form on all fibre loops.** -/
theorem chainPeriod_fibreForm_int {α : SmoothRealForm S} (hα : VanishesOnDisks R α)
    (Φ : ModPotential α) (hΦ : ∀ p ∈ reg₁ R ∪ reg₂ R, ∃ n : ℤ, Φ.Φ p = n)
    (δ : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) :
    ∃ n : ℤ, (fibreForm hcharts hfirst hsecond (τ := τ) α hα).chainPeriod δ.chain = n :=
  chainPeriod_int_of_modPotential (fibrePotential hα Φ hΦ) δ

/-! ### Cup products -/

open scoped Classical in
/-- The weights on the base: the exterior partition functions of the fibre read on the base. -/
def baseWeight (P : ChartPartition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (i : S.ι) (p : X) : ℝ :=
  if h : p ∈ (R.exterior : Set X) then P.toPartitionOfUnity (Sum.inl i) (exteriorInclusion R τ ⟨p, h⟩)
  else 0

variable [CompactSpace X]

theorem baseWeight_spec (P : ChartPartition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (i : S.ι) : Continuous (baseWeight P i) ∧ tsupport (baseWeight P i) ⊆ (S.chart i).source := by
  set ρ := P.toPartitionOfUnity (Sum.inl i)
  set K := tsupport ρ
  have hK : IsCompact K := (isClosed_tsupport _).isCompact
  have hKs : K ⊆ exteriorInclusion R τ '' ((openAtlas S R.exterior R.exterior_nonempty).chart i).source := by
    rw [← fib_inl_source]; exact P.subordinate (Sum.inl i)
  have hKr : K ⊆ range (exteriorInclusion R τ) := hKs.trans (image_subset_range _ _)
  set K' : Set X := Subtype.val '' (exteriorInclusion R τ ⁻¹' K)
  have hK' : IsCompact K' :=
    ((exterior_openEmbedding R τ).isInducing.isCompact_preimage' hK hKr).image
      continuous_subtype_val
  have hK'E : K' ⊆ (R.exterior : Set X) := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have hzero : ∀ p, p ∉ K' → baseWeight P i p = 0 := by
    intro p hp
    unfold baseWeight
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun hk => hp ⟨⟨p, h⟩, hk, rfl⟩
    · rfl
  have hcontE : ContinuousOn (baseWeight P i) (R.exterior : Set X) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (R.exterior : Set X).restrict (baseWeight P i) = fun x => ρ (exteriorInclusion R τ x) := by
      funext x
      simp only [Set.restrict_apply, baseWeight, dif_pos x.2]
      rfl
    rw [this]
    exact ρ.continuous.comp (exterior_openEmbedding R τ).continuous
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_, ?_⟩
  · by_cases hp : p ∈ (R.exterior : Set X)
    · exact hcontE.continuousAt (R.exterior.isOpen.mem_nhds hp)
    · have hpK : p ∉ K' := fun h => hp (hK'E h)
      refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact (hzero q hq).symm
  · refine (closure_minimal (fun p hp => ?_) hK'.isClosed).trans ?_
    · by_contra h
      exact hp (hzero p h)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hKs hx
      rw [(exterior_openEmbedding R τ).injective hyx] at hy
      have hy' : x ∈ ((S.chart i).subtypeRestr R.exterior_nonempty).source := hy
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hy'
      exact hy'

/-- **The cup product of transferred forms is the cup product on the base.** -/
theorem formWedge_fibreForm
    (P : ChartPartition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (Q : ChartPartition S) {α β : SmoothRealForm S} (hα : VanishesOnDisks R α)
    (hβ : VanishesOnDisks R β) :
    formWedge _ P (fibreForm hcharts hfirst hsecond α hα) (fibreForm hcharts hfirst hsecond β hβ) =
      formWedge S Q α β := by
  letI := S.fintype
  letI := (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).fintype
  rw [← wedge_weight_eq Q (baseWeight P) (fun i => (baseWeight_spec P i).1)
    (fun i => (baseWeight_spec P i).2) α β ?hone]
  case hone =>
    intro k z hz hne
    set p := (S.chart k).symm z
    have hpreg : p ∉ reg₁ R ∪ reg₂ R := fun h => hne (by rw [hα k z hz h]; simp [cw])
    have hpE : p ∈ (R.exterior : Set X) := by
      by_contra h; exact hpreg (mem_reg_of_not_exterior h)
    have hsum := P.toPartitionOfUnity.sum_eq_one (mem_univ (exteriorInclusion R τ ⟨p, hpE⟩))
    rw [finsum_eq_sum_of_fintype] at hsum
    have hinr : P.toPartitionOfUnity (Sum.inr ()) (exteriorInclusion R τ ⟨p, hpE⟩) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hpreg
        (mem_reg_of_ext_mem_inr (P.subordinate (Sum.inr ()) h))
    change ∑ a : S.ι ⊕ Unit, _ = (1 : ℝ) at hsum
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), hinr, add_zero] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [baseWeight, dif_pos hpE]
  unfold formWedge
  change ∑ a : S.ι ⊕ Unit, _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  have hinr : ∫ z in ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inr ())).target, P.toPartitionOfUnity (Sum.inr ())
      (((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm z) * cw ((fibreForm hcharts hfirst hsecond (τ := τ) α hα).coeff
        (Sum.inr ()) z) ((fibreForm hcharts hfirst hsecond (τ := τ) β hβ).coeff (Sum.inr ()) z) = 0 := by
    simp [fibreForm_coeff_inr, cw]
  rw [hinr, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  set f := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hsub : f.target ⊆ (S.chart i).target :=
    (S.chart i).subtypeRestr_target_subset R.exterior_nonempty
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart i).open_target.measurableSet hsub
    fun z hz => ?_]
  · refine setIntegral_congr_fun f.open_target.measurableSet fun z hz => ?_
    have hzE := ((mem_openAtlas_target R.exterior_nonempty).1 hz).2
    have hpt : f.symm z = ⟨(S.chart i).symm z, hzE⟩ :=
      Subtype.ext (openChart_symm_val S R.exterior R.exterior_nonempty i hz)
    change P.toPartitionOfUnity (Sum.inl i) (exteriorInclusion R τ (f.symm z)) * _ = _
    rw [hpt, fibreForm_coeff_inl, fibreForm_coeff_inl]
    simp only [baseWeight, dif_pos hzE]
  · have hzE : (S.chart i).symm z ∉ (R.exterior : Set X) := fun h =>
      hz.2 ((mem_openAtlas_target R.exterior_nonempty).2 ⟨hz.1, h⟩)
    simp only [baseWeight, dif_neg hzE, zero_mul]

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
