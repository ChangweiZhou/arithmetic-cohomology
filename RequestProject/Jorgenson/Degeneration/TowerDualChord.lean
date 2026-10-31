module

public import RequestProject.Jorgenson.Degeneration.TowerDualLevel

/-!
# Route D endgame: the chord form vanishes off the chord cutoffs

`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md`, §4.2 ("`J_Γ` is `0` off the chord cutoffs, so all
old periods of `J_Γ` are `0`. This is where `arcB_cut` is used.").

* `ChordLoop.chordSupport Γ = ⋃ₖ Kset (seg k)` (the union of the chord cutoff supports);
* `vertex_mem_chordSupport`: the vertices of `Γ` lie in it;
* **`jform_coeff_eq_zero`**: `J_Γ = 0` at chart points off `chordSupport` (there `Fs ≡ 1`);
* **`jform_chainPeriod_eq_zero`**: a chart loop whose image misses `chordSupport` has `J_Γ`-period
  `0`;
* `ChordSupportDual` (the residual in support form: `Γ` has the holomorphic periods of `bNew`, and
  its cutoffs miss the old loops) and `ChordSupportDual.toChordDual`;
* `FibreDualResidual'` (the residual with `ChordSupportDual`) and `levelAnalytic3_of'`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDual

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerFay2Analytic ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.MarkingLift ArithCoh.Jorgenson.Degeneration.PairTower
  ArithCoh.Jorgenson.Degeneration.Plumbing

section Support



variable {M : Type} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-- The union of the cutoff supports of the chords of `Γ`. -/
def chordSupport (Γ : ChordLoop S) : Set M := ⋃ k, (Γ.seg k).Kset

theorem isClosed_chordSupport (Γ : ChordLoop S) : IsClosed (chordSupport Γ) :=
  isClosed_iUnion_of_finite fun k => (Γ.seg k).isCompact_Kset.isClosed

theorem start_mem_Kset (s : ChartSeg S) : s.start ∈ s.Kset := by
  refine ⟨s.a, subset_tsupport _ ?_, rfl⟩
  rw [Function.mem_support, s.c.eq_one _ (s.c.seg_sub (left_mem_segment ℝ _ _))]
  exact one_ne_zero

theorem stop_mem_Kset (s : ChartSeg S) : s.stop ∈ s.Kset := by
  refine ⟨s.b, subset_tsupport _ ?_, rfl⟩
  rw [Function.mem_support, s.c.eq_one _ (s.c.seg_sub (right_mem_segment ℝ _ _))]
  exact one_ne_zero

theorem V_subset_chordSupport (Γ : ChordLoop S) : Γ.V ⊆ chordSupport Γ := by
  intro v hv
  simp only [ChordLoop.V, mem_iUnion, mem_insert_iff, mem_singleton_iff] at hv
  obtain ⟨k, hk | hk⟩ := hv
  · exact mem_iUnion.2 ⟨k, hk ▸ start_mem_Kset _⟩
  · exact mem_iUnion.2 ⟨k, hk ▸ stop_mem_Kset _⟩

/-- `Fs = 1` off the chord supports. -/
theorem Fs_eq_one (Γ : ChordLoop S) {y : M} (hy : y ∉ chordSupport Γ) : Γ.Fs y = 1 := by
  rw [Γ.Fs_eq_F fun h => hy (V_subset_chordSupport Γ h), ChordLoop.F]
  refine Finset.prod_eq_one fun k _ => (Γ.seg k).E_eq_one fun h => hy (mem_iUnion.2 ⟨k, h⟩)

/-- **`J_Γ` vanishes off the chord supports.** -/
theorem jform_coeff_eq_zero (Γ : ChordLoop S) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hy : (S.chart i).symm w ∉ chordSupport Γ) : Γ.Jform.coeff i w = 0 := by
  have hopen : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' (chordSupport Γ)ᶜ) :=
    (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target
      (isClosed_chordSupport Γ).isOpen_compl
  have hev : Γ.G i =ᶠ[𝓝 w] fun _ => (1 : ℂ) :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨hw, hy⟩) fun z hz => Fs_eq_one Γ hz.2
  have hd : fderiv ℝ (Γ.G i) w = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  change ChordLoop.imCov (Γ.Lc i w) = 0
  rw [ChordLoop.Lc, hd]
  exact (congrArg ChordLoop.imCov (smul_zero ((Γ.Fs ((S.chart i).symm w))⁻¹ : ℂ))).trans (map_zero _)

/-- **A chart loop missing the chord supports has `J_Γ`-period `0`.** -/
theorem jform_chainPeriod_eq_zero (Γ : ChordLoop S) (δ : ChartLoop S)
    (hδ : Disjoint (chainImage δ.chain) (chordSupport Γ)) : Γ.Jform.chainPeriod δ.chain = 0 := by
  unfold SmoothRealForm.chainPeriod
  refine Finset.sum_eq_zero fun k _ => ?_
  refine (intervalIntegral.integral_congr (μ := MeasureTheory.volume)
    (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans (by simp)
  have hmem := δ.chain.mem k ht
  have hy : (S.chart (δ.chain.index k)).symm (δ.chain.curve k t) ∉ chordSupport Γ := by
    refine Set.disjoint_left.1 hδ (mem_iUnion.2 ⟨k, t, ?_, rfl⟩)
    rwa [uIcc_of_le zero_le_one] at ht
  simp only [jform_coeff_eq_zero Γ hmem hy, ContinuousLinearMap.zero_apply]

end Support

section Parts



variable {M : Type} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The near chord realization of the new B-loop, in support form** (residual N10/N11): a closed
chord loop with the holomorphic periods of `bNew` whose chord cutoffs miss the old loops. -/
structure ChordSupportDual (γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S) where
  Γ : ChordLoop S
  periods : Γ.chordPeriodL = chainIntegral S (γ bnew)
  avoid : ∀ x, Disjoint (chainImage (γ (old x)).chain) (chordSupport Γ)

/-- The support form gives the chord family of the dual basis. -/
def ChordSupportDual.toChordDual {γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S}
    (C : ChordSupportDual γ) : ChordDual γ where
  Γ := C.Γ
  periods := C.periods
  old x := jform_chainPeriod_eq_zero C.Γ _ (C.avoid x)

end Parts

attribute [local instance] fiberChartedSpace

/-- **Residual (the three families, chord part in support form).** -/
def FibreDualResidual' : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L), ∀ᶠ m in atTop,
    ∀ bNew : EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
      ∀ P : SmoothChartPartition (stepFib L T.toTowerFay m),
        Nonempty (OldDual P (codexLoops L T.toTowerFay2 m bNew)) ∧
          Nonempty (NeckDual P (codexLoops L T.toTowerFay2 m bNew)) ∧
          Nonempty (ChordSupportDual (codexLoops L T.toTowerFay2 m bNew))

theorem fibreDualResidual_of' (h : FibreDualResidual') : FibreDualResidual := by
  intro g d L T
  filter_upwards [h L T] with m hm bNew hb P
  obtain ⟨hO, hN, ⟨C⟩⟩ := hm bNew hb P
  exact ⟨hO, hN, ⟨C.toChordDual⟩⟩

/-- **The route-D endgame for the tower** (chord residual in support form). -/
theorem levelAnalytic3_of' (hN : NeckClosing) (hP : ClosurePeriods) (hE : StepExactLoops)
    (hD : FibreDualResidual') : LevelAnalytic3 :=
  levelAnalytic3_of hN hP hE (fibreDualResidual_of' hD)

end ArithCoh.Jorgenson.Degeneration.TowerDual
