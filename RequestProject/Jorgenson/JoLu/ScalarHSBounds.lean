module

public import RequestProject.Jorgenson.JoLu.ScalarHSSection

/-!
# R3b, generic layer: `P(t)` is Hilbert–Schmidt at cut circles of flat collars of twist `τ₀`

The verbatim analogue of `CappedHSLower`, `CappedHSUpper` and `CappedHSDiag` for `TwCollar τ₀`
(`½ ↦ τ₀`; the scalar gap `gap_two_le`, `entry_le_of_bounds` and the summability
`tsum_annulus_bound_ne_top` were already stated for an arbitrary twist / mode `ν = n + τ₀`).
The one structural change: in the per-circle bound the cross-vanishing hypothesis `hγo` is only
required for chart tests supported in the **open collar** `C.lo < |z| < C.hi` (the test sections of
the upper bound are), so the per-circle bound `tw_circle_diag_entry_le` also applies to two circles
in the *same* chart (the two-circle cut of the flat neck).

* `tw_R_lower`, `tw_R_upper`: the two-sided bounds of `⟪R(μ) b_{(i,n,r)}, b_{(i,n,r)}⟫`;
* **`tw_circle_diag_entry_le`**: `⟪(R(t) − R(s)) b_{(i,n,r)}, b_{(i,n,r)}⟫ ≤ K / w(n + τ₀)²`;
* `TwTwoChartCut`: two flat collars of twist `τ₀` in charts with disjoint sources;
  `TwTwoChartCut.isHilbertSchmidt_P`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions ENNReal
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {τ₀ : ℝ} {Ar : ComplexFibreSmoothAreaDensity 𝔛}
  {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}

section Bounds

variable (C : TwCollar τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] TwoCircleTraceSpace)
  (hγ : Function.Surjective γ)
variable {a r₀ b : ℝ} (ha : C.lo < a) (har : a < r₀) (hrb : r₀ < b) (hb : b < C.hi)
  (hb1 : b ≤ 1)

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Inner + outer collar energies ≤ total energy**, on smooth sections. -/
theorem tw_two_collars_le_graph (u : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    qVa τ₀ (Real.log (r₀ / a)) (twRestr C Pt ha har (hrb.trans hb) (gReal Pt u))
        (twRestr C Pt ha har (hrb.trans hb) (gReal Pt u)) +
      qVa τ₀ (Real.log (b / r₀)) (twRestr C Pt (ha.trans har) hrb hb (gReal Pt u))
        (twRestr C Pt (ha.trans har) hrb hb (gReal Pt u)) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt u) (gReal Pt u) ∧
    mVa τ₀ (Real.log (r₀ / a)) (twRestr C Pt ha har (hrb.trans hb) (gReal Pt u))
        (twRestr C Pt ha har (hrb.trans hb) (gReal Pt u)) +
      mVa τ₀ (Real.log (b / r₀)) (twRestr C Pt (ha.trans har) hrb hb (gReal Pt u))
        (twRestr C Pt (ha.trans har) hrb hb (gReal Pt u)) ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι (gReal Pt u)‖ ^ 2 := by
  have hab : a < b := har.trans hrb
  have hsub := tw_annRegion_subset C ha hab hb
  have hcsub := tw_closedAnnRegion_subset C ha hab hb
  have hq : ∫ z, (annRegion a b).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j) z ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt u) (gReal Pt u) :=
    (integral_region_dbarDensity_le Pt _ _ _ (measurableSet_annRegion a b) hsub).trans
      (le_of_eq (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u).symm)
  have hm : ∫ z, (annRegion a b).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j) z ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι (gReal Pt u)‖ ^ 2 :=
    (integral_region_scalarDensity_le Pt _ _ _ _ (measurableSet_annRegion a b) hsub).trans
      (le_of_eq (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u).symm)
  have sq := integral_annRegion_split har.le le_rfl hrb.le
    ((complexFibreLineDbarEnergyDensity_continuousOn _ Hm
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j).mono hcsub)
  have sm := integral_annRegion_split har.le le_rfl hrb.le
    ((complexFibreLineScalarEnergyDensity_continuousOn _ Ar Hm
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j).mono hcsub)
  simp only [annRegion_self, Set.indicator_empty, integral_zero, add_zero] at sq sm
  have q1 := twRestr_graph_q_eq C Pt ha har (hrb.trans hb) u
  have q2 := twRestr_graph_q_eq C Pt (ha.trans har) hrb hb u
  have m1 := twRestr_graph_m_eq C Pt ha har (hrb.trans hb) u
  have m2 := twRestr_graph_m_eq C Pt (ha.trans har) hrb hb u
  constructor
  · rw [q1, q2]; linarith
  · rw [m1, m2]; linarith

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Inner + outer collar energies ≤ total energy**, on the completed graph. -/
theorem tw_two_collars_le (u) :
    qVa τ₀ (Real.log (r₀ / a)) (twRestr C Pt ha har (hrb.trans hb) u)
        (twRestr C Pt ha har (hrb.trans hb) u) +
      qVa τ₀ (Real.log (b / r₀)) (twRestr C Pt (ha.trans har) hrb hb u)
        (twRestr C Pt (ha.trans har) hrb hb u) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q u u ∧
    mVa τ₀ (Real.log (r₀ / a)) (twRestr C Pt ha har (hrb.trans hb) u)
        (twRestr C Pt ha har (hrb.trans hb) u) +
      mVa τ₀ (Real.log (b / r₀)) (twRestr C Pt (ha.trans har) hrb hb u)
        (twRestr C Pt (ha.trans har) hrb hb u) ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι u‖ ^ 2 := by
  set ρ1 := twRestr C Pt ha har (hrb.trans hb)
  set ρ2 := twRestr C Pt (ha.trans har) hrb hb
  set F := atlasClosedForm 𝔛 Pt Ar Hm γ hγ
  have cd : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (Q : W →L[ℝ] W →L[ℝ] ℝ) (ρ : E →L[ℝ] W), Continuous fun u => Q (ρ u) (ρ u) :=
    fun Q ρ => (continuous_diag_clm Q).comp ρ.continuous
  refine (gReal_denseRange Pt).induction_on u
    ((isClosed_le ((cd _ ρ1).add (cd _ ρ2)) (continuous_diag_clm F.q)).inter
      (isClosed_le ((cd _ ρ1).add (cd _ ρ2)) (F.ι.continuous.norm.pow 2)))
    fun f => tw_two_collars_le_graph C Pt γ hγ ha har hrb hb f

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Two-sided free-end lower bound** for the closed form at the circle `|z| = r₀`. -/
theorem tw_qt_lower (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u)
    {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool) (u) :
    π / 2 * (lowR (collarKappa ((n : ℝ) + τ₀) μ) ((n : ℝ) + τ₀) (Real.log (r₀ / a)) +
        lowL (collarKappa ((n : ℝ) + τ₀) μ) ((n : ℝ) + τ₀) (Real.log (b / r₀))) *
        (⟪twoVec (i, n, r), γ u⟫_ℝ ^ 2 / traceWeight ((n : ℝ) + τ₀)) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).qt μ u u := by
  have hL1 : 0 < Real.log (r₀ / a) := tw_length_pos C ha har
  have hL2 : 0 < Real.log (b / r₀) := tw_length_pos C (ha.trans har) hrb
  obtain ⟨cq, cm⟩ := tw_two_collars_le C Pt γ hγ ha har hrb hb u
  have l1 := collar_lower_snd (τ := τ₀) hL1 hμ n r (twRestr C Pt ha har (hrb.trans hb) u)
  have l2 := collar_lower_fst (τ := τ₀) hL2 hμ n r (twRestr C Pt (ha.trans har) hrb hb u)
  have e1 : ⟪twoVec (1, n, r), γVa τ₀ (Real.log (r₀ / a))
      (twRestr C Pt ha har (hrb.trans hb) u)⟫_ℝ = ⟪twoVec (i, n, r), γ u⟫_ℝ := by
    refine inner_twoVec_congr ?_ n r
    rw [twoComp_one, twRestr_γ_snd, hγi]
  have e2 : ⟪twoVec (0, n, r), γVa τ₀ (Real.log (b / r₀))
      (twRestr C Pt (ha.trans har) hrb hb u)⟫_ℝ = ⟪twoVec (i, n, r), γ u⟫_ℝ := by
    refine inner_twoVec_congr ?_ n r
    rw [twoComp_zero, twRestr_γ_fst, hγi]
  rw [e1] at l1
  rw [e2] at l2
  rw [ClosedForm.qt_apply, real_inner_self_eq_norm_sq]
  have hq1 : 0 ≤ mVa τ₀ (Real.log (r₀ / a)) (twRestr C Pt ha har (hrb.trans hb) u)
      (twRestr C Pt ha har (hrb.trans hb) u) := by rw [mVa_apply]; exact real_inner_self_nonneg
  have hq2 : 0 ≤ mVa τ₀ (Real.log (b / r₀)) (twRestr C Pt (ha.trans har) hrb hb u)
      (twRestr C Pt (ha.trans har) hrb hb u) := by rw [mVa_apply]; exact real_inner_self_nonneg
  have hm' := mul_le_mul_of_nonneg_left cm hμ.le
  nlinarith

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Two-sided lower bound for the DtN diagonal** at the circle `|z| = r₀`. -/
theorem tw_R_lower (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u)
    {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool) :
    π / 2 * (lowR (collarKappa ((n : ℝ) + τ₀) μ) ((n : ℝ) + τ₀) (Real.log (r₀ / a)) +
        lowL (collarKappa ((n : ℝ) + τ₀) μ) ((n : ℝ) + τ₀) (Real.log (b / r₀))) /
        traceWeight ((n : ℝ) + τ₀) ≤
      ⟪(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R μ (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ := by
  rw [ClosedForm.inner_R _ hμ]
  have h := tw_qt_lower C Pt γ hγ ha har hrb hb i hγi hμ n r
    ((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).E μ (twoVec (i, n, r)))
  have hE : γ ((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).E μ (twoVec (i, n, r))) = twoVec (i, n, r) :=
    ClosedForm.γ_E (atlasClosedForm 𝔛 Pt Ar Hm γ hγ) hμ (twoVec (i, n, r))
  rw [hE, inner_twoVec_self] at h
  refine le_trans (le_of_eq ?_) h
  ring


include ha har hrb hb hb1 in
set_option maxHeartbeats 8000000 in
/-- **Two-sided Dirichlet upper bound** at the circle `|z| = r₀`. -/
theorem tw_R_upper (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u)
    (hγo : ∀ j : Fin 2, j ≠ i → ∀ U : 𝓓(complexFibreLineFrameTarget 𝔛 C.j, ℂ),
      tsupport U ⊆ openAnnRegion C.lo C.hi →
      twoComp j (γ (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm C.j U))) = 0) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R μ (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ ≤
        π / 2 * (2 * collarKappa ((n : ℝ) + τ₀) μ + Real.log (b / a) *
          ((M ^ 2 + 2 * collarKappa ((n : ℝ) + τ₀) μ * M) *
            Real.exp (-(collarKappa ((n : ℝ) + τ₀) μ * R / 2)))) /
          traceWeight ((n : ℝ) + τ₀) := by
  have hab : a < b := har.trans hrb
  have hapos : 0 < a := C.lo_pos.trans ha
  have hr₀ : 0 < r₀ := hapos.trans har
  have hbpos : 0 < b := hr₀.trans hrb
  set L := Real.log (b / a) with hLd
  set x₀ := Real.log (r₀ / a) with hx₀d
  have hx₀ : 0 < x₀ := tw_length_pos C ha har
  have hLx : 0 < Real.log (b / r₀) := tw_length_pos C (ha.trans har) hrb
  have eL : L = x₀ + Real.log (b / r₀) := by
    rw [hLd, hx₀d, Real.log_div hbpos.ne' hapos.ne', Real.log_div hr₀.ne' hapos.ne',
      Real.log_div hbpos.ne' hr₀.ne']; ring
  have eX : Real.log r₀ - Real.log a = x₀ := (Real.log_div hr₀.ne' hapos.ne').symm
  obtain ⟨R, hRdef⟩ : ∃ R, R = min x₀ (Real.log (b / r₀)) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; exact lt_min hx₀ hLx
  have hR1 : R ≤ x₀ := by rw [hRdef]; exact min_le_left _ _
  have hR2 : R ≤ Real.log (b / r₀) := by rw [hRdef]; exact min_le_right _ _
  have hβ := contDiff_testBump (x₀ := x₀) hR
  have hL : 0 ≤ L := by rw [eL]; linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    ((hβ.continuous_deriv (by simp)).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hL⟩)
  refine ⟨M, R, hM0, hR, fun μ hμ n r => ?_⟩
  set ν : ℝ := (n : ℝ) + τ₀
  set κ := collarKappa ν μ with hκd
  have hwpos := traceWeight_pos ν
  have hκ := collarKappa_pos ν hμ
  have hκ2 := collarKappa_sq ν hμ.le
  set cc : ℂ := idxScalar r / (Real.sqrt (traceWeight ν) : ℂ)
  set Kt := L * ((M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2)))
  -- the bound for each `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε →
      ⟪(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R μ (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ ≤
        π / 2 * Real.exp (2 * κ * ε) * (2 * κ + Kt) / traceWeight ν := by
    intro ε hε
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ → ℝ → ℂ, ψ = fun _ => twoProf cc (testBump x₀ R hR) κ ε x₀ :=
      ⟨_, rfl⟩
    have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => by rw [hψ]; exact contDiff_twoProf _ hβ hε
    have hδ : (0 : ℝ) < R / 4 := by positivity
    have hψ0 : ∀ m, ∀ t, t ∉ Ioo (R / 4) (L - R / 4) → ψ m t = 0 := by
      intro m t ht
      rw [hψ]
      refine twoProf_eq_zero _ (testBump_zero hR ?_)
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with ht | ht
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    set sec := twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 with hsec
    -- the trace of the test section
    have hγsec : γ (gReal Pt sec) = twoVec (i, n, r) := by
      have hi : Realify.down (twoComp i (γ (gReal Pt sec))) =
          Realify.down (twoComp i (twoVec (i, n, r))) := by
        rw [hγi, gReal_apply, neckTraceReal_ofSmooth, Realify.down_up]
        refine lp.ext (funext fun m => ?_)
        rw [down_twoComp_twoVec]
        change traceSmooth (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm sec m = _
        rw [hsec, traceSmooth_twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0
          (ha.trans har) (hrb.trans hb) m]
        by_cases hm : m = n
        · subst hm
          simp only [Finset.mem_singleton, if_true, true_and, eX]
          rw [hψ]
          simp only
          rw [twoProf_center _ hε.le (testBump_center hR)]
          have hw : (Real.sqrt (traceWeight ((m : ℝ) + τ₀)) : ℂ) ≠ 0 :=
            sqrt_traceWeight_ne _ m
          change (Real.sqrt (traceWeight ((m : ℝ) + τ₀)) : ℂ) *
            (idxScalar r / (Real.sqrt (traceWeight ((m : ℝ) + τ₀)) : ℂ)) = _
          rw [mul_div_left_comm, div_self hw, mul_one]
        · simp [hm]
      have ho : ∀ j : Fin 2, j ≠ i → Realify.down (twoComp j (γ (gReal Pt sec))) =
          Realify.down (twoComp j (twoVec (i, n, r))) := by
        intro j hj
        have h0 := hγo j hj (twAnnTestFn 𝔛 C.j τ₀ {n} ψ (tw_length_add_log_nonpos C ha hab hb1) hδ
          hψs hψ0 (twTestK_subset_target C ha hab hb hδ))
          (((tsupport_twAnnTestFn 𝔛 C.j τ₀ {n} ψ _ hδ hψs hψ0 _).trans
            (twTestK_subset_openAnn C ha hab hδ)).trans
            fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩)
        have e : gReal Pt sec = Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm C.j
            (twAnnTestFn 𝔛 C.j τ₀ {n} ψ (tw_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
              (twTestK_subset_target C ha hab hb hδ))) := rfl
        rw [e, h0]
        refine lp.ext (funext fun m => ?_)
        rw [down_twoComp_twoVec]
        simp [hj]
        rfl
      fin_cases i
      · refine twoCircle_ext ?_ ?_
        · simpa [twoComp_zero] using hi
        · simpa [twoComp_one] using ho 1 (by decide)
      · refine twoCircle_ext ?_ ?_
        · simpa [twoComp_zero] using ho 0 (by decide)
        · simpa [twoComp_one] using hi
    have hle := ClosedForm_inner_R_le (atlasClosedForm 𝔛 Pt Ar Hm γ hγ) hμ (twoVec (i, n, r))
      (w := gReal Pt sec) hγsec
    -- the energy of the test section
    have hsupp' : ∀ i' z, z ∉ regionPull 𝔛 C.j (annRegion a b) i' →
        complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ sec)
          i' z = 0 ∧
        complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ sec)
          i' z = 0 :=
      fun i' z hz => twSection_supp C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 i' z
        fun h => hz (regionPull_mono (openAnnRegion_subset a b) i' h)
    have hsub := tw_annRegion_subset C ha hab hb
    have hq : (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt sec) (gReal Pt sec) =
        qVa τ₀ L (twRestr C Pt ha hab hb (gReal Pt sec))
          (twRestr C Pt ha hab hb (gReal Pt sec)) := by
      rw [twRestr_graph_q_eq, integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion a b)
        hsub (fun i' z hz => (hsupp' i' z hz).2)]
      exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ sec
    have hm : ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι (gReal Pt sec)‖ ^ 2 =
        mVa τ₀ L (twRestr C Pt ha hab hb (gReal Pt sec))
          (twRestr C Pt ha hab hb (gReal Pt sec)) := by
      rw [twRestr_graph_m_eq, integral_region_scalarDensity_eq Pt _ _ _ _
        (measurableSet_annRegion a b) hsub (fun i' z hz => (hsupp' i' z hz).1)]
      exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ sec
    have hE := tw_qt_twSection C Pt ha hab hb hb1 ha hab hb hμ.le n ψ hδ hψs hψ0 (d := 0)
      (by ring)
    simp only [add_zero] at hE
    rw [ClosedForm.qt_apply, real_inner_self_eq_norm_sq, hq, hm, hE] at hle
    have hmode := modeEnergy_twoProf_le (ν := ν) (μ := μ) (L := L) (κ := κ) (ε := ε) (x₀ := x₀)
      (M := M) (R := R) cc hβ
      (fun y => ⟨(testBump x₀ R hR).nonneg, (testBump x₀ R hR).le_one⟩)
      (fun y hy => by have := hM y hy; rwa [Real.norm_eq_abs] at this)
      (fun y hy => deriv_testBump_eq_zero hR hy)
      (testBump_zero hR (by rw [zero_sub, abs_neg, abs_of_pos hx₀]; linarith))
      (testBump_zero hR (by rw [abs_of_nonneg (by linarith)]; linarith))
      hx₀.le (by linarith) hκ hκ2 hε hM0
    have hψn : ψ n = twoProf cc (testBump x₀ R hR) κ ε x₀ := by rw [hψ]
    rw [hψn] at hle
    have hcc : ‖cc‖ ^ 2 = 1 / traceWeight ν := norm_cc_sq r _ hwpos
    rw [hcc] at hmode
    refine hle.trans ?_
    have hπ : 0 ≤ 2 * π := by positivity
    calc 2 * π * modeEnergy ν μ L (twoProf cc (testBump x₀ R hR) κ ε x₀)
          (deriv (twoProf cc (testBump x₀ R hR) κ ε x₀))
        ≤ 2 * π * (1 / 4 * (1 / traceWeight ν) * Real.exp (2 * κ * ε) * (2 * κ + Kt)) :=
          mul_le_mul_of_nonneg_left hmode hπ
      _ = _ := by field_simp; ring
  -- `ε → 0`
  have ht : Tendsto (fun ε : ℝ => π / 2 * Real.exp (2 * κ * ε) * (2 * κ + Kt) / traceWeight ν)
      (𝓝[>] 0) (𝓝 (π / 2 * Real.exp (2 * κ * 0) * (2 * κ + Kt) / traceWeight ν)) :=
    ((by fun_prop : Continuous fun ε : ℝ =>
      π / 2 * Real.exp (2 * κ * ε) * (2 * κ + Kt) / traceWeight ν).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  rw [mul_zero, Real.exp_zero, mul_one] at hlim
  exact hlim


end Bounds

/-- **Two cut circles with flat collars in charts with disjoint sources.** -/
structure TwTwoChartCut (τ₀ : ℝ) (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  C₁ : TwCollar τ₀ Ar Hm
  C₂ : TwCollar τ₀ Ar Hm
  r₁ : ℝ
  r₂ : ℝ
  lo₁ : C₁.lo < r₁
  hi₁ : r₁ < C₁.hi
  lo₂ : C₂.lo < r₂
  hi₂ : r₂ < C₂.hi
  le₁ : C₁.hi ≤ 1
  le₂ : C₂.hi ≤ 1
  disj : Disjoint (complexFibreLineFrameChart 𝔛 C₁.j).source
    (complexFibreLineFrameChart 𝔛 C₂.j).source

variable (D : TwTwoChartCut τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

namespace TwTwoChartCut

/-- The cut along `|z| = r₁` (chart of `C₁`) and `|z| = r₂` (chart of `C₂`). -/
def toCut : TwoChartCut 𝔛 where
  c₁ := D.C₁.circle D.r₁ D.lo₁ D.hi₁
  c₂ := D.C₂.circle D.r₂ D.lo₂ D.hi₂
  disj := D.disj

/-- **The closed form of the cut.** -/
abbrev form := twoChartClosedForm Pt Ar Hm D.toCut

end TwTwoChartCut

/-- One circle of the cut: the per-circle diagonal bound. -/
theorem tw_circle_diag_entry_le (C : TwCollar τ₀ Ar Hm) (hC1 : C.hi ≤ 1) {r₀ : ℝ} (h₁ : C.lo < r₀)
    (h₂ : r₀ < C.hi)
    (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] TwoCircleTraceSpace)
    (hγ : Function.Surjective γ) (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) = neckTraceReal (C.circle r₀ h₁ h₂) Pt Ar Hm u)
    (hγo : ∀ j : Fin 2, j ≠ i → ∀ U : 𝓓(complexFibreLineFrameTarget 𝔛 C.j, ℂ),
      tsupport U ⊆ openAnnRegion C.lo C.hi →
      twoComp j (γ (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm C.j U))) = 0)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℤ) (r : Bool),
      ⟪((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R t - (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R s)
          (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ ≤
        K / traceWeight ((n : ℝ) + τ₀) ^ 2 := by
  have ht := hs.trans hst
  set a := (C.lo + r₀) / 2
  set b := (r₀ + C.hi) / 2
  have ha : C.lo < a := by simp only [a]; linarith
  have har : a < r₀ := by simp only [a]; linarith
  have hrb : r₀ < b := by simp only [b]; linarith
  have hb : b < C.hi := by simp only [b]; linarith
  have hb1 : b ≤ 1 := by linarith
  have hγi' : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u := hγi
  obtain ⟨M, R, hM0, hR, hU⟩ := tw_R_upper C Pt γ hγ ha har hrb hb hb1 i hγi' hγo
  have hℓ₁ : 0 < Real.log (r₀ / a) := tw_length_pos C ha har
  have hℓ₂ : 0 < Real.log (b / r₀) := tw_length_pos C (ha.trans har) hrb
  have hL : 0 ≤ Real.log (b / a) := (tw_length_pos C ha (har.trans hrb)).le
  set K' := 8 * (t - s) + 2 * Real.log (b / a) * M ^ 2 / R + 16 * Real.log (b / a) * M / R ^ 2 +
    3 / (s * Real.log (r₀ / a) ^ 4) + 3 / (s * Real.log (b / r₀) ^ 4)
  have hK' : 0 ≤ K' := by have : 0 ≤ t - s := by linarith
                          positivity
  have hc0 : 0 < Real.sqrt (min 1 (4 * s)) := Real.sqrt_pos.2 (lt_min one_pos (by linarith))
  refine ⟨π / 2 * K' / Real.sqrt (min 1 (4 * s)), by positivity, fun n r => ?_⟩
  rw [ContinuousLinearMap.sub_apply, inner_sub_left]
  set ν : ℝ := (n : ℝ) + τ₀
  have hw := traceWeight_pos ν
  have hlR := lowR_ge (collarKappa_sq ν hs.le) hs (abs_lt_collarKappa ν hs) hℓ₁
  have hlL := lowL_ge (collarKappa_sq ν hs.le) hs (abs_lt_collarKappa ν hs) hℓ₂
  have hlow : 2 * collarKappa ν s - (3 / (s * Real.log (r₀ / a) ^ 4) +
      3 / (s * Real.log (b / r₀) ^ 4)) / collarKappa ν s ≤
      lowR (collarKappa ν s) ν (Real.log (r₀ / a)) + lowL (collarKappa ν s) ν (Real.log (b / r₀)) := by
    have e : (3 / (s * Real.log (r₀ / a) ^ 4) + 3 / (s * Real.log (b / r₀) ^ 4)) / collarKappa ν s =
        3 / (s * Real.log (r₀ / a) ^ 4 * collarKappa ν s) +
          3 / (s * Real.log (b / r₀) ^ 4 * collarKappa ν s) := by
      rw [add_div, div_div, div_div]
    rw [e]; linarith
  have hg := gap_two_le ν hs hst.le hℓ₁ hℓ₂ hL hM0 hR hlow
  exact entry_le_of_bounds hw hc0 hK' le_rfl (hU t ht n r)
    (tw_R_lower C Pt γ hγ ha har hrb hb i hγi' hs n r) hg

namespace TwTwoChartCut

theorem form_γ_fst (u) : twoComp 0 ((D.form Pt).γ u) =
    neckTraceReal (D.C₁.circle D.r₁ D.lo₁ D.hi₁) Pt Ar Hm u := by
  rw [twoComp_zero]; rfl

theorem form_γ_snd (u) : twoComp 1 ((D.form Pt).γ u) =
    neckTraceReal (D.C₂.circle D.r₂ D.lo₂ D.hi₂) Pt Ar Hm u := by
  rw [twoComp_one]; rfl

theorem form_γ_snd_test (U : 𝓓(complexFibreLineFrameTarget 𝔛 D.C₁.j, ℂ)) :
    twoComp 1 ((D.form Pt).γ
      (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm D.C₁.j U))) = 0 := by
  rw [form_γ_snd, neckTraceReal, Realify.map_apply, Realify.down_up,
    traceGraph_chartGraphTest_eq_zero_of_disjoint Pt Ar Hm _ D.disj U]
  rfl

theorem form_γ_fst_test (U : 𝓓(complexFibreLineFrameTarget 𝔛 D.C₂.j, ℂ)) :
    twoComp 0 ((D.form Pt).γ
      (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm D.C₂.j U))) = 0 := by
  rw [form_γ_fst, neckTraceReal, Realify.map_apply, Realify.down_up,
    traceGraph_chartGraphTest_eq_zero_of_disjoint Pt Ar Hm _ D.disj.symm U]
  rfl

/-- **Diagonal entries of `R(t) − R(s)` are `O(w⁻²)`**, uniformly. -/
theorem diag_entry_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ K : ℝ, ∀ k : TwoIdx,
      ⟪((D.form Pt).R t - (D.form Pt).R s) (twoVec k), twoVec k⟫_ℝ ≤
        K / traceWeight ((k.2.1 : ℝ) + τ₀) ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := tw_circle_diag_entry_le Pt D.C₁ D.le₁ D.lo₁ D.hi₁ _
    (tcTrace_surjective Pt Ar Hm D.toCut) 0 (D.form_γ_fst Pt)
    (fun j hj U _ => by
      have : j = 1 := by fin_cases j <;> simp_all
      subst this; exact D.form_γ_snd_test Pt U) hs hst
  obtain ⟨K₂, hK₂, h₂⟩ := tw_circle_diag_entry_le Pt D.C₂ D.le₂ D.lo₂ D.hi₂ _
    (tcTrace_surjective Pt Ar Hm D.toCut) 1 (D.form_γ_snd Pt)
    (fun j hj U _ => by
      have : j = 0 := by fin_cases j <;> simp_all
      subst this; exact D.form_γ_fst_test Pt U) hs hst
  refine ⟨K₁ + K₂, ?_⟩
  rintro ⟨i, n, r⟩
  have hw := pow_pos (traceWeight_pos ((n : ℝ) + τ₀)) 2
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact (h₁ n r).trans (div_le_div_of_nonneg_right (by linarith) hw.le)
  · exact (h₂ n r).trans (div_le_div_of_nonneg_right (by linarith) hw.le)

/-- **The diagonal sum is finite.** -/
theorem diag_sum_ne_top {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∑' k, ENNReal.ofReal
      ⟪((D.form Pt).R t - (D.form Pt).R s) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≠ ⊤ := by
  obtain ⟨K, hK⟩ := D.diag_entry_le Pt hs hst
  refine ne_top_of_le_ne_top
    (b := ∑' k : TwoIdx, ENNReal.ofReal (K / traceWeight ((k.2.1 : ℝ) + τ₀) ^ 2)) ?_
    (ENNReal.tsum_le_tsum fun k => by
      rw [twoCircleBasis_apply]; exact ENNReal.ofReal_le_ofReal (hK k))
  rw [tsum_twoIdx (fun n => ENNReal.ofReal (K / traceWeight ((n : ℝ) + τ₀) ^ 2))]
  exact ENNReal.mul_ne_top (by simp) (tsum_annulus_bound_ne_top D.C₁.τ_nonneg D.C₁.τ_le K)

/-- **`P(t)` is Hilbert–Schmidt.** -/
theorem isHilbertSchmidt_P {t : ℝ} (ht : 0 < t) : IsHilbertSchmidt ((D.form Pt).P t) :=
  (D.form Pt).isHilbertSchmidt_P_of_diag (half_pos ht) (half_lt_self ht) twoCircleBasis
    (D.diag_sum_ne_top Pt (half_pos ht) (half_lt_self ht))

/-- **Krein trace identity.** -/
theorem trace_identity {t : ℝ} (ht : 0 < t) :
    IsNuclear (((D.form Pt).toFormData t ht).resolvent -
        ((D.form Pt).toFormData t ht).dirichletResolvent) ∧
      IsNuclear (deriv (D.form Pt).R t) ∧
      trace (((D.form Pt).toFormData t ht).resolvent -
          ((D.form Pt).toFormData t ht).dirichletResolvent) =
        trace (((D.form Pt).toFormData t ht).dtnInv ∘L deriv (D.form Pt).R t) :=
  ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs _ ht (D.isHilbertSchmidt_P Pt ht)

end TwTwoChartCut

end ArithCoh.Jorgenson.JoLu.ScalarHS
