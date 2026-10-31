module

public import RequestProject.Jorgenson.Gluing.CappedHSLower

/-!
# Two-sided Dirichlet upper bound at a cut circle with a flat collar (B6 / T2)

Setting of `CappedHSLower`: `F = atlasClosedForm 𝔛 Pt Ar Hm γ hγ`, the `i`-th trace component is
the circle trace at `|z| = r₀` of a flat collar `C`, and the other component kills chart tests of
`C.j` (`hγo`; for the two-chart cut this is the cross vanishing). For
`C.lo < a < r₀ < b < C.hi` (`b ≤ 1`), testing the Dirichlet principle on the smooth section
`fcSection` with the two-sided profile `twoProf` (`ε > 0`) and letting `ε → 0`:

* `fc_R_upper`: there are `M ≥ 0`, `R > 0` with, for all `μ > 0`, `n`, `r`,
  `⟪R(μ) b_{(i,n,r)}, b_{(i,n,r)}⟫ ≤ π/2 · (2κ + L ((M² + 2κM) e^{−κR/2})) / w`,
  `L = log (b/a)`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (C : FlatCollar Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] TwoCircleTraceSpace)
  (hγ : Function.Surjective γ)
variable {a r₀ b : ℝ} (ha : C.lo < a) (har : a < r₀) (hrb : r₀ < b) (hb : b < C.hi) (hb1 : b ≤ 1)

/-- **Dirichlet principle** for a closed form. -/
theorem ClosedForm_inner_R_le {V B H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : ClosedForm V B H) {μ : ℝ} (hμ : 0 < μ) (φ : B) {w : V} (hw : F.γ w = φ) :
    ⟪F.R μ φ, φ⟫_ℝ ≤ F.qt μ w w := by
  rw [F.R_of_pos hμ]
  exact CollarDtN.inner_dtn_le (F.toFormData μ hμ) φ hw

include ha har hrb hb hb1 in
set_option maxHeartbeats 8000000 in
/-- **Two-sided Dirichlet upper bound** at the circle `|z| = r₀`. -/
theorem fc_R_upper (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u)
    (hγo : ∀ j : Fin 2, j ≠ i → ∀ U : 𝓓(complexFibreLineFrameTarget 𝔛 C.j, ℂ),
      twoComp j (γ (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm C.j U))) = 0) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R μ (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ ≤
        π / 2 * (2 * collarKappa ((n : ℝ) + 1 / 2) μ + Real.log (b / a) *
          ((M ^ 2 + 2 * collarKappa ((n : ℝ) + 1 / 2) μ * M) *
            Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hab : a < b := har.trans hrb
  have hapos : 0 < a := C.lo_pos.trans ha
  have hr₀ : 0 < r₀ := hapos.trans har
  have hbpos : 0 < b := hr₀.trans hrb
  set L := Real.log (b / a) with hLd
  set x₀ := Real.log (r₀ / a) with hx₀d
  have hx₀ : 0 < x₀ := fc_length_pos C ha har
  have hLx : 0 < Real.log (b / r₀) := fc_length_pos C (ha.trans har) hrb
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
  set ν : ℝ := (n : ℝ) + 1 / 2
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
    set sec := fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 with hsec
    -- the trace of the test section
    have hγsec : γ (gReal Pt sec) = twoVec (i, n, r) := by
      have hi : Realify.down (twoComp i (γ (gReal Pt sec))) =
          Realify.down (twoComp i (twoVec (i, n, r))) := by
        rw [hγi, gReal_apply, neckTraceReal_ofSmooth, Realify.down_up]
        refine lp.ext (funext fun m => ?_)
        rw [down_twoComp_twoVec]
        change traceSmooth (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm sec m = _
        rw [hsec, traceSmooth_fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0
          (ha.trans har) (hrb.trans hb) m]
        by_cases hm : m = n
        · subst hm
          simp only [Finset.mem_singleton, if_true, true_and, eX]
          rw [hψ]
          simp only
          rw [twoProf_center _ hε.le (testBump_center hR)]
          have hw : (Real.sqrt (traceWeight ((m : ℝ) + 1 / 2)) : ℂ) ≠ 0 :=
            sqrt_traceWeight_ne _ m
          change (Real.sqrt (traceWeight ((m : ℝ) + 1 / 2)) : ℂ) *
            (idxScalar r / (Real.sqrt (traceWeight ((m : ℝ) + 1 / 2)) : ℂ)) = _
          rw [mul_div_left_comm, div_self hw, mul_one]
        · simp [hm]
      have ho : ∀ j : Fin 2, j ≠ i → Realify.down (twoComp j (γ (gReal Pt sec))) =
          Realify.down (twoComp j (twoVec (i, n, r))) := by
        intro j hj
        have h0 := hγo j hj (annTestFn 𝔛 C.j {n} ψ (fc_length_add_log_nonpos C ha hab hb1) hδ
          hψs hψ0 (fcTestK_subset_target C ha hab hb hδ))
        have e : gReal Pt sec = Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm C.j
            (annTestFn 𝔛 C.j {n} ψ (fc_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
              (fcTestK_subset_target C ha hab hb hδ))) := rfl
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
      fun i' z hz => fcSection_supp C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 i' z
        fun h => hz (regionPull_mono (openAnnRegion_subset a b) i' h)
    have hsub := fc_annRegion_subset C ha hab hb
    have hq : (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt sec) (gReal Pt sec) =
        qVa (1 / 2) L (fcRestr C Pt ha hab hb (gReal Pt sec))
          (fcRestr C Pt ha hab hb (gReal Pt sec)) := by
      rw [fcRestr_graph_q_eq, integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion a b)
        hsub (fun i' z hz => (hsupp' i' z hz).2)]
      exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ sec
    have hm : ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι (gReal Pt sec)‖ ^ 2 =
        mVa (1 / 2) L (fcRestr C Pt ha hab hb (gReal Pt sec))
          (fcRestr C Pt ha hab hb (gReal Pt sec)) := by
      rw [fcRestr_graph_m_eq, integral_region_scalarDensity_eq Pt _ _ _ _
        (measurableSet_annRegion a b) hsub (fun i' z hz => (hsupp' i' z hz).1)]
      exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ sec
    have hE := fc_qt_fcSection C Pt ha hab hb hb1 ha hab hb hμ.le n ψ hδ hψs hψ0 (d := 0)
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

end ArithCoh.Jorgenson.Gluing.CappedHS
