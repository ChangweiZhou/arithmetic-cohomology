module

public import RequestProject.Jorgenson.JoLu.ScalarHSChart

/-!
# R3b, generic layer: test sections in a flat collar of twist `τ₀`

The verbatim analogue of `CappedHSSection` for `TwCollar τ₀`. The only twist-dependent input is
the chart function of a finite synthesis: `twAnnTest τ c s ψ`
(`z ↦ Σₙ∈s |z|^{-τ} (z/|z|)ⁿ ψₙ(log |z| − c)`, for `τ = ½` this is `annTest`), whose
`τ`-twisted frame is the finite synthesis (`cylFrame_twAnnTest`). Then:

* `twSection`, `twSection_supp`, `cylMode_cylFrame_twSection`, `traceSmooth_twSection`;
* `tw_qt_twSection`: the annulus energy of a single-mode section is
  `2π · modeEnergy (n + τ₀) μ (log (q/p)) ψₙ ψₙ'`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarHS

/-! ### The chart function of a twisted finite synthesis -/

/-- **The chart function of a finite synthesis of twist `τ`**:
`z ↦ Σₙ∈s e^{-τ log|z|} (z/|z|)ⁿ ψₙ(log |z| − c)`. -/
def twAnnTest (τ c : ℝ) (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ s, (Real.exp (-(τ * Real.log ‖z‖)) : ℂ) * (z / (‖z‖ : ℂ)) ^ n * ψ n (Real.log ‖z‖ - c)

/-- **The `τ`-twisted frame of `twAnnTest` is the finite synthesis.** -/
theorem cylFrame_twAnnTest (τ c : ℝ) (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (t θ : ℝ) :
    cylFrame τ (twAnnTest τ c s ψ) (t + c) θ = ∑ n ∈ s, twChar τ n θ * ψ n t := by
  rw [cylFrame, twAnnTest, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cyl_div_norm, norm_cyl, Real.log_exp, add_sub_cancel_right, ← Complex.exp_int_mul,
    Complex.ofReal_exp, twChar]
  have e : ∀ A B C : ℂ, Complex.exp A * (Complex.exp B * Complex.exp C * ψ n t) =
      Complex.exp (A + B + C) * ψ n t := fun A B C => by
    rw [Complex.exp_add, Complex.exp_add]; ring
  rw [e]
  congr 2
  push_cast
  ring

section Support

variable {τ c L δ : ℝ} {s : Finset ℤ} {ψ : ℤ → ℝ → ℂ}

theorem twAnnTest_eq_zero (hcL : L + c ≤ 0) (hδ : 0 ≤ δ)
    (hψ : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) {z : ℂ}
    (hz : ¬ (Real.exp (c + δ) < ‖z‖ ∧ ‖z‖ < Real.exp (c + (L - δ)))) :
    twAnnTest τ c s ψ z = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [hψ n _ fun h => hz ?_, mul_zero]
  by_cases h0 : z = 0
  · subst h0
    simp only [norm_zero, Real.log_zero, zero_sub] at h
    exact absurd h.2 (by linarith)
  · have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_log hp]; exact Real.exp_lt_exp.mpr (by linarith [h.1])
    · rw [← Real.exp_log hp]; exact Real.exp_lt_exp.mpr (by linarith [h.2])

theorem contDiff_twAnnTest (hcL : L + c ≤ 0) (hδ : 0 < δ) (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) : ContDiff ℝ ∞ (twAnnTest τ c s ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hb : Metric.ball (0 : ℂ) (Real.exp (c + δ)) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds _ (Real.exp_pos _)
    filter_upwards [hb] with w hw
    refine twAnnTest_eq_zero hcL hδ.le hψ fun h => ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    linarith [h.1]
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hnp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
      (Real.contDiffAt_log.mpr hnp.ne').comp z hn
    refine ContDiffAt.sum fun n _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (Real.exp (-(τ * Real.log ‖w‖)) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hlog).neg)
    have hq : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hn).inv
        (Complex.ofReal_ne_zero.mpr hnp.ne'))
    have hq0 : z / (‖z‖ : ℂ) ≠ 0 :=
      div_ne_zero hz (Complex.ofReal_ne_zero.mpr hnp.ne')
    have hpow : ContDiffAt ℝ ∞ (fun u : ℂ => u ^ n) (z / (‖z‖ : ℂ)) :=
      ((analyticAt_id (𝕜 := ℂ)).zpow hq0).contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ n) z :=
      ContDiffAt.comp (g := fun u : ℂ => u ^ n) z hpow hq
    have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => ψ n (Real.log ‖w‖ - c)) z :=
      (hψs n).contDiffAt.comp z (hlog.sub contDiffAt_const)
    exact (h1.mul h2).mul h3

theorem tsupport_twAnnTest_subset (hcL : L + c ≤ 0) (hδ : 0 ≤ δ)
    (hψ : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) :
    tsupport (twAnnTest τ c s ψ) ⊆ annTestK c L δ := by
  refine closure_minimal (fun z hz => ?_) ((isCompact_annTestK c L δ).isClosed)
  by_contra h
  exact hz (twAnnTest_eq_zero hcL hδ hψ fun h' => h ⟨h'.1.le, h'.2.le⟩)

end Support

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- **The chart test function of a smooth finite synthesis of twist `τ`.** -/
def twAnnTestFn (j : 𝔛.ι) (τ : ℝ) {c L δ : ℝ} (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (hcL : L + c ≤ 0)
    (hδ : 0 < δ) (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0)
    (hK : annTestK c L δ ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ) :=
  ⟨twAnnTest τ c s ψ, contDiff_twAnnTest hcL hδ hψs hψ0,
    HasCompactSupport.intro (isCompact_annTestK c L δ) fun _ hz =>
      twAnnTest_eq_zero hcL hδ.le hψ0 fun h => hz ⟨h.1.le, h.2.le⟩,
    (tsupport_twAnnTest_subset hcL hδ.le hψ0).trans hK⟩

theorem tsupport_twAnnTestFn (j : 𝔛.ι) (τ : ℝ) {c L δ : ℝ} (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ)
    (hcL : L + c ≤ 0) (hδ : 0 < δ) (hψs) (hψ0) (hK) :
    tsupport (twAnnTestFn 𝔛 j τ (c := c) (L := L) (δ := δ) s ψ hcL hδ hψs hψ0 hK) ⊆
      annTestK c L δ :=
  tsupport_twAnnTest_subset hcL hδ.le hψ0

end Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {τ₀ : ℝ} {Ar : ComplexFibreSmoothAreaDensity 𝔛}
  {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (C : TwCollar τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

section Sections

variable {a b : ℝ} (ha : C.lo < a) (hab : a < b) (hb : b < C.hi) (hb1 : b ≤ 1)

include ha hab in
theorem twTestK_subset_openAnn {δ : ℝ} (hδ : 0 < δ) :
    annTestK (Real.log a) (Real.log (b / a)) δ ⊆ openAnnRegion a b := by
  have hρ₁ : 0 < a := C.lo_pos.trans ha
  have hρ₂ : 0 < b := hρ₁.trans hab
  have hadd := tw_length_add C ha hab
  intro z hz
  refine ⟨?_, ?_⟩
  · have : a < Real.exp (Real.log a + δ) := by
      rw [Real.exp_add, Real.exp_log hρ₁]
      exact lt_mul_of_one_lt_right hρ₁ (Real.one_lt_exp_iff.mpr hδ)
    exact lt_of_lt_of_le this hz.1
  · have : Real.exp (Real.log a + (Real.log (b / a) - δ)) < b := by
      rw [show Real.log a + (Real.log (b / a) - δ) = Real.log b - δ by linarith,
        Real.exp_sub, Real.exp_log hρ₂]
      exact div_lt_self hρ₂ (Real.one_lt_exp_iff.mpr hδ)
    exact lt_of_le_of_lt hz.2 this

include ha hab hb in
theorem twTestK_subset_target {δ : ℝ} (hδ : 0 < δ) :
    annTestK (Real.log a) (Real.log (b / a)) δ ⊆ (complexFibreLineFrameChart 𝔛 C.j).target :=
  ((twTestK_subset_openAnn C ha hab hδ).trans (openAnnRegion_subset a b)).trans
    (tw_annRegion_subset C ha hab hb)

include ha hab hb1 in
theorem tw_length_add_log_nonpos : Real.log (b / a) + Real.log a ≤ 0 := by
  rw [tw_length_add C ha hab]
  exact Real.log_nonpos ((C.lo_pos.trans ha).trans hab).le hb1

/-- **The global section of a smooth finite synthesis** supported in `a < |z| < b`. -/
def twSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (Real.log (b / a) - δ) → ψ n t = 0) :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm :=
  (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (complexFibreGlobalChartTestSection 𝔛 C.j
      (twAnnTestFn 𝔛 C.j τ₀ s ψ (tw_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
        (twTestK_subset_target C ha hab hb hδ)))

theorem twSection_equiv (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0) :
    complexFibreLineEnergySectionEquiv _ _ _ _ (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0) =
      complexFibreGlobalChartTestSection 𝔛 C.j
        (twAnnTestFn 𝔛 C.j τ₀ s ψ (tw_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
          (twTestK_subset_target C ha hab hb hδ)) :=
  LinearEquiv.apply_symm_apply _ _

/-- **The section is supported in the open annulus**, in every chart. -/
theorem twSection_supp (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0) :
    ∀ i z, z ∉ regionPull 𝔛 C.j (openAnnRegion a b) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) i z = 0 := by
  intro i z hz
  have hR := (tsupport_twAnnTestFn 𝔛 C.j τ₀ s ψ (tw_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
    (twTestK_subset_target C ha hab hb hδ)).trans (twTestK_subset_openAnn C ha hab hδ)
  have key := globalChartTest_supp 𝔛 C.j _ hR i z hz
  rw [twSection_equiv]
  exact key

/-- The cylinder frame of the section is the shifted finite synthesis, on the whole strip. -/
theorem cylFrame_twSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0)
    {t' : ℝ} (ht : t' ∈ C.strip) (θ : ℝ) :
    cylFrame τ₀ (chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
        (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j) t' θ =
      (finSynth τ₀ s ψ (fun n => deriv (ψ n))).1 (t' - Real.log a) θ := by
  have hmem := C.cyl_mem_target_of_strip ht θ
  have hval : chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
      (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j (cyl t' θ) =
        twAnnTest τ₀ (Real.log a) s ψ (cyl t' θ) := by
    rw [chartRep_eq_coeff _ _ hmem, twSection_equiv,
      complexFibreOriginalLineCoefficient_supportedChartTest_self]
    rfl
  have e : cylFrame τ₀ (chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
      (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j) t' θ =
        cylFrame τ₀ (twAnnTest τ₀ (Real.log a) s ψ) (t' - Real.log a + Real.log a) θ := by
    rw [sub_add_cancel, cylFrame, cylFrame, hval]
  rw [e, cylFrame_twAnnTest]
  rfl

/-- **The modes of the section** at a log-radius in the strip. -/
theorem cylMode_cylFrame_twSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs) (hψ0) {t' : ℝ} (ht : t' ∈ C.strip) (m : ℤ) :
    cylMode τ₀ (cylFrame τ₀ (chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
        (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j)) m t' =
      if m ∈ s then ψ m (t' - Real.log a) else 0 := by
  rw [← cylMode_finSynth_fst τ₀ s ψ (fun n => deriv (ψ n)) m (t' - Real.log a)]
  unfold cylMode
  congr 1
  funext θ
  rw [cylFrame_twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 ht θ]

/-- **The trace of the section at the cut circle `|z| = r` of the collar.** -/
theorem traceSmooth_twSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0)
    {r : ℝ} (h₁ : C.lo < r) (h₂ : r < C.hi) (m : ℤ) :
    traceSmooth (C.circle r h₁ h₂) Pt Ar Hm (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0) m =
      (Real.sqrt (traceWeight ((m : ℝ) + τ₀)) : ℂ) *
        (if m ∈ s then ψ m (Real.log r - Real.log a) else 0) := by
  rw [traceSmooth_apply, traceCoord_eq_cylMode]
  change (Real.sqrt (traceWeight (m + τ₀)) : ℂ) * cylMode τ₀ (cylFrame τ₀
    (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _
      (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j)) m (Real.log r) = _
  rw [cylMode_cylFrame_twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 (C.log_mem_strip h₁ h₂) m]

/-- The modes of the shifted triple of the section. -/
theorem cylMode_fcG_twSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs) (hψ0) (c : ℝ) {x : ℝ} (hx : x + c ∈ C.strip) (m : ℤ) :
    cylMode τ₀ (twG C c (complexFibreLineEnergySectionEquiv _ _ _ _
        (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0))) m x =
      if m ∈ s then ψ m (x + c - Real.log a) else 0 := by
  rw [← cylMode_cylFrame_twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 hx m]
  unfold cylMode
  congr 1
  funext θ
  rw [twG_of_mem C _ _ hx]

/-- The `s`-derivative modes of the shifted triple of the section. -/
theorem cylMode_fcGs_twSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0) (c : ℝ) {x : ℝ} (hx : x + c ∈ C.strip) (m : ℤ) :
    cylMode τ₀ (twGs C c (complexFibreLineEnergySectionEquiv _ _ _ _
        (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0))) m x =
      if m ∈ s then deriv (ψ m) (x + c - Real.log a) else 0 := by
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)
  have hG := twTriple_cylinderC1 C c f
  have hxI : x ∈ Ioo (Real.log C.lo - c) (Real.log C.hi - c) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := hasDerivAt_cylMode hG m hxI
  have hev : cylMode τ₀ (twG C c f) m =ᶠ[𝓝 x]
      fun y => if m ∈ s then ψ m (y + c - Real.log a) else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
    exact cylMode_fcG_twSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 c
      (⟨by linarith [hy.1], by linarith [hy.2]⟩ : y + c ∈ C.strip) m
  have h2 : HasDerivAt (fun y => if m ∈ s then ψ m (y + c - Real.log a) else 0)
      (if m ∈ s then deriv (ψ m) (x + c - Real.log a) else 0) x := by
    split_ifs
    · have hd := ((hψs m).differentiable (by simp) (x + c - Real.log a)).hasDerivAt
      have hh : HasDerivAt (fun y : ℝ => y + c - Real.log a) 1 x := by
        simpa using ((hasDerivAt_id x).add_const c).sub_const (Real.log a)
      simpa using hd.scomp x hh
    · exact hasDerivAt_const x _
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **The collar energy of a single-mode section**: on a sub-collar `[p, q]` of the flat collar,
`q_μ(ρ_{pq} u) = 2π · modeEnergy (n + τ₀) μ (log (q/p)) ψₙ(· + d) ψₙ'(· + d)`,
`d = log p − log a`. -/
theorem tw_qt_twSection {p q : ℝ} (kp : C.lo < p) (kpq : p < q) (kq : q < C.hi) {μ : ℝ}
    (hμ : 0 ≤ μ) (n : ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0) {d : ℝ} (hd : d = Real.log p - Real.log a) :
    qVa τ₀ (Real.log (q / p))
        (twRestr C Pt kp kpq kq (gReal Pt (twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0)))
        (twRestr C Pt kp kpq kq (gReal Pt (twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0))) +
      μ * mVa τ₀ (Real.log (q / p))
        (twRestr C Pt kp kpq kq (gReal Pt (twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0)))
        (twRestr C Pt kp kpq kq (gReal Pt (twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0))) =
      2 * π * modeEnergy ((n : ℝ) + τ₀) μ (Real.log (q / p)) (fun x => ψ n (x + d))
        (fun x => deriv (ψ n) (x + d)) := by
  have hL : 0 ≤ Real.log (q / p) := (tw_length_pos C kp kpq).le
  have hLc : Real.log (q / p) + Real.log p = Real.log q := tw_length_add C kp kpq
  have hcs := C.log_mem_strip kp (kpq.trans kq)
  have hqs := C.log_mem_strip (kp.trans kpq) kq
  rw [twRestr_graph, qt_ΦVa hL μ]
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0) with hf
  change cylEnergy μ (Real.log (q / p)) (twG C (Real.log p) f) (twGs C (Real.log p) f)
    (twGθ C (Real.log p) f) = _
  have hG := twTriple_cylinderC1 C (Real.log p) f
  have hS := hasSum_modeEnergy hG hL (by linarith [hcs.1]) (by linarith [hqs.2]) hμ
  have hstrip : ∀ x ∈ Icc 0 (Real.log (q / p)), x + Real.log p ∈ C.strip := fun x hx =>
    ⟨by linarith [hcs.1, hx.1], by linarith [hqs.2, hx.2]⟩
  have key : ∀ m : ℤ, modeEnergy ((m : ℝ) + τ₀) μ (Real.log (q / p))
      (cylMode τ₀ (twG C (Real.log p) f) m) (cylMode τ₀ (twGs C (Real.log p) f) m) =
      if m = n then modeEnergy ((n : ℝ) + τ₀) μ (Real.log (q / p)) (fun x => ψ n (x + d))
        (fun x => deriv (ψ n) (x + d)) else 0 := by
    intro m
    rw [modeEnergy_congr (g₂ := fun x => if m ∈ ({n} : Finset ℤ) then
        ψ m (x + Real.log p - Real.log a) else 0)
      (g₂' := fun x => if m ∈ ({n} : Finset ℤ) then
        deriv (ψ m) (x + Real.log p - Real.log a) else 0) hL
      (fun x hx => cylMode_fcG_twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 _ (hstrip x hx) m)
      (fun x hx => cylMode_fcGs_twSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 _ (hstrip x hx) m)]
    by_cases hm : m = n
    · subst hm
      simp only [Finset.mem_singleton, if_true, hd, add_sub_assoc]
    · simp only [Finset.mem_singleton, hm, if_false]
      simp [modeEnergy]
  simp_rw [key] at hS
  have hu := hS.unique (hasSum_ite_eq n _)
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [← hu]
  field_simp

end Sections

end ArithCoh.Jorgenson.JoLu.ScalarHS
