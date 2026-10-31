module

public import RequestProject.Jorgenson.Gluing.CappedHSChart

/-!
# Test sections supported in a flat collar (B6 / T2, generic layer)

The analogue of `annDensitySection` (`CollarDtNDensity`) and of `OutsideHSSection` for an
arbitrary flat collar `C : FlatCollar Ar Hm` of a line atlas: for an annulus `a < |z| < b`
inside the collar (`C.lo < a < b < C.hi`, `b ≤ 1`) and a smooth finite synthesis
`ψ : ℤ → ℝ → ℂ` supported in `(δ, log (b/a) − δ)`,

* `fcSection`: the global smooth section (extension by zero of the chart test function);
* `fcSection_supp`: it is supported (both coefficients) in the pull-backs of `a < |z| < b`;
* `cylMode_cylFrame_fcSection`: its NS cylinder modes are `ψₘ(t − log a)` (`m ∈ s`), `0` else;
* `traceSmooth_fcSection`: its trace at the cut circle `|z| = r` of the collar;
* `fc_qt_fcSection`: its annulus energy on `[a, b]` is `2π · modeEnergy (n + ½) μ (log (b/a)) ψₙ ψₙ'`
  (single mode `s = {n}`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (C : FlatCollar Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

section Sections

variable {a b : ℝ} (ha : C.lo < a) (hab : a < b) (hb : b < C.hi) (hb1 : b ≤ 1)

include ha hab in
theorem fcTestK_subset_openAnn {δ : ℝ} (hδ : 0 < δ) :
    annTestK (Real.log a) (Real.log (b / a)) δ ⊆ openAnnRegion a b := by
  have hρ₁ : 0 < a := C.lo_pos.trans ha
  have hρ₂ : 0 < b := hρ₁.trans hab
  have hadd := fc_length_add C ha hab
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
theorem fcTestK_subset_target {δ : ℝ} (hδ : 0 < δ) :
    annTestK (Real.log a) (Real.log (b / a)) δ ⊆ (complexFibreLineFrameChart 𝔛 C.j).target :=
  ((fcTestK_subset_openAnn C ha hab hδ).trans (openAnnRegion_subset a b)).trans
    (fc_annRegion_subset C ha hab hb)

include ha hab hb1 in
theorem fc_length_add_log_nonpos : Real.log (b / a) + Real.log a ≤ 0 := by
  rw [fc_length_add C ha hab]
  exact Real.log_nonpos ((C.lo_pos.trans ha).trans hab).le hb1

/-- **The global section of a smooth finite synthesis** supported in `a < |z| < b`. -/
def fcSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (Real.log (b / a) - δ) → ψ n t = 0) :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm :=
  (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (complexFibreGlobalChartTestSection 𝔛 C.j
      (annTestFn 𝔛 C.j s ψ (fc_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
        (fcTestK_subset_target C ha hab hb hδ)))

theorem fcSection_equiv (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0) :
    complexFibreLineEnergySectionEquiv _ _ _ _ (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0) =
      complexFibreGlobalChartTestSection 𝔛 C.j
        (annTestFn 𝔛 C.j s ψ (fc_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
          (fcTestK_subset_target C ha hab hb hδ)) :=
  LinearEquiv.apply_symm_apply _ _

/-- **The section is supported in the open annulus**, in every chart. -/
theorem fcSection_supp (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0) :
    ∀ i z, z ∉ regionPull 𝔛 C.j (openAnnRegion a b) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) i z = 0 := by
  intro i z hz
  have hR := (tsupport_annTestFn 𝔛 C.j s ψ (fc_length_add_log_nonpos C ha hab hb1) hδ hψs hψ0
    (fcTestK_subset_target C ha hab hb hδ)).trans (fcTestK_subset_openAnn C ha hab hδ)
  have key := globalChartTest_supp 𝔛 C.j _ hR i z hz
  rw [fcSection_equiv]
  exact key

/-- The cylinder frame of the section is the shifted finite synthesis, on the whole strip. -/
theorem cylFrame_fcSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0)
    {t' : ℝ} (ht : t' ∈ C.strip) (θ : ℝ) :
    cylFrame (1 / 2) (chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
        (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j) t' θ =
      (finSynth (1 / 2) s ψ (fun n => deriv (ψ n))).1 (t' - Real.log a) θ := by
  have hmem := C.cyl_mem_target_of_strip ht θ
  have hval : chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
      (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j (cyl t' θ) =
        annTest (Real.log a) s ψ (cyl t' θ) := by
    rw [chartRep_eq_coeff _ _ hmem, fcSection_equiv,
      complexFibreOriginalLineCoefficient_supportedChartTest_self]
    rfl
  have e : cylFrame (1 / 2) (chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
      (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j) t' θ =
        cylFrame (1 / 2) (annTest (Real.log a) s ψ) (t' - Real.log a + Real.log a) θ := by
    rw [sub_add_cancel, cylFrame, cylFrame, hval]
  rw [e, cylFrame_annTest]
  rfl

/-- **The modes of the section** at a log-radius in the strip. -/
theorem cylMode_cylFrame_fcSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs) (hψ0) {t' : ℝ} (ht : t' ∈ C.strip) (m : ℤ) :
    cylMode (1 / 2) (cylFrame (1 / 2) (chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _
        (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j)) m t' =
      if m ∈ s then ψ m (t' - Real.log a) else 0 := by
  rw [← cylMode_finSynth_fst (1 / 2) s ψ (fun n => deriv (ψ n)) m (t' - Real.log a)]
  unfold cylMode
  congr 1
  funext θ
  rw [cylFrame_fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 ht θ]

/-- **The trace of the section at the cut circle `|z| = r` of the collar.** -/
theorem traceSmooth_fcSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0)
    {r : ℝ} (h₁ : C.lo < r) (h₂ : r < C.hi) (m : ℤ) :
    traceSmooth (C.circle r h₁ h₂) Pt Ar Hm (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0) m =
      (Real.sqrt (traceWeight ((m : ℝ) + 1 / 2)) : ℂ) *
        (if m ∈ s then ψ m (Real.log r - Real.log a) else 0) := by
  rw [traceSmooth_apply, traceCoord_eq_cylMode]
  change (Real.sqrt (traceWeight (m + 1 / 2)) : ℂ) * cylMode (1 / 2) (cylFrame (1 / 2)
    (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _
      (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)) C.j)) m (Real.log r) = _
  rw [cylMode_cylFrame_fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 (C.log_mem_strip h₁ h₂) m]

/-- The modes of the shifted triple of the section. -/
theorem cylMode_fcG_fcSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs) (hψ0) (c : ℝ) {x : ℝ} (hx : x + c ∈ C.strip) (m : ℤ) :
    cylMode (1 / 2) (fcG C c (complexFibreLineEnergySectionEquiv _ _ _ _
        (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0))) m x =
      if m ∈ s then ψ m (x + c - Real.log a) else 0 := by
  rw [← cylMode_cylFrame_fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 hx m]
  unfold cylMode
  congr 1
  funext θ
  rw [fcG_of_mem C _ _ hx]

/-- The `s`-derivative modes of the shifted triple of the section. -/
theorem cylMode_fcGs_fcSection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0) (c : ℝ) {x : ℝ} (hx : x + c ∈ C.strip) (m : ℤ) :
    cylMode (1 / 2) (fcGs C c (complexFibreLineEnergySectionEquiv _ _ _ _
        (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0))) m x =
      if m ∈ s then deriv (ψ m) (x + c - Real.log a) else 0 := by
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0)
  have hG := fcTriple_cylinderC1 C c f
  have hxI : x ∈ Ioo (Real.log C.lo - c) (Real.log C.hi - c) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := hasDerivAt_cylMode hG m hxI
  have hev : cylMode (1 / 2) (fcG C c f) m =ᶠ[𝓝 x]
      fun y => if m ∈ s then ψ m (y + c - Real.log a) else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
    exact cylMode_fcG_fcSection C Pt ha hab hb hb1 s ψ hδ hψs hψ0 c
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
`q_μ(ρ_{pq} u) = 2π · modeEnergy (n + ½) μ (log (q/p)) ψₙ(· + d) ψₙ'(· + d)`,
`d = log p − log a`. -/
theorem fc_qt_fcSection {p q : ℝ} (kp : C.lo < p) (kpq : p < q) (kq : q < C.hi) {μ : ℝ}
    (hμ : 0 ≤ μ) (n : ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0) {d : ℝ} (hd : d = Real.log p - Real.log a) :
    qVa (1 / 2) (Real.log (q / p))
        (fcRestr C Pt kp kpq kq (gReal Pt (fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0)))
        (fcRestr C Pt kp kpq kq (gReal Pt (fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0))) +
      μ * mVa (1 / 2) (Real.log (q / p))
        (fcRestr C Pt kp kpq kq (gReal Pt (fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0)))
        (fcRestr C Pt kp kpq kq (gReal Pt (fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0))) =
      2 * π * modeEnergy ((n : ℝ) + 1 / 2) μ (Real.log (q / p)) (fun x => ψ n (x + d))
        (fun x => deriv (ψ n) (x + d)) := by
  have hL : 0 ≤ Real.log (q / p) := (fc_length_pos C kp kpq).le
  have hLc : Real.log (q / p) + Real.log p = Real.log q := fc_length_add C kp kpq
  have hcs := C.log_mem_strip kp (kpq.trans kq)
  have hqs := C.log_mem_strip (kp.trans kpq) kq
  rw [fcRestr_graph, qt_ΦVa hL μ]
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0) with hf
  change cylEnergy μ (Real.log (q / p)) (fcG C (Real.log p) f) (fcGs C (Real.log p) f)
    (fcGθ C (Real.log p) f) = _
  have hG := fcTriple_cylinderC1 C (Real.log p) f
  have hS := hasSum_modeEnergy hG hL (by linarith [hcs.1]) (by linarith [hqs.2]) hμ
  have hstrip : ∀ x ∈ Icc 0 (Real.log (q / p)), x + Real.log p ∈ C.strip := fun x hx =>
    ⟨by linarith [hcs.1, hx.1], by linarith [hqs.2, hx.2]⟩
  have key : ∀ m : ℤ, modeEnergy ((m : ℝ) + 1 / 2) μ (Real.log (q / p))
      (cylMode (1 / 2) (fcG C (Real.log p) f) m) (cylMode (1 / 2) (fcGs C (Real.log p) f) m) =
      if m = n then modeEnergy ((n : ℝ) + 1 / 2) μ (Real.log (q / p)) (fun x => ψ n (x + d))
        (fun x => deriv (ψ n) (x + d)) else 0 := by
    intro m
    rw [modeEnergy_congr (g₂ := fun x => if m ∈ ({n} : Finset ℤ) then
        ψ m (x + Real.log p - Real.log a) else 0)
      (g₂' := fun x => if m ∈ ({n} : Finset ℤ) then
        deriv (ψ m) (x + Real.log p - Real.log a) else 0) hL
      (fun x hx => cylMode_fcG_fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 _ (hstrip x hx) m)
      (fun x hx => cylMode_fcGs_fcSection C Pt ha hab hb hb1 {n} ψ hδ hψs hψ0 _ (hstrip x hx) m)]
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

end ArithCoh.Jorgenson.Gluing.CappedHS
