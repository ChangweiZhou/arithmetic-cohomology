module

public import RequestProject.Jorgenson.Gluing.HilbertSchmidtNS
public import RequestProject.Jorgenson.Gluing.CollarDtNDensity

/-!
# Test sections supported in a neck annulus: traces and energies (B6 / `hdd`, T1)

For a smooth finite synthesis `ψ` on an annulus `(a, b)` of the flat neck (`4|τ| < a < b < ¼`),
the global section `annDensitySection` (extension by zero from the neck chart) has:

* `cylMode_cylFrame_annDensitySection`: its `m`-th mode at the log-radius `t'` is
  `ψₘ(t' − log a)` (`m ∈ s`) or `0`;
* `collar_qt_annDensitySection`: for a single mode `s = {n}`, the energy `q_μ` of its
  restriction to a collar `[p, q]` is `2π · modeEnergy (n+½) μ ℓ ψₙ(· + d) ψₙ'(· + d)`,
  `d = log p − log a`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

theorem annRegion_self (r : ℝ) : annRegion r r = ∅ := by
  ext z; simp only [annRegion, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
  intro h; linarith [h.1, h.2]

section Sections

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {a b : ℝ} (ka : 4 * ‖τ.value‖ < a) (kab : a < b) (kb : b < 1 / 4)

/-- The cylinder frame of the density section is the shifted finite synthesis. -/
theorem cylFrame_annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs)
    (hψ0) {t' : ℝ} (ht : t' ∈ neckStrip τ) (θ : ℝ) :
    cylFrame (1 / 2) (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0))
        (Sum.inr ())) t' θ =
      (finSynth (1 / 2) s ψ (fun n => deriv (ψ n))).1 (t' - Real.log a) θ := by
  have ht' : t' - Real.log a + Real.log a ∈ neckStrip τ := by rw [sub_add_cancel]; exact ht
  have h := annG_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0
    ht' θ
  rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ ht', sub_add_cancel] at h
  exact h

/-- **The modes of the density section** at a log-radius in the neck strip. -/
theorem cylMode_cylFrame_annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs) (hψ0) {t' : ℝ} (ht : t' ∈ neckStrip τ) (m : ℤ) :
    cylMode (1 / 2) (cylFrame (1 / 2) (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0))
        (Sum.inr ()))) m t' = if m ∈ s then ψ m (t' - Real.log a) else 0 := by
  rw [← cylMode_finSynth_fst (1 / 2) s ψ (fun n => deriv (ψ n)) m (t' - Real.log a)]
  unfold cylMode
  congr 1
  funext θ
  rw [cylFrame_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0 ht θ]

/-- The modes of the collar triple of the density section. -/
theorem cylMode_annG_annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs) (hψ0) (c : ℝ) {x : ℝ} (hx : x + c ∈ neckStrip τ) (m : ℤ) :
    cylMode (1 / 2) (annG B τ S P e₁ e₂ he₁ he₂ hcharts c (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0))) m x =
      if m ∈ s then ψ m (x + c - Real.log a) else 0 := by
  rw [← cylMode_cylFrame_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ
    hψs hψ0 hx m]
  unfold cylMode
  congr 1
  funext θ
  rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ hx]

/-- The `s`-derivative modes of the collar triple of the density section. -/
theorem cylMode_annGs_annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0) (c : ℝ) {x : ℝ} (hx : x + c ∈ neckStrip τ) (m : ℤ) :
    cylMode (1 / 2) (annGs B τ S P e₁ e₂ he₁ he₂ hcharts c (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0))) m x =
      if m ∈ s then deriv (ψ m) (x + c - Real.log a) else 0 := by
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs hψ0)
  have hG := annTriple_cylinderC1 B τ S P e₁ e₂ he₁ he₂ hcharts c f
  have hxI : x ∈ Ioo (Real.log ‖τ.value‖ - c) (0 - c) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := hasDerivAt_cylMode hG m hxI
  have hev : cylMode (1 / 2) (annG B τ S P e₁ e₂ he₁ he₂ hcharts c f) m =ᶠ[𝓝 x]
      fun y => if m ∈ s then ψ m (y + c - Real.log a) else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
    exact cylMode_annG_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb s ψ hδ hψs
      hψ0 c (⟨by linarith [hy.1], by linarith [hy.2]⟩ : y + c ∈ neckStrip τ) m
  have h2 : HasDerivAt (fun y => if m ∈ s then ψ m (y + c - Real.log a) else 0)
      (if m ∈ s then deriv (ψ m) (x + c - Real.log a) else 0) x := by
    split_ifs
    · have hd := ((hψs m).differentiable (by simp) (x + c - Real.log a)).hasDerivAt
      have hh : HasDerivAt (fun y : ℝ => y + c - Real.log a) 1 x := by
        simpa using ((hasDerivAt_id x).add_const c).sub_const (Real.log a)
      simpa using hd.scomp x hh
    · exact hasDerivAt_const x _
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **The collar energy of a single-mode density section**: on a collar `[p, q]` of the flat
neck, `q_μ(ρ_{pq} u) = 2π · modeEnergy (n + ½) μ ℓ ψₙ(· + d) ψₙ'(· + d)`, `d = log p − log a`. -/
theorem collar_qt_annDensitySection {p q : ℝ} (kp : 4 * ‖τ.value‖ < p) (kpq : p < q)
    (kq : q < 1 / 4) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0) {d : ℝ} (hd : d = Real.log p - Real.log a) :
    qVa (1 / 2) (Real.log (q / p))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt kp kpq kq
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
            (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0)))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt kp kpq kq
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
            (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0))) +
      μ * mVa (1 / 2) (Real.log (q / p))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt kp kpq kq
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
            (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0)))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt kp kpq kq
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
            (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0))) =
      2 * π * modeEnergy ((n : ℝ) + 1 / 2) μ (Real.log (q / p)) (fun x => ψ n (x + d))
        (fun x => deriv (ψ n) (x + d)) := by
  have hL : 0 ≤ Real.log (q / p) := annLength_nonneg τ kp.le kpq
  have hLc : Real.log (q / p) + Real.log p = Real.log q := annLength_add τ kp.le kpq
  have hcs := log_mem_neckStrip τ (r := p) (by have := norm_nonneg τ.value; linarith) (by linarith)
  have hqs := log_mem_neckStrip τ (r := q)
    (by have := norm_nonneg τ.value; linarith) (by linarith)
  rw [annRestr_graph, qt_ΦVa hL μ]
  change cylEnergy μ (Real.log (q / p)) (annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log p)
      (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0)))
    (annGs B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log p) (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0)))
    (annGθ B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log p) (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0))) = _
  have hG := annTriple_cylinderC1 B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log p)
    (complexFibreLineEnergySectionEquiv _ _ _ _
      (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0))
  have hS := hasSum_modeEnergy hG hL (by linarith [hcs.1]) (by linarith [hqs.2]) hμ
  have hstrip : ∀ x ∈ Icc 0 (Real.log (q / p)), x + Real.log p ∈ neckStrip τ := fun x hx =>
    ⟨by linarith [hcs.1, hx.1], by linarith [hqs.2, hx.2]⟩
  have key : ∀ m : ℤ, modeEnergy ((m : ℝ) + 1 / 2) μ (Real.log (q / p))
      (cylMode (1 / 2) (annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log p)
        (complexFibreLineEnergySectionEquiv _ _ _ _
          (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0))) m)
      (cylMode (1 / 2) (annGs B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log p)
        (complexFibreLineEnergySectionEquiv _ _ _ _
          (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb {n} ψ hδ hψs hψ0))) m) =
      if m = n then modeEnergy ((n : ℝ) + 1 / 2) μ (Real.log (q / p)) (fun x => ψ n (x + d))
        (fun x => deriv (ψ n) (x + d)) else 0 := by
    intro m
    rw [modeEnergy_congr (g₂ := fun x => if m ∈ ({n} : Finset ℤ) then
        ψ m (x + Real.log p - Real.log a) else 0)
      (g₂' := fun x => if m ∈ ({n} : Finset ℤ) then
        deriv (ψ m) (x + Real.log p - Real.log a) else 0) hL
      (fun x hx => cylMode_annG_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
        {n} ψ hδ hψs hψ0 _ (hstrip x hx) m)
      (fun x hx => cylMode_annGs_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
        {n} ψ hδ hψs hψ0 _ (hstrip x hx) m)]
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

end ArithCoh.Jorgenson.Gluing.CollarDtN
