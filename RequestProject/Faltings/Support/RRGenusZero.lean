module

public import RequestProject.Faltings.Support.RRGenusZeroCanonical

/-!
# Analytic Riemann–Roch on `X_σ` at genus `0`

`complexFibreAnalyticRiemannRoch_of_genus_zero`: on a compact connected `X_σ` of analytic
genus `0`, `h⁰(D) − h⁰(K − D) = deg D + 1` for every divisor `D`.

Route (there is no holomorphic one-form `ω₀ ≠ 0` at `g = 0`):
* effective Riemann–Roch gives `h⁰(p) = 2 > 1 = h⁰(0)`, hence `f ∈ L(p)` with a simple pole
  at `p` (`rrg0_exists_simplePole`);
* `ω₀ = df` (chart coefficients `deriv f_i`) is a meromorphic one-form with a double pole at
  `p` and holomorphic elsewhere; its order function is chart-independent, never `⊤`
  (identity theorem on the connected `X_σ`), and finitely supported (compactness), so it
  defines `K = div ω₀` with `K(p) = -2`, `K ≥ 0` off `p`, hence `deg K ≥ -2`;
* the normalised `ω₀ ∈ Ω(K)` is a `RRG0CanonicalForm`, and `rrg0_riemannRoch_of_canonical`
  (meromorphic residue theorem, canonical isomorphism, `χ`/antitone argument) concludes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}


local instance rrg0GenusZeroPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### The derivative of a function with a simple pole -/

/-- If `f` has a simple pole at `z₀`, then `f'` has a double pole there. -/
theorem rrg0_deriv_order_of_order_neg_one {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀)
    (ho : meromorphicOrderAt f z₀ = ((-1 : ℤ) : WithTop ℤ)) :
    MeromorphicAt (deriv f) z₀ ∧ meromorphicOrderAt (deriv f) z₀ = ((-2 : ℤ) : WithTop ℤ) := by
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  set h : ℂ → ℂ := fun w => -g w + (w - z₀) * deriv g w with hhdef
  have hh : AnalyticAt ℂ h z₀ :=
    hg.neg.add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
  have hh0 : h z₀ ≠ 0 := by simp [h, hg0]
  have hev : deriv f =ᶠ[𝓝[≠] z₀] fun z => (z - z₀) ^ (-2 : ℤ) • h z := by
    have h1 : ∀ᶠ w in 𝓝[≠] z₀, ∀ᶠ y in 𝓝 w, f y = (y - z₀) ^ (-1 : ℤ) • g y := by
      have := eventually_eventually_nhdsWithin.mpr hfg
      filter_upwards [this, self_mem_nhdsWithin] with w hw hwne
      rwa [IsOpen.nhdsWithin_eq isOpen_compl_singleton hwne] at hw
    filter_upwards [h1, nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
      with w hw hgw hwne
    have hwne' : w - z₀ ≠ 0 := sub_ne_zero.mpr hwne
    have hfun : (fun y => (y - z₀) ^ (-1 : ℤ) • g y) = fun y => (y - z₀)⁻¹ * g y := by
      funext y
      rw [zpow_neg_one, smul_eq_mul]
    have hw' : f =ᶠ[𝓝 w] fun y => (y - z₀) ^ (-1 : ℤ) • g y := hw
    rw [hw'.deriv_eq, hfun]
    have hinv : HasDerivAt (fun y => (y - z₀)⁻¹) (-((w - z₀) ^ 2)⁻¹ * 1) w :=
      (hasDerivAt_inv hwne').comp w ((hasDerivAt_id w).sub_const z₀)
    have hd : HasDerivAt (fun y => (y - z₀)⁻¹ * g y)
        (-((w - z₀) ^ 2)⁻¹ * 1 * g w + (w - z₀)⁻¹ * deriv g w) w :=
      hinv.mul hgw.differentiableAt.hasDerivAt
    rw [hd.deriv, smul_eq_mul, hhdef]
    have : (w - z₀) ^ (-2 : ℤ) = ((w - z₀) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [this]
    field_simp
  have hm : MeromorphicAt (fun z => (z - z₀) ^ (-2 : ℤ) • h z) z₀ :=
    (((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)).zpow (-2)).smul hh.meromorphicAt
  have hm' : MeromorphicAt (deriv f) z₀ := hm.congr hev.symm
  exact ⟨hm', (meromorphicOrderAt_eq_int_iff hm').mpr ⟨h, hh, hh0, hev⟩⟩

/-! ### `df` for `f ∈ L(p)` with a simple pole -/

section DF

variable {p : ComplexRationalPoint C σ}
  (f : complexFibreAnalyticLSubmodule C σ hSmooth
    ((0 : ComplexFibreAnalyticDivisor C σ) + Finsupp.single p (1 : ℤ)))

/-- The chart coefficients of `df`. -/
def rrg0DF (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ := deriv (f.val i) z

theorem rrg0_f_analyticAt {i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target)
    (hzp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ≠ p) : AnalyticAt ℂ (f.val i) z :=
  f.property.1 i z hz (by simp [Ne.symm hzp])

theorem rrg0DF_analyticAt {i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target)
    (hzp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ≠ p) : AnalyticAt ℂ (rrg0DF f i) z :=
  (rrg0_f_analyticAt f hz hzp).deriv

theorem rrg0DF_transition {i j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)).source)
    (hzp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ≠ p) :
    rrg0DF f i z = rrg0DF f j (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)) z) * deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)) z := by
  have hev : f.val i =ᶠ[𝓝 z] (f.val j ∘ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j))) := by
    filter_upwards [((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)).open_source.mem_nhds hz] with w hw
    exact f.property.2.2.1 i j w hw
  have hTz : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)) z) = (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).left_inv hz.2
  have hfj : AnalyticAt ℂ (f.val j) (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)) z) :=
    rrg0_f_analyticAt f ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).map_source hz.2) (by rw [hTz]; exact hzp)
  have hT : DifferentiableAt ℂ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)) z :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i j) z hz).differentiableAt
  unfold rrg0DF
  rw [hev.deriv_eq]
  exact (hfj.differentiableAt.hasDerivAt.comp z hT.hasDerivAt).deriv

/-- Orders of `df` do not depend on the chart. -/
theorem rrg0DF_order_chart {i j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {q : ComplexRationalPoint C σ} (hi : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).source)
    (hj : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).source) :
    meromorphicOrderAt (rrg0DF f j) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) = meromorphicOrderAt (rrg0DF f i) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) q) := by
  classical
  set T := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) with hTdef
  have hz : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q ∈ T.source := by
    refine ⟨(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).map_source hj, ?_⟩
    change (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).source
    rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).left_inv hj]
    exact hi
  have hT := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j i _ hz
  have hT' := complexFibreFrameTransition_deriv_ne_zero C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j i hz
  have hTan := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j i).deriv _ hz
  have heq : rrg0DF f j =ᶠ[𝓝[≠] ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q)] (deriv T) * (rrg0DF f i ∘ T) := by
    filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hz),
      complexFibreRR_eventually_ne_not_mem (S := {p}) hz.1] with w hw hwp
    have hwp' : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm w ≠ p := fun h => hwp.2 (Finset.mem_singleton.mpr h)
    rw [rrg0DF_transition f hw hwp']
    change _ = deriv T w * rrg0DF f i (T w)
    ring
  have hTq : T ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) = (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) q := by
    change (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q)) = _
    rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).left_inv hj]
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul_of_ne_zero hTan hT',
    meromorphicOrderAt_comp_of_deriv_ne_zero hT hT', hTq]

variable (hfo : meromorphicOrderAt (f.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
  (complexFibreRRCentreAt (hSmooth := hSmooth) p) = ((-1 : ℤ) : WithTop ℤ))

include hfo in
theorem rrg0DF_order_p {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} (hj : p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).source) :
    meromorphicOrderAt (rrg0DF f j) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) p) = ((-2 : ℤ) : WithTop ℤ) := by
  set c := complexFibreRRChartAt (hSmooth := hSmooth) p
  have hc : p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) p
  have hct : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).target := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hc
  have hm : MeromorphicAt (f.val c) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p) := complexFibreRRL_meromorphicAt f hct
  rw [rrg0DF_order_chart f hc hj]
  exact (rrg0_deriv_order_of_order_neg_one hm hfo).2

/-- The order of `df` at a point, in the chart chosen there. -/
def rrg0OrdDF (q : ComplexRationalPoint C σ) : WithTop ℤ :=
  meromorphicOrderAt (rrg0DF f (complexFibreRRChartAt (hSmooth := hSmooth) q))
    ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreRRChartAt (hSmooth := hSmooth) q)) q)

theorem rrg0OrdDF_chart {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {q : ComplexRationalPoint C σ} (hj : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).source) :
    meromorphicOrderAt (rrg0DF f j) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) = rrg0OrdDF f q :=
  rrg0DF_order_chart f (complexFibreRRChartAt_mem (hSmooth := hSmooth) q) hj

include hfo in
theorem rrg0OrdDF_p : rrg0OrdDF f p = ((-2 : ℤ) : WithTop ℤ) :=
  rrg0DF_order_p f hfo (complexFibreRRChartAt_mem (hSmooth := hSmooth) p)

theorem rrg0OrdDF_nonneg {q : ComplexRationalPoint C σ} (hq : q ≠ p) : 0 ≤ rrg0OrdDF f q := by
  set c := complexFibreRRChartAt (hSmooth := hSmooth) q
  have hc : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
  exact (rrg0DF_analyticAt f ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hc) (by rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).left_inv hc]; exact hq)).meromorphicOrderAt_nonneg

include hfo in
theorem rrg0DF_meromorphicAt {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    MeromorphicAt (rrg0DF f j) z := by
  by_cases hzp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z = p
  · apply meromorphicAt_of_meromorphicOrderAt_ne_zero
    have hq : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).source := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).map_target hz
    rw [hzp] at hq
    have h := rrg0DF_order_p f hfo hq
    have hz' : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) p = z := by rw [← hzp, (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).right_inv hz]
    rw [hz'] at h
    rw [h]
    decide
  · exact (rrg0DF_analyticAt f hz hzp).meromorphicAt

include hfo in
/-- Near a point of finite order, `df` has order `0` at every other nearby point. -/
theorem rrg0OrdDF_local (q : ComplexRationalPoint C σ) (hq : rrg0OrdDF f q ≠ ⊤) :
    ∃ U : Set (ComplexRationalPoint C σ), IsOpen U ∧ q ∈ U ∧
      ∀ q' ∈ U, q' ≠ q → rrg0OrdDF f q' = 0 := by
  classical
  letI := complexRationalPoint_t2Space C σ
  set c := complexFibreRRChartAt (hSmooth := hSmooth) q
  have hc : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
  have hct : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).target := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hc
  have hm := rrg0DF_meromorphicAt f hfo hct
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hq
  obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
  let W' : Set (ComplexRationalPoint C σ) := if q = p then univ else {p}ᶜ
  have hW'o : IsOpen W' := by
    by_cases h : q = p
    · simp only [W', if_pos h, isOpen_univ]
    · simp only [W', if_neg h]
      exact isOpen_compl_singleton
  have hqW' : q ∈ W' := by
    by_cases h : q = p
    · simp only [W', if_pos h, mem_univ]
    · simp only [W', if_neg h]
      exact h
  refine ⟨(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source ∩ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) ⁻¹' V ∩ W',
    ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).continuousOn.isOpen_inter_preimage (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).open_source hVo).inter hW'o,
    ⟨⟨hc, hzV⟩, hqW'⟩, ?_⟩
  rintro q' ⟨⟨hq's, hq'V⟩, hq'W⟩ hne'
  have hq'p : q' ≠ p := by
    by_cases h : q = p
    · rw [← h]; exact hne'
    · simp only [W', if_neg h] at hq'W
      exact hq'W
  have hne'' : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) q' ≠ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) q := fun h => hne' ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).injOn hq's hc h)
  have hv : rrg0DF f c ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) q') ≠ 0 := hVsub hq'V hne''
  have han : AnalyticAt ℂ (rrg0DF f c) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) q') :=
    rrg0DF_analyticAt f ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hq's) (by rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).left_inv hq's]; exact hq'p)
  rw [← rrg0OrdDF_chart f hq's, han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hv]
  rfl

include hfo in
/-- `df` vanishes identically near no point (identity theorem on the connected `X_σ`). -/
theorem rrg0OrdDF_ne_top [ConnectedSpace (ComplexRationalPoint C σ)]
    (q : ComplexRationalPoint C σ) : rrg0OrdDF f q ≠ ⊤ := by
  classical
  let Z : Set (ComplexRationalPoint C σ) := {x | rrg0OrdDF f x = ⊤}
  have hpZ : p ∉ Z := by
    change rrg0OrdDF f p ≠ ⊤
    rw [rrg0OrdDF_p f hfo]
    exact WithTop.coe_ne_top
  have hZo : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hxp : x ≠ p := fun h => hpZ (h ▸ hx)
    set c := complexFibreRRChartAt (hSmooth := hSmooth) x
    have hc : x ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) x
    have hct : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) x ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).target := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hc
    have han : AnalyticAt ℂ (rrg0DF f c) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) x) :=
      rrg0DF_analyticAt f hct (by rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).left_inv hc]; exact hxp)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp h0
      refine ⟨(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source ∩ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) ⁻¹' V, ?_,
        (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).continuousOn.isOpen_inter_preimage (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).open_source hVo, ⟨hc, hzV⟩⟩
      rintro y ⟨hys, hyV⟩
      change rrg0OrdDF f y = ⊤
      rw [← rrg0OrdDF_chart f hys, meromorphicOrderAt_eq_top_iff]
      filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hyV)] with w hw
      exact hVsub hw
    · exfalso
      have hz := meromorphicOrderAt_eq_top_iff.mp (show meromorphicOrderAt (rrg0DF f c)
        ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) x) = ⊤ by rw [rrg0OrdDF_chart f hc]; exact hx)
      obtain ⟨w, h1, h2⟩ := (hne.and hz).exists
      exact h1 h2
  have hZc : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨U, hUo, hxU, hU⟩ := rrg0OrdDF_local f hfo x hx
    refine ⟨U, fun y hy => ?_, hUo, hxU⟩
    by_cases hyx : y = x
    · rw [hyx]; exact hx
    · change rrg0OrdDF f y ≠ ⊤
      rw [hU y hy hyx]
      exact WithTop.coe_ne_top
  rcases isClopen_iff.mp ⟨hZc, hZo⟩ with h | h
  · intro hq
    have : q ∈ Z := hq
    rw [h] at this
    exact this
  · exact absurd (h ▸ mem_univ p) hpZ

include hfo in
theorem rrg0OrdDF_finite [ConnectedSpace (ComplexRationalPoint C σ)] :
    {q | (rrg0OrdDF f q).untop₀ ≠ 0}.Finite := by
  classical
  letI : CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ
  have hloc := fun q => rrg0OrdDF_local f hfo q (rrg0OrdDF_ne_top f hfo q)
  choose U hUo hqU hU using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hqU q⟩)
  refine (t.finite_toSet).subset fun x hx => ?_
  obtain ⟨q, hqt, hxq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  by_contra hxt
  have hne : x ≠ q := fun h => hxt (h ▸ hqt)
  apply hx
  rw [hU q x hxq hne]
  rfl

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- **`K = div(df)`.** -/
def rrg0DivDF : ComplexFibreAnalyticDivisor C σ :=
  Finsupp.ofSupportFinite (fun q => (rrg0OrdDF f q).untop₀) (rrg0OrdDF_finite f hfo)

theorem rrg0DivDF_apply (q : ComplexRationalPoint C σ) :
    rrg0DivDF f hfo q = (rrg0OrdDF f q).untop₀ := rfl

theorem rrg0DivDF_order {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    meromorphicOrderAt (rrg0DF f j) z = ((rrg0DivDF f hfo ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z) : ℤ) : WithTop ℤ) := by
  have h := rrg0OrdDF_chart f ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).map_target hz)
  rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).right_inv hz] at h
  rw [h, rrg0DivDF_apply, WithTop.coe_untop₀_of_ne_top (rrg0OrdDF_ne_top f hfo _)]

theorem rrg0DivDF_p : rrg0DivDF f hfo p = -2 := by
  rw [rrg0DivDF_apply, rrg0OrdDF_p f hfo]
  rfl

theorem rrg0DivDF_nonneg {q : ComplexRationalPoint C σ} (hq : q ≠ p) : 0 ≤ rrg0DivDF f hfo q := by
  rw [rrg0DivDF_apply]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (rrg0OrdDF_ne_top f hfo q)
  have h0 := rrg0OrdDF_nonneg f hq
  rw [← hn] at h0 ⊢
  exact_mod_cast h0

theorem rrg0DivDF_deg : -2 ≤ complexFibreAnalyticDivisorDeg (rrg0DivDF f hfo) := by
  classical
  set Kd := rrg0DivDF f hfo
  set R : ComplexFibreAnalyticDivisor C σ := Kd - Finsupp.single p (-2 : ℤ) with hR
  have hsplit : Kd = Finsupp.single p (-2 : ℤ) + R := by rw [hR]; abel
  have hrest : ∀ q, 0 ≤ R q := by
    intro q
    rw [hR, Finsupp.coe_sub, Pi.sub_apply]
    by_cases hq : q = p
    · subst hq
      rw [Finsupp.single_eq_same, rrg0DivDF_p f hfo]
      norm_num
    · rw [Finsupp.single_eq_of_ne hq, sub_zero]
      exact rrg0DivDF_nonneg f hfo hq
  have hdeg0 : 0 ≤ complexFibreAnalyticDivisorDeg R := by
    unfold complexFibreAnalyticDivisorDeg
    exact Finset.sum_nonneg fun q _ => hrest q
  rw [hsplit, complexFibreAnalyticDivisorDeg_add, complexFibreAnalyticDivisorDeg_single]
  linarith

/-- The normalised `df ∈ Ω(K)`. -/
def rrg0FormDF : complexFibreAnalyticOmegaSubmodule C σ hSmooth (rrg0DivDF f hfo) := by
  classical
  have hpS : p ∈ (rrg0DivDF f hfo).support := by
    rw [Finsupp.mem_support_iff, rrg0DivDF_p f hfo]
    norm_num
  have hnp : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ), (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∉ (rrg0DivDF f hfo).support → (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ≠ p :=
    fun i z h h' => h (h' ▸ hpS)
  exact ⟨complexFibreRRNormalize (hSmooth := hSmooth) (rrg0DivDF f hfo).support (rrg0DivDF f hfo)
      (rrg0DF f),
    complexFibreRRNormalize_memOmega _ _ (fun q hq => Finsupp.mem_support_iff.mpr hq) _
      (fun i z hz hS => rrg0DF_analyticAt f hz (hnp i z hS))
      (fun i z hz _ => ⟨rrg0DF_meromorphicAt f hfo hz, (rrg0DivDF_order f hfo hz).ge⟩)
      (fun i j z hz hS => rrg0DF_transition f hz (hnp i z hS))⟩

/-- **The canonical form `df`.** -/
def rrg0CanonicalDF : RRG0CanonicalForm C σ hSmooth where
  divisor := rrg0DivDF f hfo
  form := rrg0FormDF f hfo
  order j z hz := by
    change meromorphicOrderAt (complexFibreRRNormalize (rrg0DivDF f hfo).support
      (rrg0DivDF f hfo) (rrg0DF f) j) z = _
    rw [meromorphicOrderAt_congr (complexFibreRRNormalize_eventually (hSmooth := hSmooth)
      (rrg0DivDF f hfo).support (rrg0DivDF f hfo) (rrg0DF f) hz)]
    exact rrg0DivDF_order f hfo hz

end DF

/-! ### A function with a simple pole -/

/-- At genus `0`, some `f ∈ L(p)` has a simple pole at `p`. -/
theorem rrg0_exists_simplePole [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : complexFibreAnalyticGenus C σ hSmooth = 0) (p : ComplexRationalPoint C σ) :
    ∃ f : complexFibreAnalyticLSubmodule C σ hSmooth
        ((0 : ComplexFibreAnalyticDivisor C σ) + Finsupp.single p (1 : ℤ)),
      meromorphicOrderAt (f.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
        (complexFibreRRCentreAt (hSmooth := hSmooth) p) = ((-1 : ℤ) : WithTop ℤ) := by
  classical
  have hRR := (complexFibreAnalyticRiemannRochAt_of_nonneg C σ hSmooth
    (Finsupp.single p (1 : ℤ)) (fun q => by
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num)).2.2
  rw [complexFibreAnalyticDivisorDeg_single, hg] at hRR
  have h0 := complexFibreAnalyticL_zero_finrank C σ hSmooth
  have hA : Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth 0) <
      Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
        ((0 : ComplexFibreAnalyticDivisor C σ) + Finsupp.single p 1)) := by
    rw [zero_add]
    omega
  obtain ⟨f, hf⟩ := complexFibreAnalyticL_jump_exists 0 p hA
  refine ⟨f, complexFibreRR_order_exact (n := 0) ?_ (by simpa using hf)⟩
  set c := complexFibreRRChartAt (hSmooth := hSmooth) p
  have hc : p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) p
  have := complexFibreRRL_order_ge f ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hc)
  rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).left_inv hc] at this
  simpa using this

/-! ### The theorem -/

variable (C σ hSmooth) in
/-- **Analytic Riemann–Roch on `X_σ` for every divisor, `g = 0`.** -/
theorem complexFibreAnalyticRiemannRoch_of_genus_zero [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : complexFibreAnalyticGenus C σ hSmooth = 0) :
    ComplexFibreAnalyticRiemannRoch C σ hSmooth := by
  obtain ⟨p⟩ : Nonempty (ComplexRationalPoint C σ) := inferInstance
  obtain ⟨f, hfo⟩ := rrg0_exists_simplePole hg p
  exact rrg0_riemannRoch_of_canonical hg (rrg0CanonicalDF f hfo) (rrg0DivDF_deg f hfo)

end ArithCoh.Archimedean
