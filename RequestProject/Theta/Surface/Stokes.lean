module

public import RequestProject.Theta.Surface.PartitionIndependence
public import RequestProject.Theta.Surface.ChartedSpace
public import RequestProject.Theta.Analytic.PlanarStokes
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Stokes on a compact surface: `∫_M df ∧ dg = 0` (T5 sub-plan, step H2, global form)

* `jac F G = ∂ₓF ∂ᵧG − ∂ᵧF ∂ₓG`, the coefficient of `dF ∧ dG`; `jac_comp`: for a holomorphic
  change of variables, `J(F∘τ, G∘τ) = |τ'|² J(F, G)∘τ`; the product rule `jac_mul_right`;
* `integral_jac_eq_zero_of_contDiffOn`: planar Stokes with `F` only defined on an open set
  containing the support of `G` (bump cut-off);
* `atlasIsManifoldReal`: the same charts make `M` a real smooth manifold;
  `exists_smoothChartPartition`: a smooth partition of unity subordinate to the charts (Mathlib's
  `SmoothPartitionOfUnity.exists_isSubordinate`);
* `ChartSmooth S f`: `f : M → ℝ` is smooth in every chart; `chartSmooth_of_contMDiff`;
* `wedgeIntegral P f g = Σᵢ ∫_{targetᵢ} ρᵢ J(fᵢ, gᵢ) = ∫_M df ∧ dg`;
* **`wedgeIntegral_eq_zero`**: `∫_M df ∧ dg = 0` for smooth `f, g` on a compact surface.
  Proof: `ρᵢ J(F, G) = J(F, ρᵢG) − G J(F, ρᵢ)`; the first term integrates to `0` by planar Stokes,
  the second sums to `0` over `i` after moving to the charts of a second partition, since
  `Σᵢ ρᵢ = 1`.
-/

@[expose] public noncomputable section

open Set Topology Complex MeasureTheory Filter
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

/-! ### The Jacobian `J(F, G)` -/

/-- `J(F, G) = ∂ₓF ∂ᵧG − ∂ᵧF ∂ₓG`, the coefficient of `dF ∧ dG = J(F, G) dx ∧ dy`. -/
def jac (F G : ℂ → ℝ) (z : ℂ) : ℝ :=
  dirDeriv F 1 z * dirDeriv G I z - dirDeriv F I z * dirDeriv G 1 z

theorem covector_det_mul (L₁ L₂ : ℂ →L[ℝ] ℝ) (a : ℂ) :
    L₁ (a * 1) * L₂ (a * I) - L₁ (a * I) * L₂ (a * 1) =
      normSq a * (L₁ 1 * L₂ I - L₁ I * L₂ 1) := by
  have h1 : a * 1 = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp
  have h2 : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp
  rw [h1, h2]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [normSq_apply]
  ring

theorem fderiv_comp_holo {F : ℂ → ℝ} {τ : ℂ → ℂ} {a z : ℂ} (hτ : HasDerivAt τ a z)
    (hF : DifferentiableAt ℝ F (τ z)) (v : ℂ) :
    fderiv ℝ (F ∘ τ) z v = fderiv ℝ F (τ z) (a * v) := by
  have hτ' := hτ.hasFDerivAt.restrictScalars ℝ
  rw [(hF.hasFDerivAt.comp z hτ').fderiv]
  simp [mul_comm]

/-- **Change of variables for 2-forms**: `J(F∘τ, G∘τ) = |τ'|² J(F, G)∘τ` for holomorphic `τ`. -/
theorem jac_comp {F G : ℂ → ℝ} {τ : ℂ → ℂ} {a z : ℂ} (hτ : HasDerivAt τ a z)
    (hF : DifferentiableAt ℝ F (τ z)) (hG : DifferentiableAt ℝ G (τ z)) :
    jac (F ∘ τ) (G ∘ τ) z = normSq a * jac F G (τ z) := by
  unfold jac dirDeriv
  rw [fderiv_comp_holo hτ hF, fderiv_comp_holo hτ hF, fderiv_comp_holo hτ hG,
    fderiv_comp_holo hτ hG]
  exact covector_det_mul _ _ a

theorem jac_congr {F₁ F₂ G₁ G₂ : ℂ → ℝ} {z : ℂ} (hF : F₁ =ᶠ[𝓝 z] F₂) (hG : G₁ =ᶠ[𝓝 z] G₂) :
    jac F₁ G₁ z = jac F₂ G₂ z := by
  unfold jac dirDeriv
  rw [hF.fderiv_eq, hG.fderiv_eq]

theorem jac_eq_zero_of_right_const {F G : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hG : G =ᶠ[𝓝 z] fun _ => c) : jac F G z = 0 := by
  unfold jac dirDeriv
  rw [hG.fderiv_eq, fderiv_const_apply]
  simp

/-- The product rule `J(F, RG) = R J(F, G) + G J(F, R)`. -/
theorem jac_mul_right {F R G : ℂ → ℝ} {z : ℂ} (hR : DifferentiableAt ℝ R z)
    (hG : DifferentiableAt ℝ G z) :
    jac F (fun w => R w * G w) z = R z * jac F G z + G z * jac F R z := by
  unfold jac dirDeriv
  rw [fderiv_fun_mul hR hG]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem jac_sum_right {ι : Type*} (s : Finset ι) {F : ℂ → ℝ} {R : ι → ℂ → ℝ} {z : ℂ}
    (hR : ∀ k ∈ s, DifferentiableAt ℝ (R k) z) :
    jac F (fun w => ∑ k ∈ s, R k w) z = ∑ k ∈ s, jac F (R k) z := by
  unfold jac dirDeriv
  rw [fderiv_fun_sum hR]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- **Planar Stokes, local form**: `∫ J(F, G) = 0` when `G` is `C²` with compact support inside
an open set `U` on which `F` is `C²`. -/
theorem integral_jac_eq_zero_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G)
    (hGU : tsupport G ⊆ U) : ∫ z, jac F G z = 0 := by
  obtain ⟨L, hL, hGL, hLU⟩ := exists_compact_between hGc hU hGU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ)
    (n := 2) (isClosed_tsupport G) hGL
  have hχ : ContDiff ℝ 2 χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have hF' : ContDiff ℝ 2 (fun z => χ z * F z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hz))
    · have hzL : z ∉ L := fun h => hz (hLU h)
      have hev : (fun z => χ z * F z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hzL] with w hw
        rw [hχ0 w hw, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have heq : ∀ z, jac F G z = jac (fun z => χ z * F z) G z := by
    intro z
    by_cases hz : z ∈ tsupport G
    · have h1 : ∀ᶠ w in 𝓝 z, χ w = 1 := hχ1.filter_mono (nhds_le_nhdsSet hz)
      refine jac_congr ?_ EventuallyEq.rfl
      filter_upwards [h1] with w hw
      rw [hw, one_mul]
    · have h0 := (notMem_tsupport_iff_eventuallyEq.mp hz)
      rw [jac_eq_zero_of_right_const (c := 0) h0, jac_eq_zero_of_right_const (c := 0) h0]
  simp_rw [heq]
  exact integral_dx_dy_sub_dy_dx_eq_zero hF' hG hGc

/-! ### The real smooth structure and smooth chart partitions -/

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- The charts of a finite holomorphic atlas also make `M` a real smooth manifold. -/
theorem atlasIsManifoldReal :
    letI := atlasChartedSpace S
    IsManifold 𝓘(ℝ, ℂ) ∞ M := by
  letI := atlasChartedSpace S
  apply isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ M
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have h := (groupoid_contDiff (S.holo i j)).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, Set.range_id, inter_univ] using h

/-- `f : M → ℝ` is smooth in every chart of the atlas. -/
def ChartSmooth (f : M → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f ∘ (S.chart i).symm) (S.chart i).target

/-- Smooth functions for the real manifold structure are smooth in every chart. -/
theorem chartSmooth_of_contMDiff {f : M → ℝ}
    (hf : letI := atlasChartedSpace S; ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f) : ChartSmooth S f := by
  letI := atlasChartedSpace S
  haveI := atlasIsManifoldReal S
  intro i
  have he : S.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  have h := (contMDiffOn_iff_of_mem_maximalAtlas' he
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (n := ∞) (0 : ℝ)) subset_rfl
    (mapsTo_univ _ _)).1 hf.contMDiffOn
  simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    (S.chart i).image_source_eq_target] using h

/-- A partition of unity subordinate to the charts whose functions are smooth. -/
structure SmoothChartPartition extends ChartPartition S where
  smooth : ∀ i, ChartSmooth S (toPartitionOfUnity i)

/-- Smooth chart partitions exist (Mathlib's smooth partitions of unity). -/
theorem exists_smoothChartPartition [CompactSpace M] [T2Space M] :
    Nonempty (SmoothChartPartition S) := by
  letI := atlasChartedSpace S
  haveI := atlasIsManifoldReal S
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i => (S.chart i).source) (fun i => (S.chart i).open_source)
    (fun p _ => mem_iUnion.2 (S.cover p))
  exact ⟨⟨⟨f.toPartitionOfUnity, hf⟩, fun i => chartSmooth_of_contMDiff S (f i).contMDiff⟩⟩

/-! ### Chart calculus -/

variable {S}

theorem ChartSmooth.differentiableAt {f : M → ℝ} (hf : ChartSmooth S f) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) : DifferentiableAt ℝ (f ∘ (S.chart i).symm) z :=
  ((hf i).differentiableOn (by simp)).differentiableAt ((S.chart i).open_target.mem_nhds hz)

theorem ChartSmooth.mul {f g : M → ℝ} (hf : ChartSmooth S f) (hg : ChartSmooth S g) :
    ChartSmooth S (fun p => f p * g p) := fun i => (hf i).mul (hg i)

theorem continuousOn_jac {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (hG : ContDiffOn ℝ ∞ G U) : ContinuousOn (jac F G) U := by
  have hd : ∀ {H : ℂ → ℝ}, ContDiffOn ℝ ∞ H U → ∀ v, ContinuousOn (dirDeriv H v) U :=
    fun hH v => (hH.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  exact ((hd hF 1).mul (hd hG I)).sub ((hd hF I).mul (hd hG 1))

theorem comp_symm_eventually_zero {ψ : M → ℝ} {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hψ : (S.chart i).symm z ∉ tsupport ψ) : (ψ ∘ (S.chart i).symm) =ᶠ[𝓝 z] fun _ => 0 := by
  have h := ((S.chart i).continuousAt_symm hz).preimage_mem_nhds
    ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hψ)
  filter_upwards [h] with w hw
  change ψ ((S.chart i).symm w) = 0
  exact image_eq_zero_of_notMem_tsupport hw

theorem comp_symm_eventuallyEq_transition (f : M → ℝ) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    (f ∘ (S.chart i).symm) =ᶠ[𝓝 z] (f ∘ (S.chart j).symm) ∘ transition S.chart i j := by
  filter_upwards [(transition S.chart i j).open_source.mem_nhds hz] with w hw
  change f ((S.chart i).symm w) = f ((S.chart j).symm ((S.chart j) ((S.chart i).symm w)))
  have hw2 : (S.chart i).symm w ∈ (S.chart j).source := hw.2
  rw [(S.chart j).left_inv hw2]

/-- The chart representatives of `df ∧ dg` transform by `|τ'|²`. -/
theorem jac_chart_change {f g : M → ℝ} (hf : ChartSmooth S f) (hg : ChartSmooth S g)
    (i j : S.ι) {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    jac (f ∘ (S.chart i).symm) (g ∘ (S.chart i).symm) z =
      normSq (deriv (transition S.chart i j) z) *
        jac (f ∘ (S.chart j).symm) (g ∘ (S.chart j).symm) (transition S.chart i j z) := by
  have hτz : transition S.chart i j z ∈ (S.chart j).target :=
    ((transition S.chart i j).map_source hz).1
  rw [jac_congr (comp_symm_eventuallyEq_transition f i j hz)
    (comp_symm_eventuallyEq_transition g i j hz)]
  exact jac_comp (transition_hasDerivAt S.chart S.holo i j hz) (hf.differentiableAt hτz)
    (hg.differentiableAt hτz)

/-- **Change of chart for a 2-form density** `h` (with `hᵢ = |τ'|² hⱼ∘τ`), vanishing off the
overlap in both charts. -/
theorem setIntegral_density_change (h : S.ι → ℂ → ℝ) (i j : S.ι)
    (hcoc : ∀ z ∈ (transition S.chart i j).source,
      h i z = normSq (deriv (transition S.chart i j) z) * h j (transition S.chart i j z))
    (hi : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ (S.chart j).source → h i z = 0)
    (hj : ∀ w ∈ (S.chart j).target, (S.chart j).symm w ∉ (S.chart i).source → h j w = 0) :
    ∫ z in (S.chart i).target, h i z = ∫ w in (S.chart j).target, h j w := by
  set τ := transition S.chart i j
  have hUi : τ.source ⊆ (S.chart i).target := fun z hz => hz.1
  have hVj : τ.target ⊆ (S.chart j).target := fun w hw => hw.1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart i).open_target.measurableSet hUi
      (fun z hz => hi z hz.1 (fun h => hz.2 ⟨hz.1, h⟩)),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart j).open_target.measurableSet hVj
      (fun w hw => hj w hw.1 (fun h => hw.2 ⟨hw.1, h⟩)),
    ← τ.image_source_eq_target]
  have hderiv : ∀ z ∈ τ.source, HasFDerivWithinAt τ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ z)).restrictScalars ℝ) τ.source z :=
    fun z hz => ((transition_hasDerivAt S.chart S.holo i j hz).hasFDerivAt.restrictScalars ℝ
      |>.hasFDerivWithinAt)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume τ.open_source.measurableSet hderiv
    τ.injOn]
  refine setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
  rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (Complex.normSq_nonneg _), hcoc z hz,
    smul_eq_mul]

theorem integrableOn_target_of_vanish (i : S.ι) {u : ℂ → ℝ}
    (hu : ContinuousOn u (S.chart i).target) {C : Set M} (hC : IsCompact C)
    (hCs : C ⊆ (S.chart i).source)
    (hz : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ C → u z = 0) :
    IntegrableOn u (S.chart i).target := by
  set K := (S.chart i) '' C
  have hK : IsCompact K := hC.image_of_continuousOn ((S.chart i).continuousOn.mono hCs)
  have hKT : K ⊆ (S.chart i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (S.chart i).map_source (hCs hp)
  refine ((hu.mono hKT).integrableOn_compact hK).of_forall_diff_eq_zero
    (S.chart i).open_target.measurableSet fun z hz' => hz z hz'.1 fun h => hz'.2 ?_
  exact ⟨_, h, (S.chart i).right_inv hz'.1⟩

/-- Extension by zero of a chart representative of a function supported in the chart. -/
def chartExt (i : S.ι) (h : M → ℝ) : ℂ → ℝ :=
  (S.chart i).target.indicator (h ∘ (S.chart i).symm)

theorem chartExt_spec [CompactSpace M] {i : S.ι} {h : M → ℝ}
    (hh : ContDiffOn ℝ ∞ (h ∘ (S.chart i).symm) (S.chart i).target)
    (hs : tsupport h ⊆ (S.chart i).source) :
    ContDiff ℝ ∞ (chartExt i h) ∧ HasCompactSupport (chartExt i h) ∧
      tsupport (chartExt i h) ⊆ (S.chart i).target ∧
      ∀ z ∈ (S.chart i).target, chartExt i h =ᶠ[𝓝 z] h ∘ (S.chart i).symm := by
  set K := (S.chart i) '' tsupport h
  have hK : IsCompact K := (isClosed_tsupport h).isCompact.image_of_continuousOn
    ((S.chart i).continuousOn.mono hs)
  have hKT : K ⊆ (S.chart i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (S.chart i).map_source (hs hp)
  have hzero : ∀ z ∉ K, chartExt i h z = 0 := by
    intro z hz
    by_cases hzt : z ∈ (S.chart i).target
    · rw [chartExt, indicator_of_mem hzt]
      change h ((S.chart i).symm z) = 0
      exact image_eq_zero_of_notMem_tsupport fun hm =>
        hz ⟨_, hm, (S.chart i).right_inv hzt⟩
    · rw [chartExt, indicator_of_notMem hzt]
  have hloc : ∀ z ∈ (S.chart i).target, chartExt i h =ᶠ[𝓝 z] h ∘ (S.chart i).symm := by
    intro z hz
    filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw
    rw [chartExt, indicator_of_mem hw]
  have hts : tsupport (chartExt i h) ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h' => hz (hzero z h')) hK.isClosed
  refine ⟨?_, HasCompactSupport.intro hK hzero, hts.trans hKT, hloc⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (S.chart i).target
  · exact (hh.contDiffAt ((S.chart i).open_target.mem_nhds hz)).congr_of_eventuallyEq
      (hloc z hz)
  · have hev : chartExt i h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hz (hKT h')] with w hw
      exact hzero w hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### Stokes on `M` -/

/-- Step 1 (planar Stokes in one chart): `∫ ρ J(F, G) = −∫ G J(F, ρ)`, from
`ρ J(F, G) = J(F, ρG) − G J(F, ρ)` and `∫ J(F, ρG) = 0`. -/
theorem integral_cutoff_jac [CompactSpace M] {f g ρ : M → ℝ} (hf : ChartSmooth S f)
    (hg : ChartSmooth S g) (hρ : ChartSmooth S ρ) {i : S.ι}
    (hρs : tsupport ρ ⊆ (S.chart i).source) :
    ∫ z in (S.chart i).target, ρ ((S.chart i).symm z) *
        jac (f ∘ (S.chart i).symm) (g ∘ (S.chart i).symm) z =
      -∫ z in (S.chart i).target, g ((S.chart i).symm z) *
        jac (f ∘ (S.chart i).symm) (ρ ∘ (S.chart i).symm) z := by
  set φ := S.chart i
  have hs' : tsupport (fun p => ρ p * g p) ⊆ φ.source := tsupport_mul_subset_left.trans hρs
  obtain ⟨hE, hEc, hET, hEloc⟩ := chartExt_spec ((hρ.mul hg) i) hs'
  set E := chartExt i (fun p => ρ p * g p)
  have hC : IsCompact (tsupport ρ) := (isClosed_tsupport ρ).isCompact
  have hpt : ∀ z ∈ φ.target, ρ (φ.symm z) * jac (f ∘ φ.symm) (g ∘ φ.symm) z =
      jac (f ∘ φ.symm) E z - g (φ.symm z) * jac (f ∘ φ.symm) (ρ ∘ φ.symm) z := by
    intro z hz
    rw [jac_congr EventuallyEq.rfl (hEloc z hz)]
    have h := jac_mul_right (F := f ∘ φ.symm) (hρ.differentiableAt hz) (hg.differentiableAt hz)
    rw [show ((fun p => ρ p * g p) ∘ φ.symm) = fun w => (ρ ∘ φ.symm) w * (g ∘ φ.symm) w from rfl,
      h]
    simp only [Function.comp_apply]
    ring
  have ha : IntegrableOn (jac (f ∘ φ.symm) E) φ.target := by
    refine integrableOn_target_of_vanish i (continuousOn_jac φ.open_target (hf i)
      hE.contDiffOn) hC hρs fun z hz hzC => ?_
    refine jac_eq_zero_of_right_const (c := 0) ((hEloc z hz).trans ?_)
    exact comp_symm_eventually_zero hz fun h => hzC (tsupport_mul_subset_left h)
  have hb : IntegrableOn (fun z => g (φ.symm z) * jac (f ∘ φ.symm) (ρ ∘ φ.symm) z) φ.target := by
    refine integrableOn_target_of_vanish i ((hg i).continuousOn.mul
      (continuousOn_jac φ.open_target (hf i) (hρ i))) hC hρs fun z hz hzC => ?_
    rw [jac_eq_zero_of_right_const (comp_symm_eventually_zero hz hzC), mul_zero]
  have hzero : ∫ z in φ.target, jac (f ∘ φ.symm) E z = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      jac_eq_zero_of_right_const (notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hET h))]
    exact integral_jac_eq_zero_of_contDiffOn φ.open_target ((hf i).of_le ENat.LEInfty.out)
      (hE.of_le ENat.LEInfty.out) hEc hET
  rw [setIntegral_congr_fun φ.open_target.measurableSet hpt, integral_sub ha hb, hzero, zero_sub]

variable [CompactSpace M] {ρ : S.ι → M → ℝ} (hρc : ∀ k, ChartSmooth S (ρ k))
  (hρs : ∀ k, tsupport (ρ k) ⊆ (S.chart k).source)
include hρc hρs

/-- Step 2a: moving `∫ ρⱼ G J(F, ρᵢ)` from chart `i` to chart `j`. -/
theorem integral_cutoff_change {f g : M → ℝ} (hf : ChartSmooth S f) (i j : S.ι) :
    ∫ z in (S.chart i).target, ρ j ((S.chart i).symm z) *
        (g ((S.chart i).symm z) * jac (f ∘ (S.chart i).symm) (ρ i ∘ (S.chart i).symm) z) =
      ∫ w in (S.chart j).target, ρ j ((S.chart j).symm w) *
        (g ((S.chart j).symm w) * jac (f ∘ (S.chart j).symm) (ρ i ∘ (S.chart j).symm) w) := by
  refine setIntegral_density_change (fun k z => ρ j ((S.chart k).symm z) *
    (g ((S.chart k).symm z) * jac (f ∘ (S.chart k).symm) (ρ i ∘ (S.chart k).symm) z)) i j
    (fun z hz => ?_) (fun z _ hz => ?_) (fun w hw hw' => ?_)
  · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
      (S.chart j).left_inv hz.2
    simp only
    rw [jac_chart_change hf (hρc i) i j hz, hp]
    ring
  · simp only
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hρs j h), zero_mul]
  · simp only
    rw [jac_eq_zero_of_right_const (comp_symm_eventually_zero hw fun h => hw' (hρs i h)),
      mul_zero, mul_zero]

/-- **Stokes on a compact surface** for a smooth chart partition `ρ`:
`Σᵢ ∫_{targetᵢ} ρᵢ J(fᵢ, gᵢ) = 0`, i.e. `∫_M df ∧ dg = 0`. -/
theorem sum_integral_cutoff_jac_eq_zero (hρ1 : ∀ p, ∑ k ∈ @Finset.univ _ S.fintype, ρ k p = 1)
    {f g : M → ℝ} (hf : ChartSmooth S f) (hg : ChartSmooth S g) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target, ρ i ((S.chart i).symm z) *
      jac (f ∘ (S.chart i).symm) (g ∘ (S.chart i).symm) z = 0 := by
  letI := S.fintype
  have hC : ∀ k, IsCompact (tsupport (ρ k)) := fun k => (isClosed_tsupport _).isCompact
  have hcont : ∀ i k, ContinuousOn (fun z => ρ k ((S.chart i).symm z) *
      (g ((S.chart i).symm z) * jac (f ∘ (S.chart i).symm) (ρ i ∘ (S.chart i).symm) z))
      (S.chart i).target := fun i k =>
    ((hρc k i).continuousOn).mul ((hg i).continuousOn.mul
      (continuousOn_jac (S.chart i).open_target (hf i) (hρc i i)))
  have hcont' : ∀ j k, ContinuousOn (fun w => ρ j ((S.chart j).symm w) *
      (g ((S.chart j).symm w) * jac (f ∘ (S.chart j).symm) (ρ k ∘ (S.chart j).symm) w))
      (S.chart j).target := fun j k =>
    ((hρc j j).continuousOn).mul ((hg j).continuousOn.mul
      (continuousOn_jac (S.chart j).open_target (hf j) (hρc k j)))
  -- Step 2b: insert `Σⱼ ρⱼ = 1`
  have hsplit : ∀ i, ∫ z in (S.chart i).target, g ((S.chart i).symm z) *
      jac (f ∘ (S.chart i).symm) (ρ i ∘ (S.chart i).symm) z =
      ∑ j, ∫ z in (S.chart i).target, ρ j ((S.chart i).symm z) *
        (g ((S.chart i).symm z) * jac (f ∘ (S.chart i).symm) (ρ i ∘ (S.chart i).symm) z) := by
    intro i
    rw [← integral_finset_sum _ fun j _ => integrableOn_target_of_vanish i (hcont i j) (hC i)
      (hρs i) fun z hz hzC => by
        rw [jac_eq_zero_of_right_const (comp_symm_eventually_zero hz hzC), mul_zero, mul_zero]]
    congr 1
    funext z
    rw [← Finset.sum_mul, hρ1, one_mul]
  -- Step 2c: `Σᵢ J(F, ρᵢ) = J(F, 1) = 0`
  have hvanish : ∀ j, ∑ i, ∫ w in (S.chart j).target, ρ j ((S.chart j).symm w) *
      (g ((S.chart j).symm w) * jac (f ∘ (S.chart j).symm) (ρ i ∘ (S.chart j).symm) w) = 0 := by
    intro j
    rw [← integral_finset_sum _ fun i _ => integrableOn_target_of_vanish j (hcont' j i) (hC j)
      (hρs j) fun z hz hzC => by
        rw [image_eq_zero_of_notMem_tsupport hzC, zero_mul]]
    refine (setIntegral_congr_fun (S.chart j).open_target.measurableSet fun w hw => ?_).trans
      (integral_zero _ _)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsum := jac_sum_right Finset.univ (F := f ∘ (S.chart j).symm)
      (R := fun i => ρ i ∘ (S.chart j).symm) fun i _ => (hρc i).differentiableAt hw
    have hone : (fun w => ∑ i, (ρ i ∘ (S.chart j).symm) w) = fun _ => (1 : ℝ) :=
      funext fun w => hρ1 _
    rw [← hsum, hone, jac_eq_zero_of_right_const (c := 1) EventuallyEq.rfl, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => integral_cutoff_jac hf hg (hρc i) (hρs i),
    Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_congr rfl fun i _ => hsplit i,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_cutoff_change hρc hρs hf i j, Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hvanish j

omit hρc hρs

variable (S)

/-- `∫_M df ∧ dg`, computed through a chart partition `P`:
`Σᵢ ∫_{targetᵢ} ρᵢ J(f∘φᵢ⁻¹, g∘φᵢ⁻¹)`. -/
def wedgeIntegral (P : ChartPartition S) (f g : M → ℝ) : ℝ :=
  ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
    P.toPartitionOfUnity i ((S.chart i).symm z) *
      jac (f ∘ (S.chart i).symm) (g ∘ (S.chart i).symm) z

/-- **Stokes on a compact surface (H2)**: `∫_M df ∧ dg = 0` for smooth `f, g`. -/
theorem wedgeIntegral_eq_zero (P : SmoothChartPartition S) {f g : M → ℝ}
    (hf : ChartSmooth S f) (hg : ChartSmooth S g) :
    wedgeIntegral S P.toChartPartition f g = 0 := by
  letI := S.fintype
  refine sum_integral_cutoff_jac_eq_zero P.smooth
    (fun k => P.subordinate k) (fun p => ?_) hf hg
  rw [← finsum_eq_sum_of_fintype]
  exact P.toPartitionOfUnity.sum_eq_one (mem_univ p)

end ArithCoh.Theta
