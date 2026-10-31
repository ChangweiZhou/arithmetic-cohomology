module

public import RequestProject.Theta.Support.RiemannDegree
public import RequestProject.Theta.Support.RiemannPlanarParts
public import RequestProject.Theta.Support.RiemannBump

/-!
# Reciprocity toolkit, layer 1: complex Stokes for forms holomorphic near the support

On a compact Hausdorff surface `M` with a finite holomorphic atlas `S`, let `F : M → ℂ` be smooth
in every chart (`ChartSmoothC`) and let `η = (ηᵢ)` be a family of chart coefficients which is
holomorphic and satisfies the cocycle `ηᵢ = τ' · ηⱼ ∘ τ` over an open set `W ⊇ tsupport F`
(`HolOn S η W`; nothing is assumed off `W`, e.g. `η` may have poles there). Then

  `Σᵢ ∫_{targetᵢ} ρᵢ · ∂̄(F ∘ φᵢ⁻¹) · ηᵢ = 0`   (**`sum_integral_dbar_mul_eq_zero_of_holOn`**)

for every smooth chart partition `ρ`. This generalises `sum_integral_dbar_mul_holForm_eq_zero`
(holomorphic `η` on all of `M`) and is the polygon-free substitute of `∮_{∂(M ∖ discs)} F η = 0`
used for all reciprocity laws. The proof is directly complex: in one chart
`∫ ρ ∂̄F η = −∫ F ∂̄ρ η` (planar Stokes `integral_localDbar_test_mul_analytic_eq_zero` applied to
the test function `ρF`), and `Σᵢ ∂̄ρᵢ = 0` after moving all terms to a common chart.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Distributions

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar dbarCoefficient)
open ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

variable (S) in
/-- `F : M → ℂ` is `C^∞` in every chart. -/
def ChartSmoothC (F : M → ℂ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (F ∘ (S.chart i).symm) (S.chart i).target

variable (S) in
/-- A family of chart coefficients `ηᵢ` is a holomorphic differential over `W ⊆ M`: holomorphic
at chart points of `W`, with the cocycle `ηᵢ = τ' · ηⱼ ∘ τ` at the overlap points of `W`. -/
structure HolOn (η : S.ι → ℂ → ℂ) (W : Set M) : Prop where
  analytic : ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∈ W → AnalyticAt ℂ (η i) z
  cocycle : ∀ i j, ∀ z ∈ (transition S.chart i j).source, (S.chart i).symm z ∈ W →
    η i z = deriv (transition S.chart i j) z * η j (transition S.chart i j z)

theorem HolOn.mono {η : S.ι → ℂ → ℂ} {W W' : Set M} (h : HolOn S η W) (hW : W' ⊆ W) :
    HolOn S η W' :=
  ⟨fun i z hz hw => h.analytic i z hz (hW hw), fun i j z hz hw => h.cocycle i j z hz (hW hw)⟩

/-- A holomorphic form is a holomorphic differential over all of `M`. -/
theorem holOn_holForm (f : holForms S) : HolOn S f.1 univ :=
  ⟨fun i z hz _ => (f.2.1 i).analyticAt ((S.chart i).open_target.mem_nhds hz),
    fun _ _ _ hz _ => holForm_cocycle f hz⟩

theorem chartSmoothC_ofReal {f : M → ℝ} (hf : ChartSmooth S f) :
    ChartSmoothC S fun p => (f p : ℂ) := fun i =>
  ofRealCLM.contDiff.comp_contDiffOn (hf i)

theorem ChartSmoothC.mul {F G : M → ℂ} (hF : ChartSmoothC S F) (hG : ChartSmoothC S G) :
    ChartSmoothC S fun p => F p * G p := fun i => (hF i).mul (hG i)

theorem ChartSmoothC.add {F G : M → ℂ} (hF : ChartSmoothC S F) (hG : ChartSmoothC S G) :
    ChartSmoothC S fun p => F p + G p := fun i => (hF i).add (hG i)

theorem ChartSmoothC.sub {F G : M → ℂ} (hF : ChartSmoothC S F) (hG : ChartSmoothC S G) :
    ChartSmoothC S fun p => F p - G p := fun i => (hF i).sub (hG i)

theorem chartSmoothC_const (c : ℂ) : ChartSmoothC S fun _ : M => c := fun _ => contDiffOn_const

theorem ChartSmoothC.differentiableAt {F : M → ℂ} (hF : ChartSmoothC S F) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) : DifferentiableAt ℝ (F ∘ (S.chart i).symm) z :=
  ((hF i).differentiableOn (by simp)).differentiableAt ((S.chart i).open_target.mem_nhds hz)

theorem ChartSmoothC.continuousOn_localDbar {F : M → ℂ} (hF : ChartSmoothC S F) (i : S.ι) :
    ContinuousOn (localDbar (F ∘ (S.chart i).symm)) (S.chart i).target :=
  dbarCoefficient.continuous.comp_continuousOn
    ((hF i).continuousOn_fderiv_of_isOpen (S.chart i).open_target (by simp))

theorem comp_symm_eventually_zeroC {F : M → ℂ} {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hF : (S.chart i).symm z ∉ tsupport F) : (F ∘ (S.chart i).symm) =ᶠ[𝓝 z] fun _ => 0 := by
  have h := ((S.chart i).continuousAt_symm hz).preimage_mem_nhds
    ((isClosed_tsupport F).isOpen_compl.mem_nhds hF)
  filter_upwards [h] with w hw
  exact image_eq_zero_of_notMem_tsupport (f := F) hw

theorem localDbar_comp_symm_eq_zero {F : M → ℂ} {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hF : (S.chart i).symm z ∉ tsupport F) : localDbar (F ∘ (S.chart i).symm) z = 0 :=
  localDbar_eq_zero_of_eventuallyEq_const (comp_symm_eventually_zeroC hz hF)

/-- `∂̄` of a chart representative transforms with `conj τ'`. -/
theorem localDbar_comp_symm_transition {F : M → ℂ} (hF : ChartSmoothC S F) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    localDbar (F ∘ (S.chart i).symm) z =
      localDbar (F ∘ (S.chart j).symm) (transition S.chart i j z) *
        (starRingEnd ℂ) (deriv (transition S.chart i j) z) := by
  set τ := transition S.chart i j
  have hτz : τ z ∈ (S.chart j).target := (τ.map_source hz).1
  have hev : (F ∘ (S.chart i).symm) =ᶠ[𝓝 z] (F ∘ (S.chart j).symm) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    simp only [Function.comp_apply]
    rw [show (S.chart j).symm (τ w) = (S.chart i).symm w from (S.chart j).left_inv hw.2]
  rw [localDbar_congr hev]
  exact localDbar_comp_holo (hF.differentiableAt hτz)
    (transition_hasDerivAt S.chart S.holo i j hz)

/-- Continuity of `A · η` when `A` vanishes off a closed set `K ⊆ W` on whose points `η` is
continuous. -/
theorem continuousOn_mul_of_vanish {i : S.ι} {A η : ℂ → ℂ} {K W : Set M} (hK : IsClosed K)
    (hKW : K ⊆ W) (hA : ContinuousOn A (S.chart i).target)
    (hA0 : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ K → A z = 0)
    (hη : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∈ W → ContinuousAt η z) :
    ContinuousOn (fun z => A z * η z) (S.chart i).target := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hW : (S.chart i).symm z ∈ W
  · exact (hA.continuousAt ((S.chart i).open_target.mem_nhds hz)).mul (hη z hz hW)
  · have hzK : (S.chart i).symm z ∉ K := fun h => hW (hKW h)
    have hev := Filter.inter_mem ((S.chart i).open_target.mem_nhds hz)
      (((S.chart i).continuousAt_symm hz).preimage_mem_nhds (hK.isOpen_compl.mem_nhds hzK))
    refine continuousAt_const (y := (0 : ℂ)).congr ?_
    filter_upwards [hev] with w hw
    rw [hA0 w hw.1 hw.2, zero_mul]

/-! ### Extension by zero of a complex chart representative -/

/-- Extension by zero of a chart representative of `h : M → ℂ`. -/
def chartExtC (i : S.ι) (h : M → ℂ) : ℂ → ℂ :=
  (S.chart i).target.indicator (h ∘ (S.chart i).symm)

theorem chartExtC_spec [CompactSpace M] {i : S.ι} {h : M → ℂ}
    (hh : ContDiffOn ℝ ∞ (h ∘ (S.chart i).symm) (S.chart i).target)
    (hs : tsupport h ⊆ (S.chart i).source) :
    ContDiff ℝ ∞ (chartExtC i h) ∧ HasCompactSupport (chartExtC i h) ∧
      tsupport (chartExtC i h) ⊆ (S.chart i) '' tsupport h ∧
      ∀ z ∈ (S.chart i).target, chartExtC i h =ᶠ[𝓝 z] h ∘ (S.chart i).symm := by
  set K := (S.chart i) '' tsupport h
  have hK : IsCompact K := (isClosed_tsupport h).isCompact.image_of_continuousOn
    ((S.chart i).continuousOn.mono hs)
  have hKT : K ⊆ (S.chart i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (S.chart i).map_source (hs hp)
  have hzero : ∀ z ∉ K, chartExtC i h z = 0 := by
    intro z hz
    by_cases hzt : z ∈ (S.chart i).target
    · rw [chartExtC, indicator_of_mem hzt]
      change h ((S.chart i).symm z) = 0
      exact image_eq_zero_of_notMem_tsupport fun hm =>
        hz ⟨_, hm, (S.chart i).right_inv hzt⟩
    · rw [chartExtC, indicator_of_notMem hzt]
  have hloc : ∀ z ∈ (S.chart i).target, chartExtC i h =ᶠ[𝓝 z] h ∘ (S.chart i).symm := by
    intro z hz
    filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw
    rw [chartExtC, indicator_of_mem hw]
  have hts : tsupport (chartExtC i h) ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h' => hz (hzero z h')) hK.isClosed
  refine ⟨?_, HasCompactSupport.intro hK hzero, hts, hloc⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (S.chart i).target
  · exact (hh.contDiffAt ((S.chart i).open_target.mem_nhds hz)).congr_of_eventuallyEq
      (hloc z hz)
  · have hev : chartExtC i h =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hz (hKT h')] with w hw
      exact hzero w hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### One chart -/

/-- The chart representative of a real function, as a complex function. -/
def cplxRep (i : S.ι) (ρ : M → ℝ) (w : ℂ) : ℂ := ((ρ ((S.chart i).symm w) : ℝ) : ℂ)

theorem cplxRep_eq (i : S.ι) (ρ : M → ℝ) :
    cplxRep i ρ = (fun p => (ρ p : ℂ)) ∘ (S.chart i).symm := rfl

/-- **One chart**: `∫ ρ ∂̄F η = −∫ F ∂̄ρ η` when `η` is holomorphic near `tsupport F` and `ρ` is
supported in the chart. -/
theorem integral_cutoff_dbar [CompactSpace M] {F : M → ℂ} (hF : ChartSmoothC S F) {ρ : M → ℝ}
    (hρ : ChartSmooth S ρ) {i : S.ι} (hρs : tsupport ρ ⊆ (S.chart i).source) {W : Set M}
    (hW : IsOpen W) (hFW : tsupport F ⊆ W) {η : ℂ → ℂ}
    (hη : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∈ W → AnalyticAt ℂ η z) :
    ∫ z in (S.chart i).target, cplxRep i ρ z * (localDbar (F ∘ (S.chart i).symm) z * η z) =
      -∫ z in (S.chart i).target,
        F ((S.chart i).symm z) * (localDbar (cplxRep i ρ) z * η z) := by
  set c := S.chart i
  set h : M → ℂ := fun p => (ρ p : ℂ) * F p
  have hρC : ChartSmoothC S fun p => (ρ p : ℂ) := chartSmoothC_ofReal hρ
  have hhs : tsupport h ⊆ c.source := (tsupport_mul_subset_left.trans
    (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero ρ)).trans hρs
  have hhF : tsupport h ⊆ tsupport F := tsupport_mul_subset_right
  obtain ⟨hE, hEc, hET, hEloc⟩ := chartExtC_spec ((hρC.mul hF) i) hhs
  set E := chartExtC i h
  set Ω₀ : Opens ℂ := ⟨c.target ∩ c.symm ⁻¹' W, c.continuousOn_symm.isOpen_inter_preimage
    c.open_target hW⟩
  have hEΩ : tsupport E ⊆ Ω₀ := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hET hz
    refine ⟨c.map_source (hhs hp), ?_⟩
    change c.symm (c p) ∈ W
    rw [c.left_inv (hhs hp)]
    exact hFW (hhF hp)
  let χ : 𝓓(Ω₀, ℂ) :=
    { toFun := E
      contDiff' := hE
      hasCompactSupport' := hEc
      tsupport_subset' := hEΩ }
  have hzero : ∫ z, localDbar E z * η z = 0 :=
    ArithCoh.Archimedean.integral_localDbar_test_mul_analytic_eq_zero χ η
      fun z hz => hη z hz.1 hz.2
  have hEout : ∀ z ∉ c.target, localDbar E z * η z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport E := fun h => hz (hEΩ h).1
    rw [localDbar_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.mp hz'),
      zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hEout] at hzero
  have hpt : ∀ z ∈ c.target, localDbar E z * η z =
      cplxRep i ρ z * (localDbar (F ∘ c.symm) z * η z) +
        F (c.symm z) * (localDbar (cplxRep i ρ) z * η z) := by
    intro z hz
    rw [localDbar_congr (hEloc z hz)]
    have hm : localDbar (h ∘ c.symm) z =
        localDbar (cplxRep i ρ) z * F (c.symm z) + cplxRep i ρ z * localDbar (F ∘ c.symm) z :=
      localDbar_mul (f := cplxRep i ρ) (g := F ∘ c.symm) (hρC.differentiableAt hz)
        (hF.differentiableAt hz)
    rw [hm]
    ring
  have hρc : ContinuousOn (cplxRep i ρ) c.target := (hρC i).continuousOn
  have hC : IsCompact (tsupport ρ) := (isClosed_tsupport ρ).isCompact
  have hηc : ∀ z ∈ c.target, c.symm z ∈ W → ContinuousAt η z := fun z hz hw =>
    (hη z hz hw).continuousAt
  have hi1 : IntegrableOn (fun z => cplxRep i ρ z * (localDbar (F ∘ c.symm) z * η z)) c.target := by
    refine integrableOn_target_of_vanishC i ?_ hC hρs fun z _ hz => ?_
    · have := continuousOn_mul_of_vanish (isClosed_tsupport F) hFW
        (hρc.mul (hF.continuousOn_localDbar i)) (fun z hz h0 => by
          simp only [Pi.mul_apply]
          rw [localDbar_comp_symm_eq_zero hz h0, mul_zero]) hηc
      refine this.congr fun z _ => ?_
      simp only [Pi.mul_apply]
      ring
    · simp [cplxRep, image_eq_zero_of_notMem_tsupport hz]
  have hi2 : IntegrableOn (fun z => F (c.symm z) * (localDbar (cplxRep i ρ) z * η z))
      c.target := by
    refine integrableOn_target_of_vanishC i ?_ hC hρs fun z hz hzC => ?_
    · have := continuousOn_mul_of_vanish (isClosed_tsupport F) hFW
        (((hF i).continuousOn).mul (hρC.continuousOn_localDbar i)) (fun z hz h0 => by
          simp only [Pi.mul_apply, Function.comp_apply]
          rw [image_eq_zero_of_notMem_tsupport h0, zero_mul]) hηc
      rw [← cplxRep_eq] at this
      refine this.congr fun z _ => ?_
      simp only [Pi.mul_apply, Function.comp_apply]
      ring
    · have : localDbar (cplxRep i ρ) z = 0 := by
        rw [cplxRep_eq]
        refine localDbar_comp_symm_eq_zero hz fun h => hzC ?_
        exact tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero ρ h
      rw [this, zero_mul, mul_zero]
  rw [setIntegral_congr_fun c.open_target.measurableSet hpt, integral_add hi1 hi2] at hzero
  linear_combination hzero

/-! ### Stokes on `M` -/

/-- **Complex Stokes for a form holomorphic near the support**: if `η` is a holomorphic
differential over an open `W ⊇ tsupport F`, then `∫_M ∂̄F ∧ η = 0`. -/
theorem sum_integral_dbar_mul_eq_zero_of_holOn [CompactSpace M] [T2Space M]
    (P : SmoothChartPartition S) {F : M → ℂ} (hF : ChartSmoothC S F) {W : Set M} (hW : IsOpen W)
    (hFW : tsupport F ⊆ W) {η : S.ι → ℂ → ℂ} (hη : HolOn S η W) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
        (localDbar (F ∘ (S.chart i).symm) z * η i z) = 0 := by
  letI := S.fintype
  set ρ : S.ι → M → ℝ := fun k => P.toPartitionOfUnity k
  have hρc : ∀ k, ChartSmooth S (ρ k) := P.smooth
  have hρs : ∀ k, tsupport (ρ k) ⊆ (S.chart k).source := P.subordinate
  have hρ1 : ∀ p, ∑ k, ρ k p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]
    exact P.toPartitionOfUnity.sum_eq_one (mem_univ p)
  have hC : ∀ k, IsCompact (tsupport (ρ k)) := fun k => (isClosed_tsupport _).isCompact
  have hρC : ∀ k, ChartSmoothC S fun p => (ρ k p : ℂ) := fun k => chartSmoothC_ofReal (hρc k)
  -- the densities `ρⱼ F ∂̄ρᵢ η` in the chart `k`
  set h : S.ι → S.ι → S.ι → ℂ → ℂ := fun j i k z => cplxRep k (ρ j) z *
    (F ((S.chart k).symm z) * (localDbar (cplxRep k (ρ i)) z * η k z)) with hh
  have hηc : ∀ k, ∀ z ∈ (S.chart k).target, (S.chart k).symm z ∈ W → ContinuousAt (η k) z :=
    fun k z hz hw => (hη.analytic k z hz hw).continuousAt
  have hcont : ∀ j i k, ContinuousOn (h j i k) (S.chart k).target := by
    intro j i k
    have := continuousOn_mul_of_vanish (isClosed_tsupport F) hFW
      ((((hρC j) k).continuousOn.mul ((hF k).continuousOn)).mul
        ((hρC i).continuousOn_localDbar k)) (fun z hz h0 => by
          simp only [Pi.mul_apply, Function.comp_apply]
          rw [image_eq_zero_of_notMem_tsupport h0, mul_zero, zero_mul]) (hηc k)
    rw [← cplxRep_eq, ← cplxRep_eq] at this
    refine this.congr fun z _ => ?_
    simp only [hh, Pi.mul_apply, Function.comp_apply, cplxRep]
    ring
  have hdρ0 : ∀ i k, ∀ z ∈ (S.chart k).target, (S.chart k).symm z ∉ tsupport (ρ i) →
      localDbar (cplxRep k (ρ i)) z = 0 := fun i k z hz hzC => by
    rw [cplxRep_eq]
    exact localDbar_comp_symm_eq_zero hz fun h' =>
      hzC (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero _ h')
  -- step 1: one chart
  have hstep1 : ∀ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (F ∘ (S.chart i).symm) z * η i z) =
      -∫ z in (S.chart i).target,
        F ((S.chart i).symm z) * (localDbar (cplxRep i (ρ i)) z * η i z) := fun i =>
    integral_cutoff_dbar hF (hρc i) (hρs i) hW hFW fun z hz hw => hη.analytic i z hz hw
  -- insert `Σⱼ ρⱼ = 1`
  have hsplit : ∀ i, ∫ z in (S.chart i).target, F ((S.chart i).symm z) *
      (localDbar (cplxRep i (ρ i)) z * η i z) = ∑ j, ∫ z in (S.chart i).target, h j i i z := by
    intro i
    rw [← integral_finset_sum _ fun j _ => integrableOn_target_of_vanishC i (hcont j i i) (hC i)
      (hρs i) fun z hz hzC => by simp only [hh]; rw [hdρ0 i i z hz hzC]; ring]
    congr 1
    funext z
    simp only [hh, cplxRep]
    rw [← Finset.sum_mul, ← ofReal_sum, hρ1, ofReal_one, one_mul]
  -- move to chart `j`
  have hchange : ∀ i j, ∫ z in (S.chart i).target, h j i i z =
      ∫ w in (S.chart j).target, h j i j w := by
    intro i j
    refine setIntegral_density_change_cplx (fun k z => h j i k z) i j (fun z hz => ?_)
      (fun z _ hz => ?_) (fun w hw hw' => ?_)
    · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
        (S.chart j).left_inv hz.2
      simp only [hh]
      have hd : localDbar (cplxRep i (ρ i)) z =
          localDbar (cplxRep j (ρ i)) (transition S.chart i j z) *
            (starRingEnd ℂ) (deriv (transition S.chart i j) z) :=
        localDbar_comp_symm_transition (hρC i) hz
      rw [hd]
      by_cases hFz : (S.chart i).symm z ∈ tsupport F
      · rw [hη.cocycle i j z hz (hFW hFz), Complex.normSq_eq_conj_mul_self]
        simp only [cplxRep, hp]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hFz]
        simp only [cplxRep, hp, image_eq_zero_of_notMem_tsupport hFz]
        ring
    · simp only [hh, cplxRep]
      rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hρs j hh)]
      simp
    · simp only [hh]
      rw [hdρ0 i j w hw fun hh => hw' (hρs i hh)]
      ring
  -- `Σᵢ ∂̄ρᵢ = 0`
  have hvanish : ∀ j, ∑ i, ∫ w in (S.chart j).target, h j i j w = 0 := by
    intro j
    rw [← integral_finset_sum _ fun i _ => integrableOn_target_of_vanishC j (hcont j i j) (hC j)
      (hρs j) fun z hz hzC => by
        simp only [hh, cplxRep]
        rw [image_eq_zero_of_notMem_tsupport hzC]
        simp]
    refine (setIntegral_congr_fun (S.chart j).open_target.measurableSet fun w hw => ?_).trans
      (integral_zero _ _)
    simp only [hh]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum : ∑ i, localDbar (cplxRep j (ρ i)) w =
        localDbar (fun w => ∑ i, cplxRep j (ρ i) w) w :=
      (localDbar_finset_sum _ fun i _ => (hρC i).differentiableAt hw).symm
    have hone : (fun w => ∑ i, cplxRep j (ρ i) w) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [(S.chart j).open_target.mem_nhds hw] with u _
      simp only [cplxRep]
      rw [← ofReal_sum, hρ1, ofReal_one]
    rw [hsum, localDbar_eq_zero_of_eventuallyEq_const hone]
    ring
  change ∑ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (F ∘ (S.chart i).symm) z * η i z) = 0
  rw [Finset.sum_congr rfl fun i _ => hstep1 i, Finset.sum_neg_distrib, neg_eq_zero,
    Finset.sum_congr rfl fun i _ => hsplit i,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hchange i j, Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hvanish j

end ArithCoh.Theta.Reciprocity
