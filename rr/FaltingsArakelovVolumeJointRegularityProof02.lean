import FaltingsArakelovVolumeJointRegularityProof01
import RequestProject.Archimedean.ComplexFibreGreenOffPoleRegularity
import RequestProject.Archimedean.ComplexFibreNormalizedGreenGermLaplacian
import RequestProject.Archimedean.ComplexFibreGlobalTransitions

/-! # MJR (2), part 2: the regular part `D_q = u_q - ψ_q` is a global smooth scalar

For a pole `q` with frozen coordinate `b = φ₀ q ∈ ball a₀ ρ`, the difference between the HEAD
normalized potential `u_q` (`g(q, ·) = -u_q`) and the frozen parametrix `ψ_b` extends to a
global smooth scalar `D` (`arakelovJR_exists_regular`):
* off the pole, both are smooth germs (`complexFibreNormalizedLogPotential_exists_smooth_germ`,
  `arakelovJRPotential_exists_smooth_germ`);
* at the pole, in the canonical chart `φ_q` of `q`, with the analytic transition `T = φ₀ ∘ φ_q⁻¹`
  and `h = dslope T a'`, `u_q - ψ_b = log |h| + R_q` (`arakelovJR_pole_germ`); `h(a') = T'(a') ≠ 0`
  because the area density transforms by `|T'|²` (`arakelovJR_transition_deriv_ne_zero`).
Its Faltings Laplacian is `-V⁻¹ - r_b` everywhere (`arakelovJR_regular_laplacian`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff Distributions Manifold
namespace ArithCoh.Faltings.RiemannRochConstruction

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovJR2PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovJR2PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovJR2PointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance arakelovJR2PointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ι[" q "]" => complexFibreCanonicalUnitFrameChart C σ q
local notation "φ[" q "]" => complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)
local notation "Ω[" q "]" => complexFibreLineFrameTarget C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)
local notation "ρ[" q "]" => arakelovJRRadius C σ hSmooth q
local notation "a[" q "]" => (complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ (ArakelovJRBase.c q))) (ArakelovJRBase.p q)
local notation "χ[" q "]" => arakelovJRCutoff C σ hSmooth q
local notation "Sm" => complexFibreSmoothScalarSubmodule C σ hSmooth

/-! ### Germs of the frozen parametrix off its pole -/

/-- A smooth global germ of the frozen parametrix at every non-pole point. -/
theorem arakelovJRPotential_exists_smooth_germ (B : ArakelovJRBase C σ hSmooth) (b : ℂ) (p : Pt)
    (hp : p ∈ (φ[B.c]).source → (φ[B.c]) p ≠ b) :
    ∃ s : Sm, arakelovJRPotential C σ hSmooth B b =ᶠ[𝓝 p] s.val := by
  by_cases hs : p ∈ (φ[B.c]).source
  · have hz : (φ[B.c]) p ∈ (φ[B.c]).target := (φ[B.c]).map_source hs
    set U : Set ℂ := (Ω[B.c] : Set ℂ) ∩ {b}ᶜ
    have hU : IsOpen U := (Ω[B.c]).isOpen.inter isOpen_compl_singleton
    have hzU : (φ[B.c]) p ∈ U := ⟨hz, hp hs⟩
    have hf : ContDiffOn ℝ ∞ (arakelovJRChartPotential C σ hSmooth B b) U := fun w hw =>
      ((χ[B]).contDiff.contDiffAt.mul (chartLogNormAt_contDiffAt b hw.2)).neg.contDiffWithinAt
    obtain ⟨r, hr, -, g, hg, hgc, hgU, he⟩ :=
      exists_smoothCompactSupport_tsupport_subset_eqOn_ball hU hzU hf
    let t : 𝓓(Ω[B.c], ℂ) := ⟨g, hg, hgc, fun x hx => (hgU hx).1⟩
    refine ⟨complexFibreCanonicalScalarChartTest C σ hSmooth B.c t, ?_⟩
    have hb : ∀ᶠ x in 𝓝 p, (φ[B.c]) x ∈ ball ((φ[B.c]) p) r :=
      ((φ[B.c]).continuousAt hs).preimage_mem_nhds (ball_mem_nhds _ hr)
    filter_upwards [(φ[B.c]).open_source.mem_nhds hs, hb] with x hx hxb
    have hv := complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth B.c t ((φ[B.c]) x)
      ((φ[B.c]).map_source hx)
    rw [(φ[B.c]).left_inv hx] at hv
    rw [hv, arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hx]
    exact (he hxb).symm
  · have hK : p ∉ arakelovJRCompact C σ hSmooth B := fun h => hs (by
      obtain ⟨z, hz, rfl⟩ := h
      exact (φ[B.c]).map_target ((χ[B]).tsupport_subset hz))
    refine ⟨0, ?_⟩
    filter_upwards [arakelovJR_eventually_notMem_compact C σ hSmooth B hK] with x hx
    exact arakelovJRPotential_eq_zero_off_compact C σ hSmooth B b hx

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- `Δ_F` is additive, hence respects differences. -/
theorem arakelovJR_LF_sub (f g : Sm) : LF (f - g) = LF f - LF g := by
  have h := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A (f - g) g
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- **The Faltings Laplacian of the frozen parametrix** off its pole is the frozen residual. -/
theorem arakelovJRPotential_germ_laplacian (B : ArakelovJRBase C σ hSmooth) (b : ℂ) (p : Pt)
    (hp : p ∈ (φ[B.c]).source → (φ[B.c]) p ≠ b) (s : Sm)
    (hsg : arakelovJRPotential C σ hSmooth B b =ᶠ[𝓝 p] s.val) :
    (LF s).val p = arakelovJRResidual C σ hSmooth A B b p := by
  by_cases hs : p ∈ (φ[B.c]).source
  · have hz : (φ[B.c]) p ∈ (φ[B.c]).target := (φ[B.c]).map_source hs
    have hzb : (φ[B.c]) p ≠ b := hp hs
    have hc : Tendsto (φ[B.c]).symm (𝓝 ((φ[B.c]) p)) (𝓝 p) := by
      simpa only [(φ[B.c]).left_inv hs] using ((φ[B.c]).symm.continuousAt hz).tendsto
    have hch : complexFibreScalarInChart C σ hSmooth s.val B.c =ᶠ[𝓝 ((φ[B.c]) p)]
        arakelovJRChartPotential C σ hSmooth B b := by
      filter_upwards [(φ[B.c]).open_target.mem_nhds hz, hsg.symm.comp_tendsto hc] with z hz' hsz
      change s.val ((φ[B.c]).symm z) = _
      change s.val ((φ[B.c]).symm z) = arakelovJRPotential C σ hSmooth B b ((φ[B.c]).symm z) at hsz
      rw [hsz, arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _
        ((φ[B.c]).map_target hz'), (φ[B.c]).right_inv hz']
    have hL := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A s ι[B.c]
      ((φ[B.c]) p) hz
    change (LF s).val ((φ[B.c]).symm ((φ[B.c]) p)) = _ at hL
    have hic : (ι[B.c]).center = B.c := rfl
    have hfd : ContDiffAt ℝ 2 (fun w => χ[B] w * chartLogNormAt b w) ((φ[B.c]) p) :=
      ((χ[B]).contDiff.contDiffAt.mul (chartLogNormAt_contDiffAt b hzb)).of_le (by decide)
    have hΔ : localEuclideanLaplacian (arakelovJRChartPotential C σ hSmooth B b) ((φ[B.c]) p) =
        -chartLogResidual χ[B] b ((φ[B.c]) p) := by
      change localEuclideanLaplacian (fun w => -(χ[B] w * chartLogNormAt b w)) _ = _
      rw [chartClassical_laplacian_neg hfd, chartLogResidual_classical_laplacian _ b hzb]
    rw [hic, (φ[B.c]).left_inv hs, chartClassical_laplacian_congr hch, hΔ] at hL
    rw [hL, arakelovJRResidual, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
      arakelovJRChartResidual]
    simp only [mul_inv_rev]
    ring
  · have hK : p ∉ arakelovJRCompact C σ hSmooth B := fun h => hs (by
      obtain ⟨z, hz, rfl⟩ := h
      exact (φ[B.c]).map_target ((χ[B]).tsupport_subset hz))
    have hzero : arakelovJRPotential C σ hSmooth B b =ᶠ[𝓝 p] 0 := by
      filter_upwards [arakelovJR_eventually_notMem_compact C σ hSmooth B hK] with x hx
      exact arakelovJRPotential_eq_zero_off_compact C σ hSmooth B b hx
    have h := complexFibreSmoothScalarFaltingsLaplacian_congr_germ C σ hSmooth A s
      (complexFibreSmoothScalarConstant C σ hSmooth 0) p (hsg.symm.trans hzero)
    rw [complexFibreSmoothScalarFaltingsLaplacian_constant] at h
    rw [arakelovJRResidual_eq_zero_off_compact C σ hSmooth A B b hK]
    exact h

/-! ### The pole germ through the analytic transition -/

include A in
/-- The derivative of a chart transition does not vanish: the area density transforms by
`|T'|²` and is positive on both sides. -/
theorem arakelovJR_transition_deriv_ne_zero (q c₀ : Pt) {z : ℂ}
    (hz : z ∈ ((φ[q]).symm.trans (φ[c₀])).source) :
    deriv ((φ[q]).symm.trans (φ[c₀])) z ≠ 0 := by
  have h := A.transition ι[q] ι[c₀] z hz
  have h1 := A.positive ι[q] z hz.1
  intro h0
  rw [h0, Complex.normSq_zero, zero_mul] at h
  exact h1.ne' h

theorem arakelovJR_transition_analyticOnNhd (q c₀ : Pt) :
    AnalyticOnNhd ℂ ((φ[q]).symm.trans (φ[c₀])) ((φ[q]).symm.trans (φ[c₀])).source := by
  intro z hz
  have hz' : z ∈ ((complexFibreGlobalChartAt C σ hSmooth q).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth c₀)).source := ⟨hz.1.1, hz.2.1⟩
  exact complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth q c₀ z hz'

include hSmooth in
/-- A point is not isolated. -/
theorem arakelovJR_nhdsWithin_neBot (q : Pt) : (𝓝[≠] q).NeBot := by
  have hq := arakelovJR_mem_source C σ hSmooth q
  have ha : (φ[q]) q ∈ (φ[q]).target := (φ[q]).map_source hq
  have hc : Tendsto (φ[q]).symm (𝓝[≠] ((φ[q]) q)) (𝓝[≠] q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((φ[q]).symm.continuousAt ha).tendsto
      rw [(φ[q]).left_inv hq] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds ((φ[q]).open_target.mem_nhds ha), self_mem_nhdsWithin]
        with z hz hza
      intro h
      apply hza
      have := (φ[q]).right_inv hz
      rw [h] at this
      exact this.symm
  exact ((NormedField.nhdsNE_neBot ((φ[q]) q)).map (φ[q]).symm).mono hc

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "u[" q "]" => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A

/-- **The pole germ**: near the pole, `u_q - ψ_b` agrees with a global smooth scalar. -/
theorem arakelovJR_pole_germ (B : ArakelovJRBase C σ hSmooth) (q : Pt) (hqs : q ∈ (φ[B.c]).source)
    (hb : (φ[B.c]) q ∈ ball a[B] (ρ[B])) :
    ∃ s : Sm, ∀ᶠ p in 𝓝 q, p ≠ q →
      u[q] p - arakelovJRPotential C σ hSmooth B ((φ[B.c]) q) p = s.val p := by
  have hρ := arakelovJRRadius_pos C σ hSmooth B
  set T := (φ[q]).symm.trans (φ[B.c]) with hT
  have hq := arakelovJR_mem_source C σ hSmooth q
  set a' := (φ[q]) q with ha'
  have ha'T : a' ∈ T.source := by
    rw [hT, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨(φ[q]).map_source hq, ?_⟩
    rw [mem_preimage, (φ[q]).left_inv hq]
    exact hqs
  have hTa : T a' = (φ[B.c]) q := by
    rw [hT, OpenPartialHomeomorph.coe_trans, Function.comp_apply, (φ[q]).left_inv hq]
  have hTd : DifferentiableOn ℂ T T.source :=
    (arakelovJR_transition_analyticOnNhd C σ hSmooth q B.c).differentiableOn
  have hW : T.source ∈ 𝓝 a' := T.open_source.mem_nhds ha'T
  set dT := dslope T a' with hdT
  have hhd : DifferentiableOn ℂ dT T.source := (Complex.differentiableOn_dslope hW).mpr hTd
  have hha : dT a' ≠ 0 := by
    rw [hdT, dslope_same]
    exact arakelovJR_transition_deriv_ne_zero C σ hSmooth A q B.c ha'T
  set U : Set ℂ := (T.source ∩ dT ⁻¹' {0}ᶜ) ∩ (φ[q]).target with hU
  have hUo : IsOpen U :=
    (hhd.continuousOn.isOpen_inter_preimage T.open_source isOpen_compl_singleton).inter
      (φ[q]).open_target
  have ha'U : a' ∈ U := ⟨⟨ha'T, hha⟩, (φ[q]).map_source hq⟩
  have hGc : ContDiffOn ℝ ∞ (fun z => chartLogNorm (dT z)) U := by
    intro z hz
    have han : AnalyticAt ℂ dT z := hhd.analyticAt (T.open_source.mem_nhds hz.1.1)
    exact ((chartLogNorm_contDiffAt hz.1.2).comp z
      (han.contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  obtain ⟨r, hr, hrU, gg, hgg, hggc, hggU, hge⟩ :=
    exists_smoothCompactSupport_tsupport_subset_eqOn_ball hUo ha'U hGc
  let t : 𝓓(Ω[q], ℂ) := ⟨gg, hgg, hggc, fun x hx => (hggU hx).2⟩
  refine ⟨complexFibreCanonicalScalarChartTest C σ hSmooth q t +
    complexFibreLogRegularPart C σ hSmooth P A hConnected q, ?_⟩
  have hE2 : ∀ᶠ z in 𝓝 a', u[q] ((φ[q]).symm z) + chartLogNormAt a' z =
      (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ[q]).symm z) :=
    complexFibreNormalizedLogPotential_add_log_eventuallyEq C σ hSmooth P A hConnected q
  have hE3 : ∀ᶠ z in 𝓝 a', T z ∈ ball a[B] (2 * ρ[B]) :=
    (T.continuousAt ha'T).preimage_mem_nhds (isOpen_ball.mem_nhds (by
      rw [hTa]; exact ball_subset_ball (by linarith) hb))
  have hE1 : ∀ᶠ z in 𝓝 a', z ∈ ball a' r := ball_mem_nhds _ hr
  have hc := ((φ[q]).continuousAt hq).eventually (hE1.and (hE2.and hE3))
  filter_upwards [hc, (φ[q]).open_source.mem_nhds hq] with p hp hps hpq
  obtain ⟨h1, h2, h3⟩ := hp
  have hzp : (φ[q]).symm ((φ[q]) p) = p := (φ[q]).left_inv hps
  have hza : (φ[q]) p ≠ a' := fun h => hpq ((φ[q]).injOn hps hq h)
  have hzU : (φ[q]) p ∈ U := hrU h1
  have hsv : (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val p = gg ((φ[q]) p) := by
    have := complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth q t ((φ[q]) p)
      ((φ[q]).map_source hps)
    rwa [hzp] at this
  have hTz : T ((φ[q]) p) = (φ[B.c]) p := by
    rw [hT, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hzp]
  have hp0 : p ∈ (φ[B.c]).source := by
    have := hzU.1.1
    rw [hT, OpenPartialHomeomorph.trans_source] at this
    have h' := this.2
    rw [mem_preimage, hzp] at h'
    exact h'
  have hψ := arakelovJRPotential_apply_near C σ hSmooth B ((φ[B.c]) q) hp0
    (by rw [← hTz]; exact ball_subset_closedBall h3)
  rw [hzp] at h2
  have hlog : chartLogNormAt ((φ[B.c]) q) ((φ[B.c]) p) =
      chartLogNormAt a' ((φ[q]) p) + chartLogNorm (dT ((φ[q]) p)) := by
    rw [← hTz, ← hTa]
    have hs := sub_smul_dslope T a' ((φ[q]) p)
    unfold chartLogNormAt chartLogNorm
    rw [← hs, smul_eq_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
      (norm_ne_zero_iff.mpr hzU.1.2)]
    push_cast
    ring
  rw [Submodule.coe_add, Pi.add_apply, hsv, hge h1, hψ, hlog]
  linear_combination h2

/-- **The regular part `D`**: a global smooth scalar equal to `u_q - ψ_b` off the pole. -/
theorem arakelovJR_exists_regular (B : ArakelovJRBase C σ hSmooth) (q : Pt) (hqs : q ∈ (φ[B.c]).source)
    (hb : (φ[B.c]) q ∈ ball a[B] (ρ[B])) :
    ∃ D : Sm, ∀ p, p ≠ q →
      D.val p = u[q] p - arakelovJRPotential C σ hSmooth B ((φ[B.c]) q) p := by
  classical
  obtain ⟨s, hs⟩ := arakelovJR_pole_germ C σ hSmooth A P hConnected B q hqs hb
  let f : Pt → ℂ := fun p =>
    if p = q then s.val q else u[q] p - arakelovJRPotential C σ hSmooth B ((φ[B.c]) q) p
  have hfq : f =ᶠ[𝓝 q] s.val := by
    filter_upwards [hs] with p hp
    by_cases hpq : p = q
    · subst hpq; simp only [f, if_pos rfl]
    · simp only [f, if_neg hpq]; exact hp hpq
  have hmem : f ∈ Sm := by
    letI := complexFibreChartedSpace C σ hSmooth
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f
    intro p
    by_cases hpq : p = q
    · subst hpq
      have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.val := s.property
      exact (hs' p).congr_of_eventuallyEq hfq
    · obtain ⟨su, hsu⟩ :=
        complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A hConnected q p hpq
      obtain ⟨sψ, hsψ⟩ := arakelovJRPotential_exists_smooth_germ C σ hSmooth B ((φ[B.c]) q) p
        (fun hp0 h => hpq ((φ[B.c]).injOn hp0 hqs h))
      have hev : f =ᶠ[𝓝 p] (su - sψ).val := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hpq, hsu, hsψ] with x hx h1 h2
        have hx' : x ≠ q := hx
        simp only [f, if_neg hx', Submodule.coe_sub, Pi.sub_apply]
        rw [h1, h2]
      have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (su - sψ).val := (su - sψ).property
      exact (hs' p).congr_of_eventuallyEq hev
  refine ⟨⟨f, hmem⟩, fun p hpq => ?_⟩
  change f p = _
  simp only [f, if_neg hpq]

/-- **The Faltings Laplacian of the regular part**: `Δ_F D = -V⁻¹ - r_b` everywhere. -/
theorem arakelovJR_regular_laplacian (B : ArakelovJRBase C σ hSmooth) (q : Pt) (hqs : q ∈ (φ[B.c]).source)
    (hb : (φ[B.c]) q ∈ ball a[B] (ρ[B])) (D : Sm)
    (hD : ∀ p, p ≠ q →
      D.val p = u[q] p - arakelovJRPotential C σ hSmooth B ((φ[B.c]) q) p) (p : Pt) :
    (LF D).val p = -(((Measure.real μA univ)⁻¹ : ℝ) : ℂ) -
      arakelovJRResidual C σ hSmooth A B ((φ[B.c]) q) p := by
  have hoff : ∀ p, p ≠ q → (LF D).val p = -(((Measure.real μA univ)⁻¹ : ℝ) : ℂ) -
      arakelovJRResidual C σ hSmooth A B ((φ[B.c]) q) p := by
    intro p hpq
    have hpb : p ∈ (φ[B.c]).source → (φ[B.c]) p ≠ (φ[B.c]) q :=
      fun hp0 h => hpq ((φ[B.c]).injOn hp0 hqs h)
    obtain ⟨su, hsu⟩ :=
      complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A hConnected q p hpq
    obtain ⟨sψ, hsψ⟩ := arakelovJRPotential_exists_smooth_germ C σ hSmooth B ((φ[B.c]) q) p hpb
    have hev : D.val =ᶠ[𝓝 p] (su - sψ).val := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hpq, hsu, hsψ] with x hx h1 h2
      rw [hD x hx, Submodule.coe_sub, Pi.sub_apply, h1, h2]
    rw [complexFibreSmoothScalarFaltingsLaplacian_congr_germ C σ hSmooth A D (su - sψ) p hev,
      arakelovJR_LF_sub C σ hSmooth A, Submodule.coe_sub, Pi.sub_apply,
      complexFibreNormalizedLogPotential_smooth_germ_laplacian C σ hSmooth A P hConnected q p hpq
        su hsu,
      arakelovJRPotential_germ_laplacian C σ hSmooth A B ((φ[B.c]) q) p hpb sψ hsψ]
  by_cases hpq : p = q
  · subst hpq
    haveI := arakelovJR_nhdsWithin_neBot C σ hSmooth p
    have h1 : Tendsto (LF D).val (𝓝[≠] p) (𝓝 ((LF D).val p)) :=
      (complexFibreSmoothScalar_continuous C σ hSmooth _).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hr : ContinuousAt (fun x => arakelovJRResidual C σ hSmooth A B ((φ[B.c]) p) x) p :=
      ContinuousAt.comp (g := fun x : Pt × Pt => arakelovJRResidual C σ hSmooth A B
          ((φ[B.c]) x.1) x.2) (x := p) (f := fun x => (p, x))
        (arakelovJRResidual_continuousAt C σ hSmooth A B hqs hb)
        (continuousAt_const.prodMk continuousAt_id)
    have h2 : Tendsto (fun x => -(((Measure.real μA univ)⁻¹ : ℝ) : ℂ) -
        arakelovJRResidual C σ hSmooth A B ((φ[B.c]) p) x) (𝓝[≠] p)
        (𝓝 (-(((Measure.real μA univ)⁻¹ : ℝ) : ℂ) -
          arakelovJRResidual C σ hSmooth A B ((φ[B.c]) p) p)) :=
      (continuousAt_const.sub hr).tendsto.mono_left nhdsWithin_le_nhds
    have heq : (LF D).val =ᶠ[𝓝[≠] p] fun x => -(((Measure.real μA univ)⁻¹ : ℝ) : ℂ) -
        arakelovJRResidual C σ hSmooth A B ((φ[B.c]) p) x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hoff x hx
    exact tendsto_nhds_unique (h1.congr' heq) h2
  · exact hoff p hpq

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
