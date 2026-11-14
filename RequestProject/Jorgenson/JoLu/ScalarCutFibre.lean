module

public import RequestProject.Jorgenson.JoLu.ScalarHSSection
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityMod
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityOutside

/-!
# R3c, fibre side: the twist-generic splitting of a two-circle cut off a flat annulus

The NS splitting `DirichletConcrete.nsKerSplitting` (`CollarDtNRestriction*`, `CollarDtNDensity*`)
is written for the plumbing spin line at twist `½`. Its proof only uses a **flat collar** around
the two cut circles. Here it is redone for an arbitrary line atlas and an arbitrary twist
`τ₀ ∈ [0, 1]`, on top of the twist-generic collar layer `TwCollar` of `ScalarHSChart`:

* `TwAnnCut τ₀ Ar Hm`: a `TwoCircleCut` whose two circles `|z| = ρ₁ < ρ₂` (twist `τ₀`) lie in one
  flat collar `C : TwCollar τ₀ Ar Hm` (`C.lo < ρ₁ < ρ₂ < C.hi ≤ 1`);
* `ρa = twRestr`, the outside piece `outside = outsideKerClosedForm …`, `ρo = outRestr …`;
* `γa`: the annulus traces of `ρa u` are the two-circle traces of `u`;
* `ρo_eq_zero_of_supp`, `ρa_eq_zero_of_vanish`;
* `tw_hDa`: zero-trace annulus elements are limits of restrictions of sections supported in the
  open annulus (finite syntheses `twSection`);
* `tw_hMod`: the trace-small modification (radial cutoff, two collar approximations), hence
  `hDo` by `outside_density_of_mod`;
* **`TwAnnCut.kerSplitting`**: the `KerClosedSplitting` of the two-circle form into `outside` and
  the flat annulus `annulusKerClosedForm τ₀ (log (ρ₂/ρ₁))`, with no hypotheses.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.JoLu.ScalarHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCut

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {τ₀ : ℝ} {Ar : ComplexFibreSmoothAreaDensity 𝔛}
  {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}

/-! ### Traces only depend on the chart, the radius and the twist -/

section Congr

variable (Pt : ComplexFibreFiniteFramePartition 𝔛)

theorem neckTraceReal_congr (c c' : NeckCircle 𝔛) (hj : c.j = c'.j) (hr : c.r₀ = c'.r₀)
    (hτ : c.τ = c'.τ) : neckTraceReal c Pt Ar Hm = neckTraceReal c' Pt Ar Hm := by
  ext1 u
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_eq (neckTraceReal _ _ _ _).continuous (neckTraceReal _ _ _ _).continuous)
    fun f => ?_
  rw [gReal_apply, neckTraceReal_ofSmooth, neckTraceReal_ofSmooth,
    traceSmooth_eq_of_coeff _ Pt Ar Hm c c' hr hτ f f (fun θ => by rw [hj])]

end Congr

/-! ### The cut data -/

/-- **A two-circle cut inside one flat collar of twist `τ₀`.** -/
structure TwAnnCut (τ₀ : ℝ) (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  C : TwCollar τ₀ Ar Hm
  ρ₁ : ℝ
  ρ₂ : ℝ
  h₁ : C.lo < ρ₁
  h₁₂ : ρ₁ < ρ₂
  h₂ : ρ₂ < C.hi
  hi_le : C.hi ≤ 1
  T : TwoCircleCut 𝔛
  j₁ : T.c₁.j = C.j
  j₂ : T.c₂.j = C.j
  r₁ : T.c₁.r₀ = ρ₁
  r₂ : T.c₂.r₀ = ρ₂
  t₁ : T.c₁.τ = τ₀
  t₂ : T.c₂.τ = τ₀

namespace TwAnnCut

variable (D : TwAnnCut τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

theorem length_pos : 0 < Real.log (D.ρ₂ / D.ρ₁) := tw_length_pos D.C D.h₁ D.h₁₂

theorem ρ₁_pos : 0 < D.ρ₁ := D.C.lo_pos.trans D.h₁

theorem ρ₂_pos : 0 < D.ρ₂ := D.ρ₁_pos.trans D.h₁₂

/-- The two-circle closed form. -/
abbrev form := twoCircleClosedForm Pt Ar Hm D.T

/-- The flat annulus piece. -/
abbrev ann := annulusKerClosedForm τ₀ D.length_pos

/-- The annulus restriction. -/
abbrev ρa := twRestr D.C Pt D.h₁ D.h₁₂ D.h₂

theorem ρa_q_le (u) : D.ann.q (D.ρa Pt u) (D.ρa Pt u) ≤ (D.form Pt).q u u :=
  twRestr_q_le D.C Pt D.h₁ D.h₁₂ D.h₂ _ (twoTrace_surjective Pt Ar Hm D.T) u

theorem ρa_m_le (u) : D.ann.m (D.ρa Pt u) (D.ρa Pt u) ≤ ‖(D.form Pt).ι u‖ ^ 2 :=
  twRestr_m_le D.C Pt D.h₁ D.h₁₂ D.h₂ _ (twoTrace_surjective Pt Ar Hm D.T) u

/-- **The outside piece** `X°`. -/
abbrev outside :=
  outsideKerClosedForm (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt)

/-- The outside restriction. -/
abbrev ρo := outRestr (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt)

theorem trace₁_eq : neckTraceReal D.T.c₁ Pt Ar Hm =
    neckTraceReal (D.C.circle D.ρ₁ D.h₁ (D.h₁₂.trans D.h₂)) Pt Ar Hm :=
  neckTraceReal_congr Pt _ _ D.j₁ D.r₁ D.t₁

theorem trace₂_eq : neckTraceReal D.T.c₂ Pt Ar Hm =
    neckTraceReal (D.C.circle D.ρ₂ (D.h₁.trans D.h₁₂) D.h₂) Pt Ar Hm :=
  neckTraceReal_congr Pt _ _ D.j₂ D.r₂ D.t₂

/-- **`γa`**: the annulus traces of `ρa u` are the two-circle traces of `u`. -/
theorem γa (u) : D.ann.γ (D.ρa Pt u) = (D.form Pt).γ u := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (γVa _ _ (D.ρa Pt u)).fst = (twoTrace Pt Ar Hm D.T u).fst
    rw [twRestr_γ_fst, twoTrace_fst, D.trace₁_eq]
  · change (γVa _ _ (D.ρa Pt u)).snd = (twoTrace Pt Ar Hm D.T u).snd
    rw [twRestr_γ_snd, twoTrace_snd, D.trace₂_eq]

theorem form_γ_graph_fst (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    ((D.form Pt).γ (gReal Pt f)).fst = Realify.up (traceSmooth D.T.c₁ Pt Ar Hm f) := by
  change (twoTrace Pt Ar Hm D.T (gReal Pt f)).fst = _
  rw [twoTrace_fst, gReal_apply, neckTraceReal_ofSmooth]

theorem form_γ_graph_snd (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    ((D.form Pt).γ (gReal Pt f)).snd = Realify.up (traceSmooth D.T.c₂ Pt Ar Hm f) := by
  change (twoTrace Pt Ar Hm D.T (gReal Pt f)).snd = _
  rw [twoTrace_snd, gReal_apply, neckTraceReal_ofSmooth]

theorem norm_sq_form_γ_graph (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    ‖(D.form Pt).γ (gReal Pt f)‖ ^ 2 =
      ‖traceSmooth D.T.c₁ Pt Ar Hm f‖ ^ 2 + ‖traceSmooth D.T.c₂ Pt Ar Hm f‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, form_γ_graph_fst, form_γ_graph_snd]
  rfl

/-- The two-circle trace vanishes if the collar-chart coefficient vanishes on both circles. -/
theorem γ_graph_eq_zero (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (hc : ∀ z : ℂ, (‖z‖ = D.ρ₁ ∨ ‖z‖ = D.ρ₂) →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j z = 0) :
    (D.form Pt).γ (gReal Pt f) = 0 := by
  have hz : ∀ (c : NeckCircle 𝔛), c.j = D.C.j → (c.r₀ = D.ρ₁ ∨ c.r₀ = D.ρ₂) →
      traceSmooth c Pt Ar Hm f = 0 := by
    intro c hj hr
    ext n
    rw [traceSmooth_apply]
    refine traceCoord_eq_zero_of c f (fun θ => ?_) n
    rw [hj]
    refine hc _ ?_
    rw [norm_cyl, Real.exp_log c.r₀_pos]
    exact hr
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ((D.form Pt).γ (gReal Pt f)).fst = 0
    rw [form_γ_graph_fst, hz _ D.j₁ (Or.inl D.r₁)]
    rfl
  · change ((D.form Pt).γ (gReal Pt f)).snd = 0
    rw [form_γ_graph_snd, hz _ D.j₂ (Or.inr D.r₂)]
    rfl

set_option maxHeartbeats 2000000 in
/-- **Sections supported in the open annulus have zero outside restriction.** -/
theorem ρo_eq_zero_of_supp (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (hsupp : ∀ i z, z ∉ regionPull 𝔛 D.C.j (openAnnRegion D.ρ₁ D.ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z
        = 0) :
    D.ρo Pt (gReal Pt f) = 0 := by
  have hsub := tw_annRegion_subset D.C D.h₁ D.h₁₂ D.h₂
  have hsupp' : ∀ i z, z ∉ regionPull 𝔛 D.C.j (annRegion D.ρ₁ D.ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z
        = 0 :=
    fun i z hz => hsupp i z fun h => hz (regionPull_mono (openAnnRegion_subset _ _) i h)
  have hq : (D.form Pt).q (gReal Pt f) (gReal Pt f) =
      D.ann.q (D.ρa Pt (gReal Pt f)) (D.ρa Pt (gReal Pt f)) := by
    change _ = qVa τ₀ _ (twRestr D.C Pt D.h₁ D.h₁₂ D.h₂ (gReal Pt f))
      (twRestr D.C Pt D.h₁ D.h₁₂ D.h₂ (gReal Pt f))
    rw [twRestr_graph_q_eq, integral_region_dbarDensity_eq Pt _ _ _
      (measurableSet_annRegion _ _) hsub (fun i z hz => (hsupp' i z hz).2)]
    exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f
  have hm : ‖(D.form Pt).ι (gReal Pt f)‖ ^ 2 =
      D.ann.m (D.ρa Pt (gReal Pt f)) (D.ρa Pt (gReal Pt f)) := by
    change _ = mVa τ₀ _ (twRestr D.C Pt D.h₁ D.h₁₂ D.h₂ (gReal Pt f))
      (twRestr D.C Pt D.h₁ D.h₁₂ D.h₂ (gReal Pt f))
    rw [twRestr_graph_m_eq, integral_region_scalarDensity_eq Pt _ _ _ _
      (measurableSet_annRegion _ _) hsub (fun i z hz => (hsupp' i z hz).1)]
    exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f
  have hγ := D.γ_graph_eq_zero Pt f (fun z hz => by
    refine (hsupp _ z fun h => ?_).1
    rw [regionPull_self ((openAnnRegion_subset _ _).trans hsub)] at h
    have k1 : D.ρ₁ < ‖z‖ := h.1
    have k2 : ‖z‖ < D.ρ₂ := h.2
    rcases hz with hz | hz
    · rw [hz] at k1; exact lt_irrefl _ k1
    · rw [hz] at k2; exact lt_irrefl _ k2)
  exact outRestr_eq_zero_of _ _ _ _ _ hq hm hγ

end TwAnnCut

/-! ### Collar restrictions -/

section Collar

variable (C : TwCollar τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

set_option maxHeartbeats 2000000 in
/-- **Vanishing of a collar restriction**: if the collar-chart coefficient vanishes for
`a' < |z| < b'`, `[a, b] ⊆ (a', b')`, then the restriction to `[a, b]` is zero. -/
theorem twRestr_graph_eq_zero_of {a b a' b' : ℝ} (ka : C.lo < a) (kab : a < b) (kb : b < C.hi)
    (ha' : a' < a) (hb' : b < b') (u : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (hvan : ∀ z : ℂ, a' < ‖z‖ → ‖z‖ < b' →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u)
        C.j z = 0) :
    twRestr C Pt ka kab kb (gReal Pt u) = 0 := by
  have ha0 : 0 < a := C.lo_pos.trans ka
  have hb0 : 0 < b := ha0.trans kab
  rw [twRestr_graph, ← map_zero (ΦVa τ₀ (Real.log (b / a)))]
  refine ΦVa_eq_of_eqOn (tw_length_pos C ka kab).le _ 0 fun t ht θ => ?_
  have hLa := tw_length_add C ka kab
  have hs1 : Real.log a ≤ t + Real.log a := by linarith [ht.1]
  have hs2 : t + Real.log a ≤ Real.log b := by linarith [ht.2]
  have hs : t + Real.log a ∈ C.strip :=
    ⟨lt_of_lt_of_le (Real.log_lt_log C.lo_pos ka) hs1,
      lt_of_le_of_lt hs2 (Real.log_lt_log hb0 kb)⟩
  set F := chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j with hF
  have hmem := C.cyl_mem_target_of_strip hs θ
  have e1 : a ≤ ‖cyl (t + Real.log a) θ‖ := by
    rw [norm_cyl, ← Real.exp_log ha0]; exact Real.exp_le_exp.mpr (by rw [Real.log_exp]; exact hs1)
  have e2 : ‖cyl (t + Real.log a) θ‖ ≤ b := by
    rw [norm_cyl, ← Real.exp_log hb0]; exact Real.exp_le_exp.mpr hs2
  have hU : IsOpen ({z : ℂ | a' < ‖z‖} ∩ {z | ‖z‖ < b'} ∩
      (complexFibreLineFrameChart 𝔛 C.j).target) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter (complexFibreLineFrameChart _ _).open_target
  have hev : F =ᶠ[𝓝 (cyl (t + Real.log a) θ)] fun _ => 0 := by
    filter_upwards [hU.mem_nhds ⟨⟨show a' < _ by linarith, show _ < b' by linarith⟩, hmem⟩]
      with z hz
    rw [hF, chartRep_eq_coeff _ _ hz.2]
    exact hvan z hz.1.1 hz.1.2
  have h0 : F (cyl (t + Real.log a) θ) = 0 := hev.eq_of_nhds
  have hd : fderiv ℝ F (cyl (t + Real.log a) θ) = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  refine ⟨?_, ?_, ?_⟩
  · change twG C (Real.log a) (complexFibreLineEnergySectionEquiv _ _ _ _ u) t θ = 0
    rw [twG_of_mem C _ _ hs, cylFrame, ← hF, h0, mul_zero]
  · change twGs C (Real.log a) (complexFibreLineEnergySectionEquiv _ _ _ _ u) t θ = 0
    rw [twGs_of_mem C _ _ hs, cylFrameS, cylFrame, ← hF, h0, hd]
    simp
  · change twGθ C (Real.log a) (complexFibreLineEnergySectionEquiv _ _ _ _ u) t θ = 0
    rw [twGθ_of_mem C _ _ hs, cylFrameθ, cylFrame, ← hF, h0, hd]
    simp

/-- **The annulus section of a finite-synthesis section is the synthesis.** -/
theorem twRestr_twSection {a b : ℝ} (ka : C.lo < a) (kab : a < b) (kb : b < C.hi) (hb1 : b ≤ 1)
    (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (Real.log (b / a) - δ) → ψ n t = 0)
    (y : cylSub τ₀ (Real.log (b / a)))
    (hy : (y : CylTriple) = finSynth τ₀ s ψ (fun n => deriv (ψ n))) :
    twRestr C Pt ka kab kb (gReal Pt (twSection C Pt ka kab kb hb1 s ψ hδ hψs hψ0)) =
      ΦVa _ _ y := by
  have hL := tw_length_pos C ka kab
  have hadd := tw_length_add C ka kab
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (twSection C Pt ka kab kb hb1 s ψ hδ hψs hψ0) with hf
  have hC := twTriple_cylinderC1 C (Real.log a) f
  have hF := cylinderC1_finSynth_smooth (τ' := τ₀) (a := Real.log C.lo - Real.log a)
    (b := Real.log C.hi - Real.log a) s hψs
  have hstrip : ∀ t ∈ Ioo (Real.log C.lo - Real.log a) (Real.log C.hi - Real.log a),
      t + Real.log a ∈ C.strip := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hG : ∀ t ∈ Ioo (Real.log C.lo - Real.log a) (Real.log C.hi - Real.log a), ∀ θ,
      twG C (Real.log a) f t θ = (finSynth τ₀ s ψ (fun n => deriv (ψ n))).1 t θ := by
    intro t ht θ
    rw [twG_of_mem C _ _ (hstrip t ht),
      cylFrame_twSection C Pt ka kab kb hb1 s ψ hδ hψs hψ0 (hstrip t ht) θ, add_sub_cancel_right]
  rw [twRestr_graph]
  refine ΦVa_eq_of_eqOn hL.le _ y fun t ht θ => ?_
  have hlo : Real.log C.lo < Real.log a := Real.log_lt_log C.lo_pos ka
  have hhi : Real.log b < Real.log C.hi :=
    Real.log_lt_log ((C.lo_pos.trans ka).trans kab) kb
  have htI : t ∈ Ioo (Real.log C.lo - Real.log a) (Real.log C.hi - Real.log a) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hy]
  change twG C (Real.log a) f t θ = _ ∧ twGs C (Real.log a) f t θ = _ ∧
    twGθ C (Real.log a) f t θ = _
  refine ⟨hG t htI θ, ?_, ?_⟩
  · have h1 := hC.deriv_s t htI θ
    have h2 := hF.deriv_s t htI θ
    have heq : (fun t' => twG C (Real.log a) f t' θ) =ᶠ[𝓝 t]
        (fun t' => (finSynth τ₀ s ψ (fun n => deriv (ψ n))).1 t' θ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htI) fun t' ht' => hG t' ht' θ
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  · have h1 := hC.deriv_θ t htI θ
    have h2 := hF.deriv_θ t htI θ
    have heq : twG C (Real.log a) f t = (finSynth τ₀ s ψ (fun n => deriv (ψ n))).1 t :=
      funext (hG t htI)
    rw [heq] at h1
    exact h1.unique h2

/-- **Annulus `H¹₀`-density on a sub-annulus of a flat collar.** -/
theorem tw_hDa {a b : ℝ} (ka : C.lo < a) (kab : a < b) (kb : b < C.hi) (hb1 : b ≤ 1)
    (w : Va τ₀ (Real.log (b / a))) (hw : γVa _ _ w = 0) :
    w ∈ closure {x | ∃ f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm,
        (∀ i z, z ∉ regionPull 𝔛 C.j (openAnnRegion a b) i →
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z
            = 0 ∧
          complexFibreOriginalLineDbarCoefficient _
            (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0) ∧
        twRestr C Pt ka kab kb (gReal Pt f) = x} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, ψ, δ, hδ, hψs, hψ0, y, hy, hwy⟩ :=
    exists_smooth_finSynth_near (tw_length_pos C ka kab) w hw hε
  refine ⟨ΦVa _ _ y, ⟨twSection C Pt ka kab kb hb1 s ψ hδ hψs hψ0,
    twSection_supp C Pt ka kab kb hb1 s ψ hδ hψs hψ0,
    twRestr_twSection C Pt ka kab kb hb1 s ψ hδ hψs hψ0 y hy⟩, ?_⟩
  rw [dist_eq_norm]
  exact hwy

set_option maxHeartbeats 4000000 in
/-- **Collar approximation**: on a sub-annulus `[a, b]` of a flat collar there is `K > 0` such
that for every smooth `χ` and `η > 0` some smooth `f'` supported in the open annulus has
`‖ρ_{ab} χ − ρ_{ab} f'‖ ≤ K ‖γ_{ab} (ρ_{ab} χ)‖ + η`. -/
theorem tw_collar_approx {a b : ℝ} (ka : C.lo < a) (kab : a < b) (kb : b < C.hi) (hb1 : b ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (χ : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) (η : ℝ), 0 < η →
      ∃ f' : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm,
      (∀ i z, z ∉ regionPull 𝔛 C.j (openAnnRegion a b) i →
        complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f') i z
          = 0 ∧
        complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f')
          i z = 0) ∧
      ‖twRestr C Pt ka kab kb (gReal Pt χ) - twRestr C Pt ka kab kb (gReal Pt f')‖ ≤
        K * ‖γVa _ _ (twRestr C Pt ka kab kb (gReal Pt χ))‖ + η := by
  obtain ⟨K, hK, hlift⟩ := exists_γVa_lift τ₀ (tw_length_pos C ka kab)
  refine ⟨K, hK, fun χ η hη => ?_⟩
  generalize twRestr C Pt ka kab kb (gReal Pt χ) = X
  obtain ⟨ℓ, hℓγ, hℓ⟩ := hlift (γVa _ _ X)
  have hw : γVa _ _ (X - ℓ) = 0 := by rw [map_sub, hℓγ, sub_self]
  have hcl := tw_hDa C Pt ka kab kb hb1 (X - ℓ) hw
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨_, ⟨f', hf's, rfl⟩, hd⟩ := hcl η hη
  refine ⟨f', hf's, ?_⟩
  have e : X - twRestr C Pt ka kab kb (gReal Pt f') =
      ℓ + ((X - ℓ) - twRestr C Pt ka kab kb (gReal Pt f')) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [← dist_eq_norm]
  linarith

end Collar


/-! ### The trace-small modification and the splitting -/

namespace TwAnnCut

variable (D : TwAnnCut τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

set_option maxHeartbeats 2000000 in
/-- **Sections vanishing on the closed annulus have zero annulus restriction.** -/
theorem ρa_eq_zero_of_vanish (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (hvan : ∀ z ∈ closedAnnRegion D.ρ₁ D.ρ₂,
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j z = 0) :
    D.ρa Pt (gReal Pt f) = 0 := by
  have hq : qVa τ₀ (Real.log (D.ρ₂ / D.ρ₁)) (D.ρa Pt (gReal Pt f)) (D.ρa Pt (gReal Pt f)) = 0 := by
    rw [twRestr_graph_q_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ annRegion D.ρ₁ D.ρ₂
    · rw [indicator_of_mem hz, complexFibreLineDbarEnergyDensity,
        (hvan z (annRegion_subset_closed _ _ hz)).2]
      simp
    · rw [indicator_of_notMem hz]; rfl
  have hm : mVa τ₀ (Real.log (D.ρ₂ / D.ρ₁)) (D.ρa Pt (gReal Pt f)) (D.ρa Pt (gReal Pt f)) = 0 := by
    rw [twRestr_graph_m_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ annRegion D.ρ₁ D.ρ₂
    · rw [indicator_of_mem hz, complexFibreLineScalarEnergyDensity,
        (hvan z (annRegion_subset_closed _ _ hz)).1]
      simp
    · rw [indicator_of_notMem hz]; rfl
  have hγ := D.γ_graph_eq_zero Pt f (fun z hz => by
    refine (hvan z ?_).1
    have := D.h₁₂
    rcases hz with hz | hz
    · exact ⟨show D.ρ₁ ≤ ‖z‖ by rw [hz], show ‖z‖ ≤ D.ρ₂ by rw [hz]; exact this.le⟩
    · exact ⟨show D.ρ₁ ≤ ‖z‖ by rw [hz]; exact this.le, show ‖z‖ ≤ D.ρ₂ by rw [hz]⟩)
  have h1 := norm_sq_Va τ₀ (Real.log (D.ρ₂ / D.ρ₁)) (D.ρa Pt (gReal Pt f))
  have hγ' : γVa τ₀ (Real.log (D.ρ₂ / D.ρ₁)) (D.ρa Pt (gReal Pt f)) = 0 := by
    have := D.γa Pt (gReal Pt f)
    rw [hγ] at this
    exact this
  rw [hq, hm, hγ', norm_zero] at h1
  have h2 : ‖D.ρa Pt (gReal Pt f)‖ ^ 2 = 0 := by rw [h1]; ring
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)

theorem form_γ_graph_eq_of (u v : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (e1 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u)
        D.C.j (cyl (Real.log D.ρ₁) θ) =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ v)
        D.C.j (cyl (Real.log D.ρ₁) θ))
    (e2 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u)
        D.C.j (cyl (Real.log D.ρ₂) θ) =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ v)
        D.C.j (cyl (Real.log D.ρ₂) θ)) :
    (D.form Pt).γ (gReal Pt u) = (D.form Pt).γ (gReal Pt v) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ((D.form Pt).γ (gReal Pt u)).fst = ((D.form Pt).γ (gReal Pt v)).fst
    rw [form_γ_graph_fst, form_γ_graph_fst,
      traceSmooth_eq_of_coeff _ Pt Ar Hm _ _ rfl rfl u v (fun θ => by rw [D.j₁, D.r₁]; exact e1 θ)]
  · change ((D.form Pt).γ (gReal Pt u)).snd = ((D.form Pt).γ (gReal Pt v)).snd
    rw [form_γ_graph_snd, form_γ_graph_snd,
      traceSmooth_eq_of_coeff _ Pt Ar Hm _ _ rfl rfl u v (fun θ => by rw [D.j₂, D.r₂]; exact e2 θ)]

set_option maxHeartbeats 4000000 in
/-- **The outside energy of a section supported in `(r₁, r₂)`** is the energy of the two collars
`[r₁, ρ₁]`, `[ρ₂, r₂]` plus the squared trace. -/
theorem norm_sq_ρo_collars {r₁ r₂ : ℝ} (k₁ : D.C.lo < r₁) (k₁₁ : r₁ < D.ρ₁)
    (k₂₂ : D.ρ₂ < r₂) (k₂ : r₂ < D.C.hi) (u : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (hsupp : ∀ i z, z ∉ regionPull 𝔛 D.C.j (openAnnRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z
        = 0) :
    ‖D.ρo Pt (gReal Pt u)‖ ^ 2 =
      (qVa τ₀ (Real.log (D.ρ₁ / r₁))
          (twRestr D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) (gReal Pt u))
          (twRestr D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) (gReal Pt u)) +
        mVa τ₀ (Real.log (D.ρ₁ / r₁))
          (twRestr D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) (gReal Pt u))
          (twRestr D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) (gReal Pt u))) +
      (qVa τ₀ (Real.log (r₂ / D.ρ₂))
          (twRestr D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ (gReal Pt u))
          (twRestr D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ (gReal Pt u)) +
        mVa τ₀ (Real.log (r₂ / D.ρ₂))
          (twRestr D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ (gReal Pt u))
          (twRestr D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ (gReal Pt u))) +
      ‖(D.form Pt).γ (gReal Pt u)‖ ^ 2 := by
  have hr12 : r₁ < r₂ := k₁₁.trans (D.h₁₂.trans k₂₂)
  have hsub := tw_annRegion_subset D.C k₁ hr12 k₂
  have hcsub := tw_closedAnnRegion_subset D.C k₁ hr12 k₂
  have hsupp' : ∀ i z, z ∉ regionPull 𝔛 D.C.j (annRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z
        = 0 :=
    fun i z hz => hsupp i z fun h => hz (regionPull_mono (openAnnRegion_subset r₁ r₂) i h)
  have hq : (D.form Pt).q (gReal Pt u) (gReal Pt u) =
      ∫ z, (annRegion r₁ r₂).indicator (complexFibreLineDbarEnergyDensity _ Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) D.C.j) z := by
    rw [integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion r₁ r₂) hsub
      (fun i z hz => (hsupp' i z hz).2)]
    exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u
  have hm : ‖(D.form Pt).ι (gReal Pt u)‖ ^ 2 =
      ∫ z, (annRegion r₁ r₂).indicator (complexFibreLineScalarEnergyDensity _ Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) D.C.j) z := by
    rw [integral_region_scalarDensity_eq Pt _ _ _ _ (measurableSet_annRegion r₁ r₂) hsub
      (fun i z hz => (hsupp' i z hz).1)]
    exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u
  have sq := integral_annRegion_split k₁₁.le D.h₁₂.le k₂₂.le
    ((complexFibreLineDbarEnergyDensity_continuousOn _ Hm
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) D.C.j).mono hcsub)
  have sm := integral_annRegion_split k₁₁.le D.h₁₂.le k₂₂.le
    ((complexFibreLineScalarEnergyDensity_continuousOn _ Ar Hm
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) D.C.j).mono hcsub)
  have q1 := twRestr_graph_q_eq D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) u
  have q2 := twRestr_graph_q_eq D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ u
  have m1 := twRestr_graph_m_eq D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) u
  have m2 := twRestr_graph_m_eq D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ u
  have qA := twRestr_graph_q_eq D.C Pt D.h₁ D.h₁₂ D.h₂ u
  have mA := twRestr_graph_m_eq D.C Pt D.h₁ D.h₁₂ D.h₂ u
  have e := norm_sq_outΦ (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt) (gReal Pt u)
  change ‖D.ρo Pt (gReal Pt u)‖ ^ 2 = _ at e
  change _ = ((D.form Pt).q (gReal Pt u) (gReal Pt u) -
      qVa τ₀ _ (D.ρa Pt (gReal Pt u)) (D.ρa Pt (gReal Pt u))) +
    (‖(D.form Pt).ι (gReal Pt u)‖ ^ 2 - mVa τ₀ _ (D.ρa Pt (gReal Pt u)) (D.ρa Pt (gReal Pt u))) +
    ‖(D.form Pt).γ (gReal Pt u)‖ ^ 2 at e
  linear_combination e + hq + hm - qA - mA - q1 - q2 - m1 - m2 + sq + sm

set_option maxHeartbeats 2000000 in
/-- **The trace on the inner collar** `[r₁, ρ₁]` of a section vanishing on `|z| = r₁` and
agreeing with `f` on `|z| = ρ₁` is bounded by the two-circle trace of `f`. -/
theorem norm_γVa_collar₁_le {r₁ : ℝ} (k₁ : D.C.lo < r₁) (k₁₁ : r₁ < D.ρ₁)
    (χ f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (h0 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ)
      D.C.j (cyl (Real.log r₁) θ) = 0)
    (h1 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ)
        D.C.j (cyl (Real.log D.ρ₁) θ) =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j (cyl (Real.log D.ρ₁) θ)) :
    ‖γVa _ _ (twRestr D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) (gReal Pt χ))‖ ≤
      ‖(D.form Pt).γ (gReal Pt f)‖ := by
  have eX : ‖γVa _ _ (twRestr D.C Pt k₁ k₁₁ (D.h₁₂.trans D.h₂) (gReal Pt χ))‖ ^ 2 =
      ‖traceSmooth (D.C.circle r₁ k₁ (k₁₁.trans (D.h₁₂.trans D.h₂))) Pt Ar Hm χ‖ ^ 2 +
        ‖traceSmooth (D.C.circle D.ρ₁ (k₁.trans k₁₁) (D.h₁₂.trans D.h₂)) Pt Ar Hm χ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, twRestr_γ_fst, twRestr_γ_snd, gReal_apply,
      neckTraceReal_ofSmooth, neckTraceReal_ofSmooth]
    rfl
  have t1 : traceSmooth (D.C.circle r₁ k₁ (k₁₁.trans (D.h₁₂.trans D.h₂))) Pt Ar Hm χ = 0 := by
    ext n
    rw [traceSmooth_apply]
    exact traceCoord_eq_zero_of _ _ h0 n
  have t2 : traceSmooth (D.C.circle D.ρ₁ (k₁.trans k₁₁) (D.h₁₂.trans D.h₂)) Pt Ar Hm χ =
      traceSmooth D.T.c₁ Pt Ar Hm f :=
    traceSmooth_eq_of_coeff _ Pt Ar Hm _ _ D.r₁.symm D.t₁.symm χ f
      (fun θ => by rw [D.j₁]; exact h1 θ)
  have eT := D.norm_sq_form_γ_graph Pt f
  rw [t1, t2, norm_zero] at eX
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [eX, eT]
  nlinarith [sq_nonneg ‖traceSmooth D.T.c₂ Pt Ar Hm f‖]

set_option maxHeartbeats 2000000 in
/-- **The trace on the outer collar** `[ρ₂, r₂]`. -/
theorem norm_γVa_collar₂_le {r₂ : ℝ} (k₂₂ : D.ρ₂ < r₂) (k₂ : r₂ < D.C.hi)
    (χ f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (h0 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ)
      D.C.j (cyl (Real.log r₂) θ) = 0)
    (h1 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ)
        D.C.j (cyl (Real.log D.ρ₂) θ) =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j (cyl (Real.log D.ρ₂) θ)) :
    ‖γVa _ _ (twRestr D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ (gReal Pt χ))‖ ≤
      ‖(D.form Pt).γ (gReal Pt f)‖ := by
  have eX : ‖γVa _ _ (twRestr D.C Pt (D.h₁.trans D.h₁₂) k₂₂ k₂ (gReal Pt χ))‖ ^ 2 =
      ‖traceSmooth (D.C.circle D.ρ₂ (D.h₁.trans D.h₁₂) (k₂₂.trans k₂)) Pt Ar Hm χ‖ ^ 2 +
        ‖traceSmooth (D.C.circle r₂ ((D.h₁.trans D.h₁₂).trans k₂₂) k₂) Pt Ar Hm χ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, twRestr_γ_fst, twRestr_γ_snd, gReal_apply,
      neckTraceReal_ofSmooth, neckTraceReal_ofSmooth]
    rfl
  have t2 : traceSmooth (D.C.circle r₂ ((D.h₁.trans D.h₁₂).trans k₂₂) k₂) Pt Ar Hm χ = 0 := by
    ext n
    rw [traceSmooth_apply]
    exact traceCoord_eq_zero_of _ _ h0 n
  have t1 : traceSmooth (D.C.circle D.ρ₂ (D.h₁.trans D.h₁₂) (k₂₂.trans k₂)) Pt Ar Hm χ =
      traceSmooth D.T.c₂ Pt Ar Hm f :=
    traceSmooth_eq_of_coeff _ Pt Ar Hm _ _ D.r₂.symm D.t₂.symm χ f
      (fun θ => by rw [D.j₂]; exact h1 θ)
  have eT := D.norm_sq_form_γ_graph Pt f
  rw [t1, t2, norm_zero] at eX
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [eX, eT]
  nlinarith [sq_nonneg ‖traceSmooth D.T.c₁ Pt Ar Hm f‖]

set_option maxHeartbeats 40000000 in
/-- **The trace-small modification property** for a two-circle cut in a flat collar. -/
theorem tw_hMod : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) (ε : ℝ), 0 < ε →
      ∃ g : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm,
        (∀ z ∈ closedAnnRegion D.ρ₁ D.ρ₂,
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ g)
            D.C.j z = 0 ∧
          complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ g)
            D.C.j z = 0) ∧
        ‖D.ρo Pt (gReal Pt g) - D.ρo Pt (gReal Pt f)‖ ≤
          K * ‖(D.form Pt).γ (gReal Pt f)‖ + ε := by
  have h₁ := D.h₁
  have h₁₂ := D.h₁₂
  have h₂ := D.h₂
  have hle := D.hi_le
  obtain ⟨r₁, k₁, k₁₁⟩ := exists_between h₁
  obtain ⟨r₂, k₂₂, k₂⟩ := exists_between h₂
  have hr₁0 : 0 < r₁ := D.C.lo_pos.trans k₁
  have hρ₁0 : 0 < D.ρ₁ := hr₁0.trans k₁₁
  have hρ₂0 : 0 < D.ρ₂ := hρ₁0.trans h₁₂
  have hr₂0 : 0 < r₂ := hρ₂0.trans k₂₂
  obtain ⟨K₁, hK₁, hC₁⟩ := tw_collar_approx D.C Pt k₁ k₁₁ (h₁₂.trans h₂) (by linarith)
  obtain ⟨K₂, hK₂, hC₂⟩ := tw_collar_approx D.C Pt (h₁.trans h₁₂) k₂₂ k₂ (by linarith)
  refine ⟨K₁ + K₂ + 1, by positivity, fun f ε hε => ?_⟩
  obtain ⟨ζ, hζs, hζc, hζt, hζ1⟩ := exists_radial_cutoff hr₁0 k₁₁ h₁₂.le k₂₂
  have hTgt : openAnnRegion r₁ r₂ ⊆ (complexFibreLineFrameChart 𝔛 D.C.j).target :=
    (openAnnRegion_subset r₁ r₂).trans
      (tw_annRegion_subset D.C k₁ (k₁₁.trans (h₁₂.trans k₂₂)) k₂)
  have hT1 : openAnnRegion r₁ D.ρ₁ ⊆ (complexFibreLineFrameChart 𝔛 D.C.j).target :=
    (openAnnRegion_subset r₁ D.ρ₁).trans (tw_annRegion_subset D.C k₁ k₁₁ (h₁₂.trans h₂))
  have hT2 : openAnnRegion D.ρ₂ r₂ ⊆ (complexFibreLineFrameChart 𝔛 D.C.j).target :=
    (openAnnRegion_subset D.ρ₂ r₂).trans (tw_annRegion_subset D.C (h₁.trans h₁₂) k₂₂ k₂)
  have hζD := coe_chartCutoff 𝔛 D.C.j ζ hζs hζc (hζt.trans hTgt)
  generalize chartCutoff 𝔛 D.C.j ζ hζs hζc (hζt.trans hTgt) = ζD at hζD
  have hζ0 : ∀ z : ℂ, (‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) → ζ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have h' := hζt h
      rcases hz with hz | hz
      · exact absurd h'.1 (not_lt.mpr hz)
      · exact absurd h'.2 (not_lt.mpr hz)
  obtain ⟨χf, hEχ⟩ : ∃ χf : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm,
      complexFibreLineEnergySectionEquiv _ _ _ _ χf =
        cutSec _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.C.j ζD :=
    ⟨_, LinearEquiv.apply_symm_apply _ _⟩
  have hcχ : ∀ z, complexFibreOriginalLineCoefficient _
      (complexFibreLineEnergySectionEquiv _ _ _ _ χf) D.C.j z =
      (ζ z : ℂ) * complexFibreOriginalLineCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.C.j z := fun z => by
    rw [hEχ, coeff_cutSec_self, hζD]
  obtain ⟨f₁, hf₁s, hf₁n⟩ := hC₁ χf (ε / 2) (half_pos hε)
  obtain ⟨f₂, hf₂s, hf₂n⟩ := hC₂ χf (ε / 2) (half_pos hε)
  have f₁z : ∀ z : ℂ, D.ρ₁ ≤ ‖z‖ →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₁)
        D.C.j z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₁)
        D.C.j z = 0 := fun z hz =>
    hf₁s _ z (by rw [regionPull_self hT1]; exact fun h => absurd h.2 (not_lt.mpr hz))
  have f₂z : ∀ z : ℂ, ‖z‖ ≤ D.ρ₂ →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₂)
        D.C.j z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₂)
        D.C.j z = 0 := fun z hz =>
    hf₂s _ z (by rw [regionPull_self hT2]; exact fun h => absurd h.1 (not_lt.mpr hz))
  obtain ⟨h, hh⟩ : ∃ h : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm, h = χf - f₁ - f₂ :=
    ⟨_, rfl⟩
  have hEh : complexFibreLineEnergySectionEquiv _ _ _ _ h =
      complexFibreLineEnergySectionEquiv _ _ _ _ χf -
        complexFibreLineEnergySectionEquiv _ _ _ _ f₁ -
        complexFibreLineEnergySectionEquiv _ _ _ _ f₂ := by rw [hh, map_sub, map_sub]
  have hcoef : ∀ z : ℂ, D.ρ₁ ≤ ‖z‖ → ‖z‖ ≤ D.ρ₂ →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h)
        D.C.j z =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j z := fun z h1 h2 => by
    rw [hEh, coeff_sub', coeff_sub', hcχ, (hζ1 z h1 h2).eq_of_nhds, (f₁z z h1).1, (f₂z z h2).1]
    simp
  have hdbar : ∀ z ∈ closedAnnRegion D.ρ₁ D.ρ₂,
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h)
        D.C.j z =
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        D.C.j z := fun z hz => by
    have hzt := tw_closedAnnRegion_subset D.C h₁ h₁₂ h₂ hz
    rw [hEh, dbarCoeff_sub', dbarCoeff_sub', hEχ,
      dbarCoeff_cutSec_self _ _ _ ζD hzt (by rw [hζD]; exact hζ1 z hz.1 hz.2), (f₁z z hz.1).2,
      (f₂z z hz.2).2, sub_zero, sub_zero]
  have hsupp : ∀ i z, z ∉ regionPull 𝔛 D.C.j (openAnnRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h)
        i z = 0 := by
    intro i z hz
    have a := cutSec_supp _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.C.j ζD
      (by rw [hζD]; exact hζt) i z hz
    have b := hf₁s i z fun hm => hz (regionPull_mono
      (show openAnnRegion r₁ D.ρ₁ ⊆ openAnnRegion r₁ r₂ from
        fun w hw => ⟨hw.1, hw.2.trans (h₁₂.trans k₂₂)⟩) i hm)
    have c := hf₂s i z fun hm => hz (regionPull_mono
      (show openAnnRegion D.ρ₂ r₂ ⊆ openAnnRegion r₁ r₂ from
        fun w hw => ⟨(k₁₁.trans h₁₂).trans hw.1, hw.2⟩) i hm)
    rw [hEh, coeff_sub', coeff_sub', dbarCoeff_sub', dbarCoeff_sub', hEχ, a.1, a.2, b.1, b.2,
      c.1, c.2]
    simp
  refine ⟨f - h, fun z hz => ?_, ?_⟩
  · rw [map_sub, coeff_sub', dbarCoeff_sub', hcoef z hz.1 hz.2, hdbar z hz, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  have hgf : f - h - f = -h := by abel
  rw [← map_sub, ← map_sub, hgf, map_neg, map_neg, norm_neg]
  have hρ₁c : ∀ θ, ‖cyl (Real.log D.ρ₁) θ‖ = D.ρ₁ := fun θ => by
    rw [norm_cyl, Real.exp_log hρ₁0]
  have hρ₂c : ∀ θ, ‖cyl (Real.log D.ρ₂) θ‖ = D.ρ₂ := fun θ => by
    rw [norm_cyl, Real.exp_log hρ₂0]
  have hr₁c : ∀ θ, ‖cyl (Real.log r₁) θ‖ = r₁ := fun θ => by rw [norm_cyl, Real.exp_log hr₁0]
  have hr₂c : ∀ θ, ‖cyl (Real.log r₂) θ‖ = r₂ := fun θ => by rw [norm_cyl, Real.exp_log hr₂0]
  have hγ₁ := D.norm_γVa_collar₁_le Pt k₁ k₁₁ χf f
    (fun θ => by rw [hcχ, hζ0 _ (Or.inl (hr₁c θ).le)]; simp)
    (fun θ => by
      rw [hcχ, (hζ1 _ (hρ₁c θ).ge ((hρ₁c θ).le.trans h₁₂.le)).eq_of_nhds]; simp)
  have hγ₂ := D.norm_γVa_collar₂_le Pt k₂₂ k₂ χf f
    (fun θ => by rw [hcχ, hζ0 _ (Or.inr (hr₂c θ).ge)]; simp)
    (fun θ => by
      rw [hcχ, (hζ1 _ (h₁₂.le.trans (hρ₂c θ).ge) (hρ₂c θ).le).eq_of_nhds]; simp)
  have hY₁ : twRestr D.C Pt k₁ k₁₁ (h₁₂.trans h₂) (gReal Pt h) =
      twRestr D.C Pt k₁ k₁₁ (h₁₂.trans h₂) (gReal Pt χf) -
        twRestr D.C Pt k₁ k₁₁ (h₁₂.trans h₂) (gReal Pt f₁) := by
    rw [hh, map_sub, map_sub, map_sub, map_sub,
      twRestr_graph_eq_zero_of D.C Pt k₁ k₁₁ (h₁₂.trans h₂) hr₁0 h₁₂ f₂
        (fun z _ hz => (f₂z z hz.le).1), sub_zero]
  have hY₂ : twRestr D.C Pt (h₁.trans h₁₂) k₂₂ k₂ (gReal Pt h) =
      twRestr D.C Pt (h₁.trans h₁₂) k₂₂ k₂ (gReal Pt χf) -
        twRestr D.C Pt (h₁.trans h₁₂) k₂₂ k₂ (gReal Pt f₂) := by
    rw [hh, map_sub, map_sub, map_sub, map_sub,
      twRestr_graph_eq_zero_of D.C Pt (h₁.trans h₁₂) k₂₂ k₂ h₁₂ k₂ f₁
        (fun z hz _ => (f₁z z hz.le).1), sub_zero]
  have hn₁ : ‖twRestr D.C Pt k₁ k₁₁ (h₁₂.trans h₂) (gReal Pt h)‖ ≤
      K₁ * ‖(D.form Pt).γ (gReal Pt f)‖ + ε / 2 := by
    rw [hY₁]
    exact hf₁n.trans (add_le_add (mul_le_mul_of_nonneg_left hγ₁ hK₁.le) le_rfl)
  have hn₂ : ‖twRestr D.C Pt (h₁.trans h₁₂) k₂₂ k₂ (gReal Pt h)‖ ≤
      K₂ * ‖(D.form Pt).γ (gReal Pt f)‖ + ε / 2 := by
    rw [hY₂]
    exact hf₂n.trans (add_le_add (mul_le_mul_of_nonneg_left hγ₂ hK₂.le) le_rfl)
  have hγh : (D.form Pt).γ (gReal Pt h) = (D.form Pt).γ (gReal Pt f) :=
    D.form_γ_graph_eq_of Pt h f
      (fun θ => hcoef _ (hρ₁c θ).ge ((hρ₁c θ).le.trans h₁₂.le))
      (fun θ => hcoef _ (h₁₂.le.trans (hρ₂c θ).ge) (hρ₂c θ).le)
  have hen := D.norm_sq_ρo_collars Pt k₁ k₁₁ k₂₂ k₂ h hsupp
  rw [hγh] at hen
  refine (real_bound_of_split hen
    (norm_sq_Va τ₀ (Real.log (D.ρ₁ / r₁)) (twRestr D.C Pt k₁ k₁₁ (h₁₂.trans h₂) (gReal Pt h)))
    (norm_sq_Va τ₀ (Real.log (r₂ / D.ρ₂)) (twRestr D.C Pt (h₁.trans h₁₂) k₂₂ k₂ (gReal Pt h)))
    (norm_nonneg _) hn₁ (norm_nonneg _) hn₂ (norm_nonneg _) (norm_nonneg _)).trans (le_of_eq ?_)
  ring

theorem hDa (w : Va τ₀ (Real.log (D.ρ₂ / D.ρ₁))) (hw : D.ann.γ w = 0) :
    w ∈ closure (D.ρa Pt '' {u | D.ρo Pt u = 0}) := by
  refine closure_mono ?_ (tw_hDa D.C Pt D.h₁ D.h₁₂ D.h₂ (D.h₂.le.trans D.hi_le) w hw)
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨gReal Pt f, D.ρo_eq_zero_of_supp Pt f hf, rfl⟩

set_option maxHeartbeats 1000000 in
theorem hDo (w) (hw : (D.outside Pt).γ w = 0) :
    w ∈ closure (D.ρo Pt '' {u | D.ρa Pt u = 0}) := by
  obtain ⟨K, hK, hMod⟩ := D.tw_hMod Pt
  have h := outside_density_of_mod (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt)
    (gReal Pt) (gReal_denseRange Pt) _ hK hMod w hw
  refine closure_mono ?_ h
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨gReal Pt g, D.ρa_eq_zero_of_vanish Pt g hg, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The splitting of the two-circle form** into the outside piece and the flat annulus of
twist `τ₀`, unconditionally. -/
def kerSplitting :
    KerClosedSplitting (KerClosedForm.ofClosedForm (D.form Pt)) (D.outside Pt) D.ann :=
  have qs := outRestr_q_split (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt)
  have ms := outRestr_ι_split (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt)
  KerClosedSplitting.ofClosedForm (D.ρo Pt) (D.ρa Pt)
    (outRestr_γ (D.form Pt) D.ann (D.ρa Pt) (D.ρa_q_le Pt) (D.ρa_m_le Pt)) (D.γa Pt) qs ms
    (glue_out_of_dense (Fo := D.outside Pt) (Fa := D.ann) qs ms (D.hDo Pt))
    (glue_ann_of_dense (Fo := D.outside Pt) (Fa := D.ann) qs ms (D.hDa Pt))

end TwAnnCut


end ArithCoh.Jorgenson.JoLu.ScalarCut
