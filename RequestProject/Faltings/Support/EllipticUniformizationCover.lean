module

public import RequestProject.Theta.Surface.AbelJacobiCurvature
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-!
# Genus-one uniformization from a rank-one chain marking (general compact surface)

Let `M` be a compact Hausdorff connected surface with a finite holomorphic atlas `S`, and
`m : NondegChainMarking S (Fin 1)` a non-degenerate chain marking of rank one (genus one).
Write `τ = Ω₀₀` for the period matrix entry (`Im τ > 0`, Riemann bilinear relations),
`ω` for the A-normalised holomorphic form (`∫_a ω = 1`, `∫_b ω = τ`), and
`π : ℂ → Jac Ω`, `z ↦ [z]`. Assume that `ω` has **no zero** in any chart.

* `ellipticUnif_isLocalHomeomorph`: the Abel–Jacobi map `AJ : M → Jac Ω` is a local
  homeomorphism (on a chart disc `AJ ∘ φᵢ⁻¹ = π ∘ G` with `G′ = ωᵢ ≠ 0`);
* `ellipticUnif_isCoveringMap`: hence a covering map (`M` compact);
* `ellipticUnifCoord`: the lift `coord : ℂ → M` of `π` through `AJ` with `coord 0 = p₀`;
* `ellipticUnifCoord_chain`: `coord (w + ∫_C ω) = C.finish` whenever `coord w = C.start`;
* `ellipticUnifCoord_add_one`, `ellipticUnifCoord_add_tau`: the marking loops `a₀, b₀` force the
  deck transformations `z ↦ z + 1`, `z ↦ z + τ` to be trivial (degree one);
* `ellipticUnifCoord_surjective`, `ellipticUnifCoord_eq_iff`;
* `ellipticUnifCoord_chart_hasDerivAt`: in every chart, `φᵢ ∘ coord` is complex differentiable
  near `u` with derivative `ωᵢ(φᵢ(coord u))⁻¹`; `ellipticUnifCoord_chart_analyticAt`.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Theta

namespace ArithCoh.Faltings.Support

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable (m : NondegChainMarking S (Fin 1))

/-! ### The lattice `⟨1, τ⟩` and the projection `π` -/

/-- The period `τ = Ω₀₀`. -/
def ellipticUnifTau : ℂ := m.periodMatrix 0 0

/-- The projection `π : ℂ → Jac Ω`, `z ↦ [z]`. -/
def ellipticUnifProj (z : ℂ) : Jac m.periodMatrix := Jac.mk m.periodMatrix (fun _ => z)

theorem ellipticUnifProj_add (z w : ℂ) :
    ellipticUnifProj m (z + w) = ellipticUnifProj m z + ellipticUnifProj m w := by
  unfold ellipticUnifProj
  rw [← map_add]
  rfl

theorem ellipticUnifProj_zero : ellipticUnifProj m 0 = 0 := by
  unfold ellipticUnifProj
  have : (fun _ : Fin 1 => (0 : ℂ)) = 0 := rfl
  rw [this, map_zero]

theorem ellipticUnifProj_eq_iff (z w : ℂ) :
    ellipticUnifProj m z = ellipticUnifProj m w ↔
      ∃ j k : ℤ, z - w = j + k * ellipticUnifTau m := by
  rw [ellipticUnifProj, ellipticUnifProj, Jac.mk_eq_mk_iff, mem_periodLattice_iff]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a 0, b 0, ?_⟩
    have := congrFun h 0
    simpa [intVec, mulVec, dotProduct, ellipticUnifTau, mul_comm] using this
  · rintro ⟨j, k, h⟩
    refine ⟨fun _ => j, fun _ => k, funext fun i => ?_⟩
    fin_cases i
    simpa [intVec, mulVec, dotProduct, ellipticUnifTau, mul_comm] using h

section Compact

variable [CompactSpace M] [T2Space M]

/-- The A-normalised holomorphic form `ω` (`∫_a ω = 1`, `∫_b ω = τ`). -/
def ellipticUnifForm : holForms S := m.normalizedBasis 0

theorem ellipticUnif_fact : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩

/-- `Im τ > 0`. -/
theorem ellipticUnifTau_im_pos : 0 < (ellipticUnifTau m).im := by
  have h := m.isSiegel.2
  have hx : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have hpos := h.dotProduct_mulVec_pos hx
  simpa [dotProduct, mulVec, ellipticUnifTau] using hpos

theorem ellipticUnifProj_isCoveringMap : IsCoveringMap (ellipticUnifProj m) := by
  haveI := ellipticUnif_fact m
  have h := (Jac.isCoveringMap_mk m.periodMatrix).comp_homeomorph
    (Homeomorph.funUnique (Fin 1) ℂ).symm
  convert h using 1

theorem ellipticUnifProj_continuous : Continuous (ellipticUnifProj m) :=
  (ellipticUnifProj_isCoveringMap m).continuous

variable [PreconnectedSpace M]

/-- `AJ(C.finish) = AJ(C.start) + π(∫_C ω)` for every chain. -/
theorem ellipticUnif_abelJacobi_chain (p₀ : M) {n : ℕ} (C : ChartChain S n) :
    m.abelJacobi p₀ C.finish = m.abelJacobi p₀ C.start +
      ellipticUnifProj m (chartChainIntegral S C (ellipticUnifForm m)) := by
  have h1 := m.abelJacobi_change_base p₀ C.start C.finish
  have h2 := m.abelJacobi_eq C.start C rfl
  rw [h2] at h1
  have hv : abelJacobiVec m.normalizedBasis C =
      fun _ => chartChainIntegral S C (ellipticUnifForm m) := by
    funext j
    fin_cases j
    rfl
  rw [hv] at h1
  rw [ellipticUnifProj, h1]
  abel

/-- On a chart disc `AJ ∘ φᵢ⁻¹ = π ∘ G` with `G′ = ωᵢ`. -/
theorem ellipticUnif_chart_lift (p₀ : M) (i : S.ι) {p : M} (hp : p ∈ (S.chart i).source)
    {r : ℝ} (hball : Metric.ball (S.chart i p) r ⊆ (S.chart i).target) :
    ∃ G : ℂ → ℂ, (∀ z ∈ Metric.ball (S.chart i p) r,
      HasDerivAt G ((ellipticUnifForm m).1 i z) z) ∧
      ∀ z ∈ Metric.ball (S.chart i p) r,
        m.abelJacobi p₀ ((S.chart i).symm z) = ellipticUnifProj m (G z) := by
  obtain ⟨F, hF, hFeq⟩ := m.abelJacobi_chart_lift p₀ i hp hball
  refine ⟨fun z => F z 0, fun z hz => hasDerivAt_pi.1 (hF z hz) 0, fun z hz => ?_⟩
  rw [hFeq z hz, ellipticUnifProj]
  congr 1
  funext j
  fin_cases j
  rfl

/-- The non-vanishing hypothesis on the normalised form. -/
def EllipticUnifFormNonvanishing : Prop :=
  ∀ i z, z ∈ (S.chart i).target → (ellipticUnifForm m).1 i z ≠ 0

variable {m}

/-- **`AJ` is a local homeomorphism** when `ω` has no zeros. -/
theorem ellipticUnif_isLocalHomeomorph (hω : EllipticUnifFormNonvanishing m) (p₀ : M) :
    IsLocalHomeomorph (m.abelJacobi p₀) := by
  haveI := ellipticUnif_fact m
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨i, hp⟩ := S.cover p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _
    ((S.chart i).map_source hp)
  obtain ⟨G, hG, hGeq⟩ := ellipticUnif_chart_lift m p₀ i hp hball
  have hy₀ : S.chart i p ∈ Metric.ball (S.chart i p) r := Metric.mem_ball_self hr
  have hGd : DifferentiableOn ℂ G (Metric.ball (S.chart i p) r) := fun z hz =>
    (hG z hz).differentiableAt.differentiableWithinAt
  have hGa : AnalyticAt ℂ G (S.chart i p) :=
    hGd.analyticAt (Metric.isOpen_ball.mem_nhds hy₀)
  have hGs : HasStrictDerivAt G ((ellipticUnifForm m).1 i (S.chart i p)) (S.chart i p) := by
    have := hGa.hasStrictDerivAt
    rwa [(hG _ hy₀).deriv] at this
  have hne := hω i _ (hball hy₀)
  have hGf := hGs.hasStrictFDerivAt_equiv hne
  set eG := hGf.toOpenPartialHomeomorph G
  have heGc : (eG : ℂ → ℂ) = G := hGf.toOpenPartialHomeomorph_coe
  have heGs : S.chart i p ∈ eG.source := hGf.mem_toOpenPartialHomeomorph_source
  obtain ⟨eπ, heπ, heπeq⟩ := (ellipticUnifProj_isCoveringMap m).isLocalHomeomorph (G (S.chart i p))
  refine ⟨((S.chart i).trans (eG.restrOpen (Metric.ball (S.chart i p) r) Metric.isOpen_ball)).trans eπ,
    ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    refine ⟨⟨hp, heGs, hy₀⟩, ?_⟩
    change eG (S.chart i p) ∈ eπ.source
    rw [heGc]
    exact heπ
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      mem_inter_iff, mem_preimage] at hx
    obtain ⟨⟨hxs, -, hxb⟩, -⟩ := hx
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    change m.abelJacobi p₀ x = eπ (eG (S.chart i x))
    rw [heGc, ← heπeq, ← hGeq _ hxb, (S.chart i).left_inv hxs]

/-- **`AJ` is a covering map** (compact source). -/
theorem ellipticUnif_isCoveringMap (hω : EllipticUnifFormNonvanishing m) (p₀ : M) :
    IsCoveringMap (m.abelJacobi p₀) := by
  haveI := ellipticUnif_fact m
  have hl := ellipticUnif_isLocalHomeomorph hω p₀
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact IsCoveringMapOn.of_openPartialHomeomorph hl.continuous fun e _ =>
    (hl e).imp fun _ h => ⟨h.1, h.2.symm⟩

theorem ellipticUnif_lift_exists (hω : EllipticUnifFormNonvanishing m) (p₀ : M) :
    ∃ F : C(ℂ, M), F 0 = p₀ ∧ m.abelJacobi p₀ ∘ F = ellipticUnifProj m :=
  ((ellipticUnif_isCoveringMap hω p₀).existsUnique_continuousMap_lifts
    ⟨ellipticUnifProj m, ellipticUnifProj_continuous m⟩ 0 p₀
    (by simp [m.abelJacobi_self, ellipticUnifProj_zero])).exists

/-- **The uniformizing coordinate** `coord : ℂ → M`, the lift of `π` through `AJ`. -/
def ellipticUnifCoord (hω : EllipticUnifFormNonvanishing m) (p₀ : M) : ℂ → M :=
  (ellipticUnif_lift_exists hω p₀).choose

variable (hω : EllipticUnifFormNonvanishing m) (p₀ : M)

theorem ellipticUnifCoord_continuous : Continuous (ellipticUnifCoord hω p₀) :=
  (ellipticUnif_lift_exists hω p₀).choose.continuous

theorem ellipticUnifCoord_zero : ellipticUnifCoord hω p₀ 0 = p₀ :=
  (ellipticUnif_lift_exists hω p₀).choose_spec.1

theorem ellipticUnifCoord_lifts (z : ℂ) :
    m.abelJacobi p₀ (ellipticUnifCoord hω p₀ z) = ellipticUnifProj m z :=
  congrFun (ellipticUnif_lift_exists hω p₀).choose_spec.2 z

/-! ### Following chains -/

/-- The single-segment chain `s ↦ c(t s)`. -/
def ellipticUnifSegChain (i : S.ι) (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c)
    (hmem : MapsTo c (uIcc (0 : ℝ) 1) (S.chart i).target) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ChartChain S 0 where
  index _ := i
  curve _ := fun s => c (t * s)
  smooth _ := hc.comp (contDiff_const.mul contDiff_id)
  mem _ := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    apply hmem
    rw [uIcc_of_le zero_le_one]
    exact ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
  join k := k.elim0

/-- **Following one chart segment.** -/
theorem ellipticUnifCoord_segment {i : S.ι} {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c)
    (hmem : MapsTo c (uIcc (0 : ℝ) 1) (S.chart i).target) {w : ℂ}
    (hw : ellipticUnifCoord hω p₀ w = (S.chart i).symm (c 0)) :
    ellipticUnifCoord hω p₀ (w + period (holFormToDifferential S (ellipticUnifForm m)) i c) =
      (S.chart i).symm (c 1) := by
  set ω := ellipticUnifForm m
  set g : ℝ → ℂ := fun u => deriv c u • ω.1 i (c u)
  have hg : ContinuousOn g (uIcc (0 : ℝ) 1) := by
    have h1 : Continuous (deriv c) := hc.continuous_deriv le_rfl
    have h2 : ContinuousOn (fun u => ω.1 i (c u)) (uIcc (0 : ℝ) 1) :=
      (ω.2.1 i).continuousOn.comp hc.continuous.continuousOn hmem
    exact h1.continuousOn.smul h2
  set Γ : ℝ → ℂ := fun t => w + ∫ u in (0 : ℝ)..t, g u
  have hΓ : ContinuousOn Γ (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (hg.integrableOn_uIcc (μ := MeasureTheory.volume))
    rw [uIcc_of_le zero_le_one] at this
    exact continuousOn_const.add this
  -- the chain integral along `s ↦ c(t s)`
  have hint : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      chartChainIntegral S (ellipticUnifSegChain i c hc hmem t ht) ω =
        ∫ u in (0 : ℝ)..t, g u := by
    intro t ht
    change ∑ k : Fin 1, period (holFormToDifferential S ω) i (fun s => c (t * s)) = _
    rw [Fin.sum_univ_one, period]
    simp only [coefficient_holFormToDifferential]
    have : ∀ s, deriv (fun s => c (t * s)) s • ω.1 i (c (t * s)) = t • g (t * s) := by
      intro s
      rw [deriv_comp_mul_left, smul_assoc]
    simp_rw [this]
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
      mul_one]
  have hAJ : EqOn (m.abelJacobi p₀ ∘ (ellipticUnifCoord hω p₀ ∘ Γ))
      (m.abelJacobi p₀ ∘ fun t => (S.chart i).symm (c t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h := ellipticUnif_abelJacobi_chain m p₀ (ellipticUnifSegChain i c hc hmem t ht)
    have hs : (ellipticUnifSegChain i c hc hmem t ht).start = (S.chart i).symm (c 0) := by
      simp [ChartChain.start, ellipticUnifSegChain]
    have hf : (ellipticUnifSegChain i c hc hmem t ht).finish = (S.chart i).symm (c t) := by
      simp [ChartChain.finish, ellipticUnifSegChain]
    rw [hs, hf, hint t ht, ← hw, ellipticUnifCoord_lifts, ← ellipticUnifProj_add] at h
    simp only [Function.comp_apply, ellipticUnifCoord_lifts]
    exact h.symm
  have hc2 : ContinuousOn (fun t => (S.chart i).symm (c t)) (Icc (0 : ℝ) 1) := by
    refine (S.chart i).continuousOn_symm.comp hc.continuous.continuousOn ?_
    rw [← uIcc_of_le zero_le_one]
    exact hmem
  have heq := (ellipticUnif_isCoveringMap hω p₀).eqOn_of_comp_eqOn isPreconnected_Icc
    ((ellipticUnifCoord_continuous hω p₀).comp_continuousOn hΓ) hc2 hAJ
    (a := 0) ⟨le_rfl, zero_le_one⟩ (by simp [Γ, hw])
  have h1 := heq ⟨zero_le_one, le_rfl⟩
  simp only [Function.comp_apply, Γ] at h1
  rw [← h1]
  rfl

/-- **Following a chain**: `coord (w + ∫_C ω) = C.finish` when `coord w = C.start`. -/
theorem ellipticUnifCoord_chain : ∀ {n : ℕ} (C : ChartChain S n) {w : ℂ},
    ellipticUnifCoord hω p₀ w = C.start →
      ellipticUnifCoord hω p₀ (w + chartChainIntegral S C (ellipticUnifForm m)) = C.finish
  | 0, C, w, hw => by
    have h := ellipticUnifCoord_segment hω p₀ (C.smooth 0) (C.mem 0) (w := w) hw
    change ellipticUnifCoord hω p₀ (w + ∑ k : Fin 1, period _ (C.index k) (C.curve k)) = _
    rw [Fin.sum_univ_one]
    exact h
  | n + 1, C, w, hw => by
    have ih := ellipticUnifCoord_chain (truncChain C) (w := w) hw
    have hfin : (truncChain C).finish =
        (S.chart (C.index (Fin.last (n + 1)))).symm (C.curve (Fin.last (n + 1)) 0) := by
      have := C.join (Fin.last n)
      simp only [Fin.succ_last] at this
      change (S.chart (C.index (Fin.last n).castSucc)).symm
        (C.curve (Fin.last n).castSucc 1) = _
      exact this
    rw [hfin] at ih
    have h := ellipticUnifCoord_segment hω p₀ (C.smooth (Fin.last (n + 1)))
      (C.mem (Fin.last (n + 1))) ih
    change ellipticUnifCoord hω p₀ (w + C.integral (holFormToDifferential S _)) = _
    rw [truncChain_integral, ← add_assoc]
    exact h

/-! ### Degree one, surjectivity, kernel -/

theorem ellipticUnifCoord_surjective : Function.Surjective (ellipticUnifCoord hω p₀) := by
  intro x
  obtain ⟨n, C, hs, hf⟩ := exists_chartChain (S := S) p₀ x
  refine ⟨0 + chartChainIntegral S C (ellipticUnifForm m), ?_⟩
  rw [ellipticUnifCoord_chain hω p₀ C (by rw [ellipticUnifCoord_zero, hs]), hf]

/-- A lattice translate that fixes one point of `coord` fixes all of them. -/
theorem ellipticUnifCoord_periodic_of_fix {l₀ z₀ : ℂ}
    (hl₀ : ellipticUnifProj m l₀ = 0)
    (hz₀ : ellipticUnifCoord hω p₀ (z₀ + l₀) = ellipticUnifCoord hω p₀ z₀) (z : ℂ) :
    ellipticUnifCoord hω p₀ (z + l₀) = ellipticUnifCoord hω p₀ z := by
  have hc := ellipticUnifCoord_continuous hω p₀
  have h := (ellipticUnif_isCoveringMap hω p₀).eq_of_comp_eq
    (hc.comp (continuous_add_right l₀)) hc
    (funext fun v => by
      simp only [Function.comp_apply, ellipticUnifCoord_lifts, ellipticUnifProj_add, hl₀,
        add_zero]) z₀ hz₀
  exact congrFun h z

/-- The deck transformation of a loop is trivial. -/
theorem ellipticUnifCoord_loop (γ : ChartLoop S) (z : ℂ) :
    ellipticUnifCoord hω p₀ (z + chainIntegral S γ (ellipticUnifForm m)) =
      ellipticUnifCoord hω p₀ z := by
  obtain ⟨z₀, hz₀⟩ := ellipticUnifCoord_surjective hω p₀ γ.chain.start
  have hfix := ellipticUnifCoord_chain hω p₀ γ.chain hz₀
  rw [γ.closed, ← hz₀] at hfix
  refine ellipticUnifCoord_periodic_of_fix hω p₀ ?_ hfix z
  have h1 := ellipticUnifCoord_lifts hω p₀ (z₀ + chartChainIntegral S γ.chain (ellipticUnifForm m))
  rw [hfix, ellipticUnifCoord_lifts, ellipticUnifProj_add] at h1
  have := congrArg (fun x => x - ellipticUnifProj m z₀) h1
  simpa using this.symm

omit [PreconnectedSpace M] in
theorem ellipticUnif_aPeriod : chainIntegral S (m.a 0) (ellipticUnifForm m) = 1 := by
  have := m.normalizedBasis_spec.1 0 0
  simpa [ChainMarking.A] using this

omit [PreconnectedSpace M] in
theorem ellipticUnif_bPeriod :
    chainIntegral S (m.b 0) (ellipticUnifForm m) = ellipticUnifTau m := by
  have := m.normalizedBasis_spec.2 0 0
  simp only [ChainMarking.B] at this
  exact this.symm

theorem ellipticUnifCoord_add_one (z : ℂ) :
    ellipticUnifCoord hω p₀ (z + 1) = ellipticUnifCoord hω p₀ z := by
  have := ellipticUnifCoord_loop hω p₀ (m.a 0) z
  rwa [ellipticUnif_aPeriod] at this

theorem ellipticUnifCoord_add_tau (z : ℂ) :
    ellipticUnifCoord hω p₀ (z + ellipticUnifTau m) = ellipticUnifCoord hω p₀ z := by
  have := ellipticUnifCoord_loop hω p₀ (m.b 0) z
  rwa [ellipticUnif_bPeriod] at this

theorem ellipticUnifCoord_add_lattice (z : ℂ) (j k : ℤ) :
    ellipticUnifCoord hω p₀ (z + (j + k * ellipticUnifTau m)) = ellipticUnifCoord hω p₀ z := by
  have h1 : Function.Periodic (ellipticUnifCoord hω p₀) 1 := ellipticUnifCoord_add_one hω p₀
  have h2 : Function.Periodic (ellipticUnifCoord hω p₀) (ellipticUnifTau m) :=
    ellipticUnifCoord_add_tau hω p₀
  have hj := h1.int_mul j
  have hk := h2.int_mul k
  rw [mul_one] at hj
  rw [← add_assoc, hk, hj]

theorem ellipticUnifCoord_eq_iff (z w : ℂ) :
    ellipticUnifCoord hω p₀ z = ellipticUnifCoord hω p₀ w ↔
      ∃ j k : ℤ, z - w = j + k * ellipticUnifTau m := by
  constructor
  · intro h
    rw [← ellipticUnifProj_eq_iff, ← ellipticUnifCoord_lifts hω p₀, h,
      ellipticUnifCoord_lifts]
  · rintro ⟨j, k, h⟩
    rw [show z = w + (j + k * ellipticUnifTau m) by rw [← h]; ring,
      ellipticUnifCoord_add_lattice]

/-! ### Holomorphy in the charts -/

/-- **`φᵢ ∘ coord` is holomorphic near `u`, with derivative `1/ωᵢ`.** -/
theorem ellipticUnifCoord_chart_hasDerivAt (i : S.ι) {u : ℂ}
    (hu : ellipticUnifCoord hω p₀ u ∈ (S.chart i).source) :
    ∀ᶠ v in 𝓝 u, ellipticUnifCoord hω p₀ v ∈ (S.chart i).source ∧
      HasDerivAt (fun v => S.chart i (ellipticUnifCoord hω p₀ v))
        ((ellipticUnifForm m).1 i (S.chart i (ellipticUnifCoord hω p₀ v)))⁻¹ v := by
  set coord := ellipticUnifCoord hω p₀
  set p := coord u
  set ψ : ℂ → ℂ := fun v => S.chart i (coord v)
  have hcont := ellipticUnifCoord_continuous hω p₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _
    ((S.chart i).map_source hu)
  obtain ⟨G, hG, hGeq⟩ := ellipticUnif_chart_lift m p₀ i hu hball
  -- an open preconnected neighbourhood `V` of `u` mapped into the disc
  have hopen : IsOpen (coord ⁻¹' ((S.chart i).source ∩ (S.chart i) ⁻¹'
      Metric.ball (S.chart i p) r)) :=
    ((S.chart i).isOpen_inter_preimage Metric.isOpen_ball).preimage hcont
  have humem : u ∈ coord ⁻¹' ((S.chart i).source ∩ (S.chart i) ⁻¹'
      Metric.ball (S.chart i p) r) := ⟨hu, Metric.mem_ball_self hr⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hopen u humem
  set V := Metric.ball u δ
  set c := G (S.chart i p) - u
  have hcp : ellipticUnifProj m c = 0 := by
    have h1 := hGeq _ (Metric.mem_ball_self hr)
    rw [(S.chart i).left_inv hu, show m.abelJacobi p₀ p = ellipticUnifProj m u from
      ellipticUnifCoord_lifts hω p₀ u] at h1
    have : ellipticUnifProj m (G (S.chart i p)) = ellipticUnifProj m (u + c) := by
      simp [c]
    rw [this, ellipticUnifProj_add] at h1
    have := congrArg (fun x => x - ellipticUnifProj m u) h1
    simpa using this.symm
  -- `G ∘ ψ = · + c` on `V`
  have hGψ : EqOn (fun v => G (ψ v)) (fun v => v + c) V := by
    have hV1 : ContinuousOn (fun v => G (ψ v)) V := by
      intro v hv
      have hvV := hδV hv
      have hψc : ContinuousAt ψ v :=
        ((S.chart i).continuousAt hvV.1).comp hcont.continuousAt
      exact (ContinuousAt.comp (f := ψ) (hG _ hvV.2).continuousAt hψc).continuousWithinAt
    refine (ellipticUnifProj_isCoveringMap m).eqOn_of_comp_eqOn
      (convex_ball u δ).isPreconnected hV1 (by fun_prop) ?_ (a := u)
      (Metric.mem_ball_self hδ) (by simp [c, ψ, p])
    intro v hv
    have hvV := hδV hv
    simp only [Function.comp_apply]
    rw [← hGeq _ hvV.2, (S.chart i).left_inv hvV.1, ellipticUnifProj_add, hcp, add_zero]
    exact ellipticUnifCoord_lifts hω p₀ v
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ : u ∈ V)] with v hv
  have hvV := hδV hv
  refine ⟨hvV.1, ?_⟩
  have hψc : ContinuousAt ψ v := ((S.chart i).continuousAt hvV.1).comp hcont.continuousAt
  have hd : HasDerivAt (fun y => G y - c) ((ellipticUnifForm m).1 i (ψ v)) (ψ v) :=
    (hG _ hvV.2).sub_const c
  refine HasDerivAt.of_local_left_inverse hψc hd (hω i _ (hball hvV.2)) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
  have := hGψ hy
  simp only at this
  rw [this]
  ring

theorem ellipticUnifCoord_chart_analyticAt (i : S.ι) {u : ℂ}
    (hu : ellipticUnifCoord hω p₀ u ∈ (S.chart i).source) :
    AnalyticAt ℂ (fun v => S.chart i (ellipticUnifCoord hω p₀ v)) u := by
  have h := ellipticUnifCoord_chart_hasDerivAt hω p₀ i hu
  obtain ⟨V, hV, hVo, huV⟩ := mem_nhds_iff.1 h
  have hd : DifferentiableOn ℂ (fun v => S.chart i (ellipticUnifCoord hω p₀ v)) V :=
    fun v hv => (hV hv).2.differentiableAt.differentiableWithinAt
  exact hd.analyticAt (hVo.mem_nhds huV)

theorem ellipticUnifCoord_chart_deriv (i : S.ι) {u : ℂ}
    (hu : ellipticUnifCoord hω p₀ u ∈ (S.chart i).source) :
    deriv (fun v => S.chart i (ellipticUnifCoord hω p₀ v)) u =
      ((ellipticUnifForm m).1 i (S.chart i (ellipticUnifCoord hω p₀ u)))⁻¹ :=
  (ellipticUnifCoord_chart_hasDerivAt hω p₀ i hu).self_of_nhds.2.deriv

end Compact

end ArithCoh.Faltings.Support
