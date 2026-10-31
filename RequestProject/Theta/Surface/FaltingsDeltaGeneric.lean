module

public import RequestProject.Theta.Surface.FaltingsDeltaPStep

/-!
# D04 cut, the last step: Faltings' ratio is constant on good configurations

With the `Q`-step (`thetaGreen_Q_const`) and the `P`-step (`faltingsRatio_update`), it remains to
connect any two good configurations by moving one point at a time through good configurations:

* `holForm_chart_change`, `evalForm_eq_zero_iff`: vanishing of a form at a point does not depend on
  the chart;
* `holForm_exists_ne_zero` (identity theorem): a non-zero holomorphic form does not vanish on any
  non-empty open set, even after removing finitely many points;
* `goodConfig_nhds`: good configurations form an open set (product neighbourhoods);
* `goodConfig_update`: in a slice through a good configuration, a point is good as soon as it is
  new and the determinant does not vanish (the `θ ≢ 0` condition follows, via `ζ = λ · det`);
* `exists_goodConfig`: a good configuration exists.

Main result: **`NondegChainMarking.faltingsRatio_constant`**.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-! ### Charts and the identity theorem for forms -/

/-- The chart change of a holomorphic form at a point of two chart domains. -/
theorem holForm_chart_change (f : holForms S) (i j : S.ι) {y : M} (hi : y ∈ (S.chart i).source)
    (hj : y ∈ (S.chart j).source) :
    f.1 i (S.chart i y) = deriv (transition S.chart i j) (S.chart i y) * f.1 j (S.chart j y) ∧
      deriv (transition S.chart i j) (S.chart i y) ≠ 0 := by
  have hz : S.chart i y ∈ (transition S.chart i j).source := by
    refine ⟨(S.chart i).map_source hi, ?_⟩
    change (S.chart i).symm (S.chart i y) ∈ (S.chart j).source
    rw [(S.chart i).left_inv hi]; exact hj
  have hT : transition S.chart i j (S.chart i y) = S.chart j y := by
    change S.chart j ((S.chart i).symm (S.chart i y)) = _
    rw [(S.chart i).left_inv hi]
  refine ⟨?_, transition_deriv_ne_zero S.chart S.holo i j hz⟩
  have := f.2.2.2 i j _ hz
  rw [hT] at this
  rw [this, canonicalCocycle_coeff_of_mem (S := S) hz]

theorem evalForm_eq_zero_iff (f : holForms S) (i : S.ι) {y : M} (hi : y ∈ (S.chart i).source) :
    evalForm (S := S) y f = 0 ↔ f.1 i (S.chart i y) = 0 := by
  obtain ⟨he, hne⟩ := holForm_chart_change f i (atlasChartIdx S y) hi (mem_atlasChartIdx S y)
  change f.1 (atlasChartIdx S y) _ = 0 ↔ _
  rw [he, mul_eq_zero, or_iff_right hne]

/-- A form vanishing near one point of a chart domain vanishes near that point in every chart. -/
theorem holForm_eventually_zero_transfer (f : holForms S) (i j : S.ι) {y : M}
    (hi : y ∈ (S.chart i).source) (hj : y ∈ (S.chart j).source)
    (h0 : f.1 i =ᶠ[𝓝 (S.chart i y)] 0) : f.1 j =ᶠ[𝓝 (S.chart j y)] 0 := by
  have hjt : S.chart j y ∈ (S.chart j).target := (S.chart j).map_source hj
  have hcy : (S.chart j).symm (S.chart j y) = y := (S.chart j).left_inv hj
  -- pull `h0` back along `z ↦ φ_i (φ_j⁻¹ z)`
  have hc : Tendsto (fun z => S.chart i ((S.chart j).symm z)) (𝓝 (S.chart j y))
      (𝓝 (S.chart i y)) := by
    have h1 : ContinuousAt (S.chart j).symm (S.chart j y) := (S.chart j).continuousAt_symm hjt
    have h2 : ContinuousAt (S.chart i) y := (S.chart i).continuousAt hi
    rw [ContinuousAt, hcy] at h1
    exact h2.tendsto.comp h1
  have hsrc : ∀ᶠ z in 𝓝 (S.chart j y), (S.chart j).symm z ∈ (S.chart i).source ∧
      z ∈ (S.chart j).target := by
    have h1 := (S.chart j).continuousAt_symm hjt
    rw [ContinuousAt, hcy] at h1
    exact (h1.eventually ((S.chart i).open_source.mem_nhds hi)).and
      ((S.chart j).open_target.mem_nhds hjt)
  filter_upwards [hc.eventually h0, hsrc] with z hz ⟨hzi, hzt⟩
  have hzj : (S.chart j).symm z ∈ (S.chart j).source := (S.chart j).map_target hzt
  obtain ⟨he, -⟩ := holForm_chart_change f i j hzi hzj
  rw [(S.chart j).right_inv hzt] at he
  change f.1 i _ = 0 at hz
  obtain ⟨he', hne'⟩ := holForm_chart_change f j i hzj hzi
  rw [(S.chart j).right_inv hzt] at he'
  change f.1 j z = 0
  rw [he', hz, mul_zero]

/-- **Identity theorem for holomorphic forms** on a connected surface: a form vanishing near one
point is zero. -/
theorem holForm_eq_zero_of_eventually [PreconnectedSpace M] (f : holForms S) (i : S.ι) {y : M}
    (hi : y ∈ (S.chart i).source) (h0 : f.1 i =ᶠ[𝓝 (S.chart i y)] 0) : f = 0 := by
  set Z := {p : M | f.1 (atlasChartIdx S p) =ᶠ[𝓝 (S.chart (atlasChartIdx S p) p)] 0}
  have hZy : y ∈ Z := holForm_eventually_zero_transfer f i _ hi (mem_atlasChartIdx S y) h0
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    set j := atlasChartIdx S p
    have hpj : p ∈ (S.chart j).source := mem_atlasChartIdx S p
    have hev : ∀ᶠ z in 𝓝 (S.chart j p), f.1 j =ᶠ[𝓝 z] 0 := hp.eventually_nhds
    have h1 : ∀ᶠ q in 𝓝 p, f.1 j =ᶠ[𝓝 (S.chart j q)] 0 :=
      ((S.chart j).continuousAt hpj).eventually hev
    filter_upwards [h1, (S.chart j).open_source.mem_nhds hpj] with q hq hqs
    exact holForm_eventually_zero_transfer f j _ hqs (mem_atlasChartIdx S q) hq
  have hZc : IsClosed Z := by
    refine isClosed_iff_clusterPt.2 fun p hp => ?_
    set j := atlasChartIdx S p
    have hpj : p ∈ (S.chart j).source := mem_atlasChartIdx S p
    have hpt : S.chart j p ∈ (S.chart j).target := (S.chart j).map_source hpj
    have ha : AnalyticAt ℂ (f.1 j) (S.chart j p) :=
      ((mem_lineSectionSpace_iff_analyticOnNhd _ _ _).1 f.2).1 j _ hpt
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      -- points of `Z` near `p` give zeros of `f_j` in the punctured neighbourhood
      have hcy : (S.chart j).symm (S.chart j p) = p := (S.chart j).left_inv hpj
      have hU : (S.chart j).source ∩ (S.chart j) ⁻¹' {z | z ≠ S.chart j p → f.1 j z ≠ 0} ∈
          𝓝 p := by
        refine Filter.inter_mem ((S.chart j).open_source.mem_nhds hpj) ?_
        exact (S.chart j).continuousAt hpj (eventually_nhdsWithin_iff.1 h)
      obtain ⟨q, ⟨hqs, hq⟩, hqZ⟩ := (clusterPt_principal_iff.1 hp) _ hU
      have hqZ' : f.1 j =ᶠ[𝓝 (S.chart j q)] 0 :=
        holForm_eventually_zero_transfer f _ j (mem_atlasChartIdx S q) hqs hqZ
      by_cases hqp : S.chart j q = S.chart j p
      · rw [hqp] at hqZ'
        have h3 : ∀ᶠ z in 𝓝[≠] (S.chart j p), f.1 j z = 0 := nhdsWithin_le_nhds hqZ'
        obtain ⟨z, hz1, hz2⟩ := (h3.and h).exists
        exact hz2 hz1
      · exact hq hqp hqZ'.self_of_nhds
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨y, hZy⟩
  -- every coefficient vanishes
  apply Subtype.ext
  funext j z
  by_cases hz : z ∈ (S.chart j).target
  · have hp : (S.chart j).symm z ∈ Z := hZ ▸ mem_univ _
    have hpj : (S.chart j).symm z ∈ (S.chart j).source := (S.chart j).map_target hz
    have := holForm_eventually_zero_transfer f _ j (mem_atlasChartIdx S _) hpj hp
    rw [(S.chart j).right_inv hz] at this
    exact this.self_of_nhds
  · exact f.2.2.1 j z hz

/-- **A non-zero form does not vanish identically on a non-empty open set**, even after removing
finitely many points. -/
theorem holForm_exists_ne_zero [PreconnectedSpace M] {f : holForms S} (hf : f ≠ 0) {U : Set M}
    (hU : IsOpen U) (hUne : U.Nonempty) (T : Finset M) :
    ∃ y ∈ U, y ∉ T ∧ evalForm (S := S) y f ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨p, hpU⟩ := hUne
  set i := atlasChartIdx S p
  have hpi : p ∈ (S.chart i).source := mem_atlasChartIdx S p
  set z₀ := S.chart i p
  have hz₀ : z₀ ∈ (S.chart i).target := (S.chart i).map_source hpi
  have hcp : (S.chart i).symm z₀ = p := (S.chart i).left_inv hpi
  have hV : ∀ᶠ z in 𝓝 z₀, z ∈ (S.chart i).target ∧ (S.chart i).symm z ∈ U := by
    have h1 := (S.chart i).continuousAt_symm hz₀
    rw [ContinuousAt, hcp] at h1
    exact Filter.Eventually.and ((S.chart i).open_target.mem_nhds hz₀)
      (h1.eventually (hU.mem_nhds hpU))
  have hT : ∀ᶠ z in 𝓝[≠] z₀, z ∉ T.image (S.chart i) := by
    have : ∀ a ∈ T.image (S.chart i), ∀ᶠ z in 𝓝[≠] z₀, z ≠ a := by
      intro a _
      by_cases ha : a = z₀
      · subst ha; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm ha))
    filter_upwards [(Filter.eventually_all_finset _).2 this] with z hz hzT
    exact hz z hzT rfl
  have hzero : ∀ᶠ z in 𝓝[≠] z₀, f.1 i z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hV, hT] with z ⟨hzt, hzU⟩ hzT
    have hzs : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hzt
    have hnT : (S.chart i).symm z ∉ T := by
      intro hm; apply hzT
      exact Finset.mem_image.2 ⟨_, hm, (S.chart i).right_inv hzt⟩
    have := (evalForm_eq_zero_iff f i hzs).1 (hcon _ hzU hnT)
    rwa [(S.chart i).right_inv hzt] at this
  have ha : AnalyticAt ℂ (f.1 i) z₀ :=
    ((mem_lineSectionSpace_iff_analyticOnNhd _ _ _).1 f.2).1 i _ hz₀
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hf (holForm_eq_zero_of_eventually f i hpi h)
  · obtain ⟨z, hz1, hz2⟩ := (hzero.and h).exists
    exact hz2 hz1

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- The Abel–Jacobi map of a non-degenerate chain marking is continuous. -/
theorem NondegChainMarking.continuous_abelJacobi (m : NondegChainMarking S κ) (p₀ : M) :
    Continuous (m.abelJacobi p₀) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set i := atlasChartIdx S p
  have hpi : p ∈ (S.chart i).source := mem_atlasChartIdx S p
  have hpt : S.chart i p ∈ (S.chart i).target := (S.chart i).map_source hpi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _ hpt
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hpi hball
  have hFc : ContinuousAt (fun z => Jac.mk m.periodMatrix (F z)) (S.chart i p) :=
    (Jac.continuous_mk _).continuousAt.comp
      (hF _ (Metric.mem_ball_self hr)).differentiableAt.continuousAt
  have h1 : ContinuousAt (fun q => Jac.mk m.periodMatrix (F (S.chart i q))) p :=
    hFc.comp ((S.chart i).continuousAt hpi)
  refine h1.congr ?_
  have hb : ∀ᶠ q in 𝓝 p, S.chart i q ∈ Metric.ball (S.chart i p) r :=
    ((S.chart i).continuousAt hpi).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hb, (S.chart i).open_source.mem_nhds hpi] with q hq hqs
  rw [← hAJ _ hq, (S.chart i).left_inv hqs]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- **Good configurations form an open set** (product neighbourhoods). -/
theorem goodConfig_nhds (h : RiemannClassical m p₀)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) {P : Fin (genus S) → M}
    (hP : GoodConfig h ω' P) :
    ∃ U : Fin (genus S) → Set M, (∀ l, IsOpen (U l) ∧ P l ∈ U l) ∧
      ∀ R : Fin (genus S) → M, (∀ l, R l ∈ U l) → GoodConfig h ω' R := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  obtain ⟨hinj, hdet, Q₀, hQ₀⟩ := hP
  set ic : Fin (genus S) → S.ι := fun l => atlasChartIdx S (P l)
  let N : (Fin (genus S) → M) → Matrix (Fin (genus S)) (Fin (genus S)) ℂ := fun R =>
    Matrix.of fun a l => (ω' a).1 (ic l) (S.chart (ic l) (R l))
  -- the determinant in the fixed charts
  have hdetN : ∀ R : Fin (genus S) → M, (∀ l, R l ∈ (S.chart (ic l)).source) →
      ((evalMatrix ω' R).det = 0 ↔ (N R).det = 0) := by
    intro R hR
    have hc : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ f : holForms S,
        evalForm (S := S) (R l) f = c * f.1 (ic l) (S.chart (ic l) (R l)) := by
      intro l
      refine ⟨deriv (transition S.chart (atlasChartIdx S (R l)) (ic l))
        (S.chart (atlasChartIdx S (R l)) (R l)), ?_, fun f => ?_⟩
      · exact (holForm_chart_change (0 : holForms S) _ _ (mem_atlasChartIdx S (R l)) (hR l)).2
      · exact (holForm_chart_change f _ _ (mem_atlasChartIdx S (R l)) (hR l)).1
    choose c hc0 hcf using hc
    have : evalMatrix ω' R = Matrix.of fun a l => c l * N R a l := by
      ext a l; simp [evalMatrix, hcf, N]
    rw [this, det_mul_row, mul_eq_zero, or_iff_right]
    exact (Finset.prod_ne_zero_iff.2 fun l _ => hc0 l)
  have hsrc : ∀ᶠ R in 𝓝 P, ∀ l, R l ∈ (S.chart (ic l)).source := by
    refine Filter.eventually_all.2 fun l => ?_
    exact (continuous_apply l).continuousAt.eventually
      ((S.chart (ic l)).open_source.mem_nhds (mem_atlasChartIdx S (P l)))
  have hNc : ContinuousAt (fun R => (N R).det) P := by
    refine (continuous_id.matrix_det).continuousAt.comp ?_
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun l => ?_
    have hpt := (S.chart (ic l)).map_source (mem_atlasChartIdx S (P l))
    have ha : ContinuousAt ((ω' a).1 (ic l)) (S.chart (ic l) (P l)) :=
      (((mem_lineSectionSpace_iff_analyticOnNhd _ _ _).1 (ω' a).2).1 (ic l) _ hpt).continuousAt
    have h1 : ContinuousAt (fun R : Fin (genus S) → M => R l) P := (continuous_apply l).continuousAt
    have h2 : ContinuousAt (fun R : Fin (genus S) → M => S.chart (ic l) (R l)) P :=
      ContinuousAt.comp (g := S.chart (ic l)) ((S.chart (ic l)).continuousAt
        (mem_atlasChartIdx S (P l))) h1
    exact ContinuousAt.comp (g := (ω' a).1 (ic l)) ha h2
  have hN0 : (N P).det ≠ 0 := fun h0 =>
    hdet ((hdetN P fun l => mem_atlasChartIdx S (P l)).2 h0)
  have hdetev : ∀ᶠ R in 𝓝 P, (N R).det ≠ 0 := hNc.eventually_ne hN0
  have hθc : ContinuousAt (fun R => thetaNormPic h R Q₀) P := by
    refine ((continuous_thetaNormJac _).comp ?_).continuousAt
    unfold picToJac ajSum
    exact ((continuous_finset_sum _ fun l _ =>
      (m.continuous_abelJacobi p₀).comp (continuous_apply l)).sub continuous_const).add
        continuous_const
  have hθev : ∀ᶠ R in 𝓝 P, thetaNormPic h R Q₀ ≠ 0 := hθc.eventually_ne hQ₀
  have hinjev : ∀ᶠ R in 𝓝 P, ∀ l l', l ≠ l' → R l ≠ R l' := by
    refine Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun l' => ?_
    by_cases hll : l = l'
    · exact Filter.Eventually.of_forall fun R h' => absurd hll h'
    · have hc : ContinuousAt (fun R : Fin (genus S) → M => (R l, R l')) P :=
        ((continuous_apply l).prodMk (continuous_apply l')).continuousAt
      have hne : (P l, P l') ∈ (Set.diagonal M)ᶜ := fun hd => hll (hinj hd)
      filter_upwards [hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with R hR _
      exact hR
  have hall := hsrc.and (hdetev.and (hθev.and hinjev))
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi] at hall
  obtain ⟨I, -, t, ht, hts⟩ := hall
  refine ⟨fun l => interior (t l), fun l => ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 (ht l)⟩,
    fun R hR => ?_⟩
  have hRm : R ∈ I.pi t := fun l _ => interior_subset (hR l)
  obtain ⟨hs, hd, hθ, hi⟩ := hts hRm
  refine ⟨fun l l' hll => by_contra fun hne => hi l l' hne hll, fun h0 => hd ((hdetN R hs).1 h0),
    Q₀, hθ⟩

/-- If `θ(ΣC′ − ·) ≡ 0` for `C′ = C[k ↦ x]`, then `ζ(x) = 0`. -/
theorem evalZeta_eq_zero_of_vanish (h : RiemannClassical m p₀) (C : Fin (genus S) → M)
    (k : Fin (genus S)) {e' : κ → ℂ}
    (he' : Jac.mk _ e' = m.ajSum p₀ C - m.abelJacobi p₀ (C k) + riemannConstant h) (x : M)
    (hθ0 : ∀ Q, thetaNormPic h (Function.update C k x) Q = 0) :
    evalForm (S := S) x (zetaForm m (fderiv ℂ (riemannTheta m.periodMatrix) e')) = 0 := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  have he'' : Jac.mk _ e' = m.ajSum p₀ (Function.update C k x) - m.abelJacobi p₀ ((Function.update C k x) k) + riemannConstant h := by
    rw [he', ajSum_update, Function.update_self]
    abel
  set i := atlasChartIdx S x
  have hsrc : x ∈ (S.chart i).source := mem_atlasChartIdx S x
  have hxt : S.chart i x ∈ (S.chart i).target := (S.chart i).map_source hsrc
  have hcx : (S.chart i).symm (S.chart i x) = x := (S.chart i).left_inv hsrc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _ hxt
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hsrc hball
  have hFx : m.abelJacobi p₀ ((Function.update C k x) k) = Jac.mk _ (F (S.chart i x)) := by
    have := hAJ _ (Metric.mem_ball_self hr)
    rw [hcx] at this
    rw [Function.update_self]; exact this
  set ψ : ℂ → ℂ := fun w => riemannTheta m.periodMatrix (e' + F (S.chart i x) - F w)
  have hψ0 : ∀ w ∈ Metric.ball (S.chart i x) r, ψ w = 0 := by
    intro w hw
    have := hθ0 ((S.chart i).symm w)
    rw [thetaNormPic, picToJac_eq_lift h (Function.update C k x) k he'' hFx (hAJ w hw), thetaNormJac_mk,
      thetaNorm_eq_zero_iff m.isSiegel.2] at this
    exact this
  set D := fderiv ℂ (riemannTheta m.periodMatrix) e'
  set ω₀ : κ → ℂ := fun j => (m.normalizedBasis j).1 i (S.chart i x)
  have hd : HasDerivAt ψ (D (-ω₀)) (S.chart i x) := by
    have hV : HasDerivAt (fun w => e' + F (S.chart i x) - F w) (-ω₀) (S.chart i x) := by
      have := (hF _ (Metric.mem_ball_self hr)).const_sub (e' + F (S.chart i x))
      simpa [sub_eq_add_neg] using this
    have hD : HasFDerivAt (riemannTheta m.periodMatrix) D (e' + F (S.chart i x) - F (S.chart i x)) := by
      rw [add_sub_cancel_right]
      exact ((riemannTheta_differentiable m.isSiegel.2) e').hasFDerivAt
    exact hD.comp_hasDerivAt _ hV
  have hd0 : HasDerivAt ψ 0 (S.chart i x) := by
    refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds _ hr] with w hw
    exact hψ0 w hw
  have := hd.unique hd0
  rw [map_neg, neg_eq_zero] at this
  change (zetaForm m D).1 i (S.chart i x) = 0
  rw [zetaForm_apply]
  exact this

/-- **Good points in a slice**: if `C` is good, `x` is new and `det(ω'_a(C[k ↦ x]_l)) ≠ 0`, then
`C[k ↦ x]` is good. -/
theorem goodConfig_update [Nonempty M] (h : RiemannClassical m p₀) (hV : RiemannVanishingMult h)
    {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) {C : Fin (genus S) → M}
    (hC : GoodConfig h ω' C) (k : Fin (genus S)) (x : M) (hx : ∀ j, j ≠ k → x ≠ C j)
    (hdet : (evalMatrix ω' (Function.update C k x)).det ≠ 0) :
    GoodConfig h ω' (Function.update C k x) := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  refine ⟨fun a b hab => ?_, hdet, ?_⟩
  · by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab (hx b hb)
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab.symm (hx a ha)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hC.1 hab
  · by_contra hall
    push_neg at hall
    obtain ⟨t, ht0, ht⟩ := thetaGreen_Q_const h hV hG hg C hC.1 hC.2.2
    obtain ⟨e', he'⟩ := Jac.mk_surjective m.periodMatrix
      (m.ajSum p₀ C - m.abelJacobi p₀ (C k) + riemannConstant h)
    have hθe' : riemannTheta m.periodMatrix e' = 0 := by
      rw [← mk_mem_thetaDivisor_iff m.isSiegel.1, riemannConstant_spec h, he']
      obtain ⟨R', hR'⟩ := exists_ajSum_sub m p₀ hg C k
      exact ⟨R', by rw [hR']⟩
    set ζ := zetaForm m (fderiv ℂ (riemannTheta m.periodMatrix) e')
    have hvan : ∀ l, l ≠ k → evalForm (S := S) (C l) ζ = 0 := fun l hl =>
      zetaForm_vanish h hg C k he' l hl
    have lim := limit_at_point h hG C hC.1 k he' hθe' ht
    have hpos : 0 < t * ∏ j ∈ Finset.univ.erase k, G (C j) (C k) :=
      mul_pos ht0 (Finset.prod_pos fun j hj => hG.pos _ _ fun hh =>
        Finset.ne_of_mem_erase hj (hC.1 hh.symm))
    have hζk : evalForm (S := S) (C k) ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero, zero_mul] at lim
      exact hpos.ne' lim
    have hLA := zeta_eq_smul_det ω' C k hC.2.1 ζ hvan x
    have h0 := evalZeta_eq_zero_of_vanish h C k he' x hall
    rw [h0] at hLA
    have : evalForm (S := S) (C k) ζ / (evalMatrix ω' C).det *
        (evalMatrix ω' (Function.update C k x)).det ≠ 0 :=
      mul_ne_zero (div_ne_zero hζk hC.2.1) hdet
    exact this hLA.symm

/-- The form `x ↦ det(ω'_a(C[k ↦ x]_l))`. -/
def detForm (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) (C : Fin (genus S) → M)
    (k : Fin (genus S)) : holForms S :=
  ∑ a, ((evalMatrix ω' C).updateCol k (fun j => if a = j then 1 else 0)).det • ω' a

theorem evalForm_detForm (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (C : Fin (genus S) → M) (k : Fin (genus S)) (x : M) :
    evalForm (S := S) x (detForm ω' C k) = (evalMatrix ω' (Function.update C k x)).det := by
  set A := evalMatrix ω' C
  let L : (Fin (genus S) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => (A.updateCol k v).det
      map_add' := fun u v => det_updateCol_add A k u v
      map_smul' := fun c v => by simp [det_updateCol_smul] }
  rw [evalMatrix_update]
  change _ = L (fun a => evalForm (S := S) x (ω' a))
  rw [L.pi_apply_eq_sum_univ]
  simp only [detForm, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- A point outside any finite set exists (for `g > 0`). -/
theorem exists_fresh (hg : 0 < genus S) (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    [Nonempty M] (T : Finset M) : ∃ y, y ∉ T := by
  obtain ⟨y, -, hy, -⟩ := holForm_exists_ne_zero (ω'.ne_zero ⟨0, hg⟩) isOpen_univ univ_nonempty T
  exact ⟨y, hy⟩

/-- Faltings' ratio of a good configuration does not depend on `Q`. -/
theorem faltingsRatio_Q_indep [Nonempty M] (h : RiemannClassical m p₀)
    (hV : RiemannVanishingMult h) {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) {P : Fin (genus S) → M}
    (hP : GoodConfig h ω' P) (Q Q' : M) (hQ : ∀ j, Q ≠ P j) (hQ' : ∀ j, Q' ≠ P j) :
    faltingsRatio h ω' G P Q = faltingsRatio h ω' G P Q' := by
  have k : Fin (genus S) := ⟨0, hg⟩
  have := faltingsRatio_update h hV hG hg ω' P hP k (P k) (by rwa [Function.update_eq_self]) Q Q'
    hQ (by rwa [Function.update_eq_self])
  rwa [Function.update_eq_self] at this

/-- Mixing two configurations: the first `n` points from `y`, the rest from `P`. -/
def mixConfig {g : ℕ} (y P : Fin g → M) (n : ℕ) : Fin g → M := fun l => if l.val < n then y l else P l

theorem mixConfig_succ {g : ℕ} (y P : Fin g → M) (n : ℕ) (hn : n < g) :
    mixConfig y P (n + 1) = Function.update (mixConfig y P n) ⟨n, hn⟩ (y ⟨n, hn⟩) := by
  funext l
  by_cases hl : l = ⟨n, hn⟩
  · subst hl; simp [mixConfig]
  · rw [Function.update_of_ne hl]
    have : l.val ≠ n := fun h' => hl (Fin.ext h')
    simp only [mixConfig]
    by_cases h1 : l.val < n
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem mixConfig_zero {g : ℕ} (y P : Fin g → M) : mixConfig y P 0 = P := by
  funext l; simp [mixConfig]

theorem mixConfig_full {g : ℕ} (y P : Fin g → M) : mixConfig y P g = y := by
  funext l; simp [mixConfig, l.isLt]

/-- Inside a box of good configurations, the ratio is constant. -/
theorem faltingsRatio_box [Nonempty M] (h : RiemannClassical m p₀)
    (hV : RiemannVanishingMult h) {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) (U : Fin (genus S) → Set M)
    (hU : ∀ R : Fin (genus S) → M, (∀ l, R l ∈ U l) → GoodConfig h ω' R)
    (y P : Fin (genus S) → M) (hy : ∀ l, y l ∈ U l) (hP : ∀ l, P l ∈ U l) (Q Q' : M)
    (hQ : ∀ j, Q ≠ y j) (hQ' : ∀ j, Q' ≠ P j) :
    faltingsRatio h ω' G y Q = faltingsRatio h ω' G P Q' := by
  classical
  have hmix : ∀ n, ∀ l, mixConfig y P n l ∈ U l := by
    intro n l; unfold mixConfig; split_ifs; exacts [hy l, hP l]
  have key : ∀ n, n ≤ genus S → ∀ Q₁, (∀ j, Q₁ ≠ mixConfig y P n j) →
      faltingsRatio h ω' G (mixConfig y P n) Q₁ = faltingsRatio h ω' G P Q' := by
    intro n
    induction n with
    | zero =>
      intro _ Q₁ hQ₁
      rw [mixConfig_zero] at hQ₁ ⊢
      exact faltingsRatio_Q_indep h hV hG hg ω' (hU P hP) Q₁ Q' hQ₁ hQ'
    | succ n ih =>
      intro hn Q₁ hQ₁
      have hn' : n < genus S := by omega
      obtain ⟨Q₂, hQ₂⟩ := exists_fresh hg ω' (Finset.univ.image (mixConfig y P n))
      have hQ₂' : ∀ j, Q₂ ≠ mixConfig y P n j := fun j hj =>
        hQ₂ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
      rw [← ih hn'.le Q₂ hQ₂']
      rw [mixConfig_succ y P n hn'] at hQ₁ ⊢
      have hgood := hU (Function.update (mixConfig y P n) ⟨n, hn'⟩ (y ⟨n, hn'⟩))
        (fun l => by rw [← mixConfig_succ y P n hn']; exact hmix (n + 1) l)
      exact (faltingsRatio_update h hV hG hg ω' _ (hU _ (hmix n)) ⟨n, hn'⟩ _ hgood Q₂ Q₁
        hQ₂' hQ₁).symm
  have := key (genus S) le_rfl Q (by rwa [mixConfig_full])
  rwa [mixConfig_full] at this

theorem mixConfig_update_high {g : ℕ} (y P : Fin g → M) (n : ℕ) (k : Fin g) (hk : k.val = n)
    (x : M) : mixConfig (Function.update y k x) P n = mixConfig y P n := by
  funext l
  simp only [mixConfig]
  split_ifs with hl
  · rw [Function.update_of_ne (fun h' => by rw [h'] at hl; omega)]
  · rfl

/-- **Any two good configurations have the same ratio.** -/
theorem faltingsRatio_eq_of_good [Nonempty M] (h : RiemannClassical m p₀)
    (hV : RiemannVanishingMult h) {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) {P P' : Fin (genus S) → M}
    (hP : GoodConfig h ω' P) (hP' : GoodConfig h ω' P') (Q Q' : M) (hQ : ∀ j, Q ≠ P j)
    (hQ' : ∀ j, Q' ≠ P' j) :
    faltingsRatio h ω' G P Q = faltingsRatio h ω' G P' Q' := by
  classical
  obtain ⟨U, hUo, hUg⟩ := goodConfig_nhds h ω' hP'
  have key : ∀ n, n ≤ genus S → ∃ y : Fin (genus S) → M, (∀ l, y l ∈ U l) ∧
      GoodConfig h ω' (mixConfig y P n) ∧ ∀ Q₁, (∀ j, Q₁ ≠ mixConfig y P n j) →
        faltingsRatio h ω' G (mixConfig y P n) Q₁ = faltingsRatio h ω' G P Q := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨P', fun l => (hUo l).2, by rwa [mixConfig_zero], fun Q₁ hQ₁ => ?_⟩
      rw [mixConfig_zero] at hQ₁ ⊢
      exact faltingsRatio_Q_indep h hV hG hg ω' hP Q₁ Q hQ₁ hQ
    | succ n ih =>
      intro hn
      have hn' : n < genus S := by omega
      obtain ⟨y, hyU, hC, hratio⟩ := ih hn'.le
      set C := mixConfig y P n
      set k : Fin (genus S) := ⟨n, hn'⟩
      have hη : detForm ω' C k ≠ 0 := by
        intro h0
        have := evalForm_detForm ω' C k (C k)
        rw [h0, map_zero, Function.update_eq_self] at this
        exact hC.2.1 this.symm
      obtain ⟨x, hxU, hxT, hxη⟩ := holForm_exists_ne_zero hη (hUo k).1 ⟨P' k, (hUo k).2⟩
        (Finset.univ.image C)
      rw [evalForm_detForm] at hxη
      have hxC : ∀ j, j ≠ k → x ≠ C j := fun j _ hj =>
        hxT (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
      have hgood := goodConfig_update h hV hG hg ω' hC k x hxC hxη
      have hmix : mixConfig (Function.update y k x) P (n + 1) = Function.update C k x := by
        rw [mixConfig_succ _ P n hn', mixConfig_update_high y P n k rfl x]
        simp [k, C]
      refine ⟨Function.update y k x, fun l => ?_, by rwa [hmix], fun Q₁ hQ₁ => ?_⟩
      · by_cases hl : l = k
        · subst hl; rw [Function.update_self]; exact hxU
        · rw [Function.update_of_ne hl]; exact hyU l
      · rw [hmix] at hQ₁ ⊢
        obtain ⟨Q₂, hQ₂⟩ := exists_fresh hg ω' (Finset.univ.image C)
        have hQ₂' : ∀ j, Q₂ ≠ C j := fun j hj =>
          hQ₂ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
        rw [← hratio Q₂ hQ₂']
        exact (faltingsRatio_update h hV hG hg ω' C hC k x hgood Q₂ Q₁ hQ₂' hQ₁).symm
  obtain ⟨y, hyU, hy, hratio⟩ := key (genus S) le_rfl
  rw [mixConfig_full] at hy hratio
  obtain ⟨Q₁, hQ₁⟩ := exists_fresh hg ω' (Finset.univ.image y)
  have hQ₁' : ∀ j, Q₁ ≠ y j := fun j hj =>
    hQ₁ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
  rw [← hratio Q₁ hQ₁']
  exact faltingsRatio_box h hV hG hg ω' U hUg y P' hyU (fun l => (hUo l).2) Q₁ Q' hQ₁' hQ'

/-- **A good configuration exists.** -/
theorem exists_goodConfig [Nonempty M] (h : RiemannClassical m p₀)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) : ∃ P, GoodConfig h ω' P := by
  classical
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  haveI : FiniteDimensional ℂ (holForms S) := Module.Finite.of_basis ω'
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨P₀, hP₀⟩ := exists_thetaNormPic_pos h Q₀
  have hθc : ContinuousAt (fun R => thetaNormPic h R Q₀) P₀ := by
    refine ((continuous_thetaNormJac _).comp ?_).continuousAt
    unfold picToJac ajSum
    exact ((continuous_finset_sum _ fun l _ =>
      (m.continuous_abelJacobi p₀).comp (continuous_apply l)).sub continuous_const).add
        continuous_const
  have hθev : ∀ᶠ R in 𝓝 P₀, thetaNormPic h R Q₀ ≠ 0 := hθc.eventually_ne hP₀.ne'
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi] at hθev
  obtain ⟨I, -, t, ht, hts⟩ := hθev
  set U : Fin (genus S) → Set M := fun l => interior (t l)
  have hUo : ∀ l, IsOpen (U l) ∧ P₀ l ∈ U l := fun l =>
    ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 (ht l)⟩
  have hUθ : ∀ R : Fin (genus S) → M, (∀ l, R l ∈ U l) → thetaNormPic h R Q₀ ≠ 0 :=
    fun R hR => hts fun l _ => interior_subset (hR l)
  have key : ∀ n, n ≤ genus S → ∃ R : Fin (genus S) → M, (∀ l, R l ∈ U l) ∧
      ∀ v : Fin (genus S) → ℂ, ∃ f : holForms S, ∀ l, l.val < n → evalForm (S := S) (R l) f = v l := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨P₀, fun l => (hUo l).2, fun v => ⟨0, fun l hl => absurd hl (by omega)⟩⟩
    | succ n ih =>
      intro hn
      have hn' : n < genus S := by omega
      obtain ⟨R, hRU, hRs⟩ := ih hn'.le
      set k : Fin (genus S) := ⟨n, hn'⟩
      -- a non-zero form vanishing at the first `n` points
      let Φ : holForms S →ₗ[ℂ] (Fin n → ℂ) :=
        { toFun := fun f l => evalForm (S := S) (R (Fin.castLE hn'.le l)) f
          map_add' := fun f f' => by funext l; simp
          map_smul' := fun c f => by funext l; simp }
      have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
        rw [Module.finrank_fin_fun]; exact hn')
      obtain ⟨f, hfk, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hfz : ∀ l : Fin (genus S), l.val < n → evalForm (S := S) (R l) f = 0 := by
        intro l hl
        have := congrFun (LinearMap.mem_ker.1 hfk) ⟨l.val, hl⟩
        simpa [Φ, Fin.castLE] using this
      obtain ⟨x, hxU, -, hxf⟩ := holForm_exists_ne_zero hf0 (hUo k).1 ⟨P₀ k, (hUo k).2⟩ ∅
      refine ⟨Function.update R k x, fun l => ?_, fun v => ?_⟩
      · by_cases hl : l = k
        · subst hl; rw [Function.update_self]; exact hxU
        · rw [Function.update_of_ne hl]; exact hRU l
      · obtain ⟨f₀, hf₀⟩ := hRs v
        set c := (v k - evalForm (S := S) x f₀) / evalForm (S := S) x f
        refine ⟨f₀ + c • f, fun l hl => ?_⟩
        by_cases hlk : l = k
        · subst hlk
          rw [Function.update_self, map_add, map_smul, smul_eq_mul]
          simp only [c]
          field_simp
          ring
        · have hl' : l.val < n := by
            have : l.val ≠ n := fun h' => hlk (Fin.ext h')
            omega
          rw [Function.update_of_ne hlk, map_add, map_smul, hf₀ l hl', hfz l hl', smul_zero,
            add_zero]
  obtain ⟨R, hRU, hRs⟩ := key (genus S) le_rfl
  have hdet : (evalMatrix ω' R).det ≠ 0 := by
    have hsurj : Function.Surjective (evalMatrix ω' R).vecMul := by
      intro v
      obtain ⟨f, hf⟩ := hRs v
      refine ⟨ω'.repr f, funext fun l => ?_⟩
      rw [← hf l l.isLt, evalForm_eq_dotProduct ω' f (R l)]
      rfl
    have hu := (Matrix.vecMul_surjective_iff_isUnit.1 hsurj)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  refine ⟨R, fun a b hab => ?_, hdet, Q₀, hUθ R hRU⟩
  by_contra hne
  exact hdet (det_zero_of_column_eq hne fun c => by simp [evalMatrix, hab])

/-- **Faltings' ratio is constant** (p.402, the content of `FaltingsDeltaSpec`): there is `c > 0`
with `‖θ‖(ΣP − Q) / R(P, Q) = c` at every good configuration, and a good configuration with
`‖θ‖(ΣP − Q) > 0` exists. -/
theorem faltingsRatio_constant [Nonempty M] (h : RiemannClassical m p₀)
    (hV : RiemannVanishingMult h) {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) :
    ∃ c, 0 < c ∧ (∃ P Q, GoodConfig h ω' P ∧ (∀ j, Q ≠ P j) ∧ 0 < thetaNormPic h P Q) ∧
      ∀ P Q, GoodConfig h ω' P → (∀ j, Q ≠ P j) → faltingsRatio h ω' G P Q = c := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_goodConfig h ω'
  obtain ⟨Q₀, hQ₀⟩ := exists_fresh hg ω' (Finset.univ.image P₀)
  have hQ₀' : ∀ j, Q₀ ≠ P₀ j := fun j hj =>
    hQ₀ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
  obtain ⟨t, ht0, ht⟩ := thetaGreen_Q_const h hV hG hg P₀ hP₀.1 hP₀.2.2
  have hGq : 0 < ∏ j, G (P₀ j) Q₀ := Finset.prod_pos fun j _ => hG.pos _ _ (hQ₀' j)
  have hθ : 0 < thetaNormPic h P₀ Q₀ := by rw [ht Q₀ hQ₀']; exact mul_pos ht0 hGq
  refine ⟨faltingsRatio h ω' G P₀ Q₀, ?_, ⟨P₀, Q₀, hP₀, hQ₀', hθ⟩, fun P Q hP hQ =>
    faltingsRatio_eq_of_good h hV hG hg ω' hP hP₀ Q Q₀ hQ hQ₀'⟩
  have hpair : 0 < pairProd G P₀ := Finset.prod_pos fun j _ => Finset.prod_pos fun l hl =>
    hG.pos _ _ fun hh => (ne_of_gt (Finset.mem_Ioi.1 hl)) (hP₀.1 hh)
  have hdetN : 0 < detNormG ω' G P₀ :=
    mul_pos (norm_pos_iff.2 hP₀.2.1) (Finset.prod_pos fun l _ => hG.resNorm_pos _)
  unfold faltingsRatio
  positivity

end NondegChainMarking

end ArithCoh.Theta
