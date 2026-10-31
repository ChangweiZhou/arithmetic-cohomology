module

public import RequestProject.Theta.Surface.FaltingsDeltaQStep

/-!
# D04 cut, the `P`-step: Faltings' ratio does not depend on the `P_k`

Faltings p.402, with the `Q`-step (`thetaGreen_Q_const`) already done:
`‖θ‖(ΣP − Q) = t(P) · Π_j G(P_j, Q)` for `Q ∉ {P_j}`. Letting `Q → P_k`,

  `t(P) · Π_{j≠k} G(P_j, P_k) = det(Y)^{1/4} e^{−π ᵗIm e′ Y⁻¹ Im e′} · |ζ(P_k)| · ‖dz‖_G(P_k)`,

where `e′` lifts `Σ_{j≠k} AJ(P_j) + κ` (a point of `Θ`) and `ζ = Σ_j ∂_jθ(e′) ω_j` is a holomorphic
form that depends only on the `P_j`, `j ≠ k` (`limit_at_point`). By Riemann's theorem `ζ` vanishes at
the `P_l`, `l ≠ k` (`zetaForm_vanish`), so by Cramer's rule `ζ = λ · det(ω_a(P_l))_{P_k ↦ ·}` with
`λ` independent of `P_k` (`zeta_eq_smul_det`). Hence the ratio
`‖θ‖(ΣP − Q) Π_{j<l} G(P_j, P_l) / (‖det ω_a(P_l)‖ Π_l ‖dz‖_G(P_l) Π_j G(P_j, Q))` does not change when
one `P_k` is moved (`faltingsRatio_update`). No Laplacian in the `P_k` is needed.

`‖dz‖_G(p)` (`resNorm`) is the residue norm of the chart coordinate at `p`:
`lim_{w → z(p)} |w − z(p)| / G(p, z⁻¹ w)` (Arakelov's metric on `Ω¹` for `G = G_{μ_Ar}`).
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- Evaluation of a holomorphic form at `p`, in the chosen chart at `p`. -/
def evalForm (p : M) : holForms S →ₗ[ℂ] ℂ where
  toFun f := f.1 (atlasChartIdx S p) (S.chart (atlasChartIdx S p) p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The residue norm** `‖dz‖_G(p) = lim_{w → z(p)} |w − z(p)| / G(p, z⁻¹ w)` of the chosen chart
coordinate `z` at `p`. -/
def resNorm (G : M → M → ℝ) (p : M) : ℝ :=
  limUnder (𝓝[≠] (S.chart (atlasChartIdx S p) p)) fun w =>
    ‖w - S.chart (atlasChartIdx S p) p‖ / G p ((S.chart (atlasChartIdx S p)).symm w)

/-- **`‖det ω_a(P_l)‖`** for the basis `ω'` and the residue metric of `G`:
`|det (ω'_a(P_l))_{a,l}| · Π_l ‖dz‖_G(P_l)` (each coefficient in the chosen chart at `P_l`). -/
def detNormG (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) (G : M → M → ℝ)
    (P : Fin (genus S) → M) : ℝ :=
  ‖(Matrix.of fun a l => evalForm (S := S) (P l) (ω' a)).det‖ *
    ∏ l, resNorm (S := S) G (P l)

/-- `Π_{j<k} G(P_j, P_k)`. -/
def pairProd {n : ℕ} (G : M → M → ℝ) (P : Fin n → M) : ℝ :=
  ∏ j, ∏ l ∈ Finset.Ioi j, G (P j) (P l)

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- Off the pole, `G(p, ·)` is continuous in a chart. -/
theorem ThetaGreenKernel.continuousAt_chart {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) (hzp : (S.chart i).symm z ≠ p) :
    ContinuousAt (fun w => G p ((S.chart i).symm w)) z := by
  have hne : ∀ᶠ w in 𝓝 z, (S.chart i).symm w ≠ p :=
    ((S.chart i).continuousAt_symm hz).eventually (isOpen_compl_singleton.mem_nhds hzp)
  have hc : ContinuousAt (fun w => Real.exp (Real.log (G p ((S.chart i).symm w)))) z :=
    Real.continuous_exp.continuousAt.comp (hG.smooth p i z hz hzp).continuousAt
  refine hc.congr ?_
  filter_upwards [hne] with w hw
  exact Real.exp_log (hG.pos _ _ hw)

/-- The pole expansion gives the residue norm. -/
theorem ThetaGreenKernel.tendsto_ratio {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M)
    (i : S.ι) (hp : p ∈ (S.chart i).source) {s : ℂ → ℝ} (hs : ContDiffAt ℝ ∞ s (S.chart i p))
    (hspole : ∀ᶠ w in 𝓝[≠] (S.chart i p),
      Real.log (G p ((S.chart i).symm w)) = Real.log ‖w - S.chart i p‖ + s w) :
    Tendsto (fun w => G p ((S.chart i).symm w) / ‖w - S.chart i p‖) (𝓝[≠] (S.chart i p))
      (𝓝 (Real.exp (s (S.chart i p)))) := by
  have ht : S.chart i p ∈ (S.chart i).target := (S.chart i).map_source hp
  have hc : Tendsto (fun w => Real.exp (s w)) (𝓝[≠] (S.chart i p))
      (𝓝 (Real.exp (s (S.chart i p)))) :=
    (Real.continuous_exp.continuousAt.comp hs.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [hspole, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((S.chart i).open_target.mem_nhds ht)] with w hw hww hwt
  change w ≠ S.chart i p at hww
  have hwp : (S.chart i).symm w ≠ p := by
    intro hh; apply hww; rw [← hh, (S.chart i).right_inv hwt]
  have hpos := hG.pos _ _ hwp
  have hn : ‖w - S.chart i p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hww)
  rw [← Real.exp_log hpos, hw, Real.exp_add, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hn.symm)]
  field_simp

/-- **The residue norm from the pole expansion**: `‖dz‖_G(p) = e^{−s(z(p))}`. -/
theorem ThetaGreenKernel.resNorm_eq {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M)
    {s : ℂ → ℝ} (hs : ContDiffAt ℝ ∞ s (S.chart (atlasChartIdx S p) p))
    (hspole : ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S p) p),
      Real.log (G p ((S.chart (atlasChartIdx S p)).symm w)) =
        Real.log ‖w - S.chart (atlasChartIdx S p) p‖ + s w) :
    resNorm (S := S) G p = Real.exp (-s (S.chart (atlasChartIdx S p) p)) := by
  have h := hG.tendsto_ratio p _ (mem_atlasChartIdx S p) hs hspole
  have h2 := h.inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg] at h2
  refine Filter.Tendsto.limUnder_eq (h2.congr' ?_)
  filter_upwards with w
  simp [inv_div]

theorem ThetaGreenKernel.resNorm_pos {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M) :
    0 < resNorm (S := S) G p := by
  obtain ⟨s, hs, hspole⟩ := hG.pole p _ (mem_atlasChartIdx S p)
  rw [hG.resNorm_eq p hs hspole]
  exact Real.exp_pos _

/-- `ζ = Σ_j D(e_j) ω_j`, the holomorphic form with `ζ(z) = D(ω(z))`. -/
def zetaForm (m : NondegChainMarking S κ) (D : (κ → ℂ) →L[ℂ] ℂ) : holForms S :=
  ∑ j, D (fun j' => if j = j' then 1 else 0) • m.normalizedBasis j

theorem zetaForm_apply (m : NondegChainMarking S κ) (D : (κ → ℂ) →L[ℂ] ℂ) (i : S.ι) (z : ℂ) :
    (zetaForm m D).1 i z = D (fun j => (m.normalizedBasis j).1 i z) := by
  rw [show D (fun j => (m.normalizedBasis j).1 i z) =
    D.toLinearMap (fun j => (m.normalizedBasis j).1 i z) from rfl,
    LinearMap.pi_apply_eq_sum_univ]
  simp only [zetaForm, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.coe_coe]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem ajSum_update (m : NondegChainMarking S κ) (p₀ : M) {n : ℕ} (P : Fin n → M) (k : Fin n)
    (x : M) : m.ajSum p₀ (Function.update P k x) =
      m.ajSum p₀ P - m.abelJacobi p₀ (P k) + m.abelJacobi p₀ x := by
  unfold ajSum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => m.abelJacobi p₀ (Function.update P k x j))
    (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => m.abelJacobi p₀ (P j)) (Finset.mem_univ k)
  have h3 : ∑ j ∈ Finset.univ.erase k, m.abelJacobi p₀ (Function.update P k x j) =
      ∑ j ∈ Finset.univ.erase k, m.abelJacobi p₀ (P j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  rw [← h1, ← h2, h3]
  abel

/-- `picToJac` at `Q` near `P_k`, through a local lift `F` of the Abel–Jacobi map. -/
theorem picToJac_eq_lift (h : RiemannClassical m p₀) (P : Fin (genus S) → M) (k : Fin (genus S))
    {e' : κ → ℂ} (he' : Jac.mk _ e' = m.ajSum p₀ P - m.abelJacobi p₀ (P k) + riemannConstant h)
    {F : ℂ → κ → ℂ} {w₀ w : ℂ} (hF₀ : m.abelJacobi p₀ (P k) = Jac.mk _ (F w₀)) {Q : M}
    (hFw : m.abelJacobi p₀ Q = Jac.mk _ (F w)) :
    picToJac h P Q = Jac.mk _ (e' + F w₀ - F w) := by
  rw [map_sub, map_add, he', ← hF₀, ← hFw, picToJac]
  abel

/-- **The limit `Q → P_k`** (Faltings p.402): from `‖θ‖(ΣP − Q) = t Π_j G(P_j, Q)`,
`t · Π_{j≠k} G(P_j, P_k) = det(Y)^{1/4} e^{−π W(e′)} |ζ(P_k)| ‖dz‖_G(P_k)` with
`ζ = Σ_j ∂_jθ(e′) ω_j`, `[e′] = ΣAJ(P) − AJ(P_k) + κ ∈ Θ`. -/
theorem limit_at_point (h : RiemannClassical m p₀) {G : M → M → ℝ} (hG : ThetaGreenKernel m G)
    (P : Fin (genus S) → M) (hP : Function.Injective P) (k : Fin (genus S)) {e' : κ → ℂ}
    (he' : Jac.mk _ e' = m.ajSum p₀ P - m.abelJacobi p₀ (P k) + riemannConstant h)
    (hθe' : riemannTheta m.periodMatrix e' = 0) {t : ℝ}
    (ht : ∀ Q, (∀ j, Q ≠ P j) → thetaNormPic h P Q = t * ∏ j, G (P j) Q) :
    t * ∏ j ∈ Finset.univ.erase k, G (P j) (P k) =
      (imMat m.periodMatrix).det ^ (1 / 4 : ℝ) *
        Real.exp (-Real.pi * thetaWeight m.periodMatrix e') *
        ‖evalForm (S := S) (P k) (zetaForm m (fderiv ℂ (riemannTheta m.periodMatrix) e'))‖ *
        resNorm (S := S) G (P k) := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  set i := atlasChartIdx S (P k)
  set φ := S.chart i
  set w₀ := φ (P k)
  have hsrc : P k ∈ φ.source := mem_atlasChartIdx S (P k)
  have hw₀t : w₀ ∈ φ.target := φ.map_source hsrc
  have hφw₀ : φ.symm w₀ = P k := φ.left_inv hsrc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target w₀ hw₀t
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hsrc hball
  have hF₀ : m.abelJacobi p₀ (P k) = Jac.mk _ (F w₀) := by
    have := hAJ w₀ (Metric.mem_ball_self hr); rwa [hφw₀] at this
  set V : ℂ → κ → ℂ := fun w => e' + F w₀ - F w with hV
  have hVw₀ : V w₀ = e' := by simp [hV]
  have hθV : ∀ w ∈ Metric.ball w₀ r, thetaNormPic h P (φ.symm w) = thetaNorm m.periodMatrix (V w) := by
    intro w hw
    rw [thetaNormPic, picToJac_eq_lift h P k he' hF₀ (hAJ w hw), thetaNormJac_mk]
  set D := fderiv ℂ (riemannTheta m.periodMatrix) e'
  set ω₀ : κ → ℂ := fun j => (m.normalizedBasis j).1 i w₀
  have hVd : HasDerivAt V (-ω₀) w₀ := by
    have := ((hF w₀ (Metric.mem_ball_self hr)).const_sub (e' + F w₀))
    simpa [hV, sub_eq_add_neg] using this
  have hθd : HasDerivAt (fun w => riemannTheta m.periodMatrix (V w)) (D (-ω₀)) w₀ := by
    have hD : HasFDerivAt (riemannTheta m.periodMatrix) D (V w₀) := by
      rw [hVw₀]
      exact ((riemannTheta_differentiable m.isSiegel.2) e').hasFDerivAt
    exact hD.comp_hasDerivAt w₀ hVd
  -- the θ quotient
  have hslope := hθd.tendsto_slope
  have hT1 : Tendsto (fun w => ‖riemannTheta m.periodMatrix (V w)‖ / ‖w - w₀‖) (𝓝[≠] w₀)
      (𝓝 ‖D (-ω₀)‖) := by
    refine (hslope.norm).congr' ?_
    filter_upwards with w
    rw [slope_def_field, hVw₀, hθe', sub_zero, norm_div]
  have hVc : ContinuousAt V w₀ := hVd.continuousAt
  have hWc : Tendsto (fun w => (imMat m.periodMatrix).det ^ (1 / 4 : ℝ) *
      Real.exp (-Real.pi * thetaWeight m.periodMatrix (V w))) (𝓝[≠] w₀)
      (𝓝 ((imMat m.periodMatrix).det ^ (1 / 4 : ℝ) *
        Real.exp (-Real.pi * thetaWeight m.periodMatrix e'))) := by
    have : ContinuousAt (fun w => (imMat m.periodMatrix).det ^ (1 / 4 : ℝ) *
        Real.exp (-Real.pi * thetaWeight m.periodMatrix (V w))) w₀ :=
      continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul ((continuous_thetaWeight _).continuousAt.comp hVc)))
    have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := ({w₀}ᶜ : Set ℂ)))
    simpa [hVw₀] using h2
  have hT : Tendsto (fun w => thetaNorm m.periodMatrix (V w) / ‖w - w₀‖) (𝓝[≠] w₀)
      (𝓝 ((imMat m.periodMatrix).det ^ (1 / 4 : ℝ) *
        Real.exp (-Real.pi * thetaWeight m.periodMatrix e') * ‖D (-ω₀)‖)) := by
    refine (hWc.mul hT1).congr' ?_
    filter_upwards with w
    rw [thetaNorm]; ring
  -- the Green quotient
  obtain ⟨s, hs, hspole⟩ := hG.pole (P k) i hsrc
  have hG1 := hG.tendsto_ratio (P k) i hsrc hs hspole
  have hquot := hT.div hG1 (Real.exp_pos _).ne'
  -- the same quotient through the Q-step
  have hothers : ∀ j ∈ Finset.univ.erase k,
      ContinuousAt (fun w => G (P j) (φ.symm w)) w₀ := by
    intro j hj
    refine hG.continuousAt_chart (P j) i hw₀t ?_
    rw [hφw₀]; exact fun hh => Finset.ne_of_mem_erase hj (hP hh.symm)
  have hprod : Tendsto (fun w => t * ∏ j ∈ Finset.univ.erase k, G (P j) (φ.symm w)) (𝓝[≠] w₀)
      (𝓝 (t * ∏ j ∈ Finset.univ.erase k, G (P j) (P k))) := by
    have hc : ContinuousAt (fun w => t * ∏ j ∈ Finset.univ.erase k, G (P j) (φ.symm w)) w₀ :=
      continuousAt_const.mul (tendsto_finset_prod _ fun j hj => hothers j hj)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({w₀}ᶜ : Set ℂ)))
    simpa [hφw₀] using this
  have hφc : Tendsto φ.symm (𝓝 w₀) (𝓝 (P k)) := by
    have := φ.continuousAt_symm hw₀t
    rw [ContinuousAt, hφw₀] at this
    exact this
  have hev : ∀ᶠ w in 𝓝[≠] w₀, thetaNorm m.periodMatrix (V w) / ‖w - w₀‖ /
      (G (P k) (φ.symm w) / ‖w - w₀‖) = t * ∏ j ∈ Finset.univ.erase k, G (P j) (φ.symm w) := by
    have hoth : ∀ᶠ w in 𝓝 w₀, ∀ j, j ≠ k → φ.symm w ≠ P j := by
      have : ∀ j, ∀ᶠ w in 𝓝 w₀, j ≠ k → φ.symm w ≠ P j := fun j =>
        Filter.eventually_imp_distrib_left.2 fun hj =>
          hφc.eventually (isOpen_compl_singleton.mem_nhds fun hh => hj (hP hh).symm)
      filter_upwards [Filter.eventually_all.2 this] with w hw j hj
      exact hw j hj
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds w₀ hr),
      nhdsWithin_le_nhds hoth] with w hww hwb hwo
    change w ≠ w₀ at hww
    have hwt : w ∈ φ.target := hball hwb
    have hwP : ∀ j, φ.symm w ≠ P j := by
      intro j
      by_cases hj : j = k
      · subst hj; intro hh; apply hww; rw [← φ.right_inv hwt, hh]
      · exact hwo j hj
    have hn : ‖w - w₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hww)
    have hGk : G (P k) (φ.symm w) ≠ 0 := (hG.pos _ _ (hwP k)).ne'
    rw [← hθV w hwb, ht _ hwP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    field_simp
  have huniq := tendsto_nhds_unique (hquot.congr' hev) hprod
  rw [← huniq, hG.resNorm_eq (P k) hs hspole]
  have hζ : evalForm (S := S) (P k) (zetaForm m D) = D ω₀ := zetaForm_apply m D i w₀
  rw [hζ, map_neg, norm_neg, Real.exp_neg]
  field_simp
  rfl

/-- **`ζ` vanishes at the other points** (Riemann's theorem): `ζ(P_l) = 0` for `l ≠ k`. -/
theorem zetaForm_vanish (h : RiemannClassical m p₀) (hg : 0 < genus S)
    (P : Fin (genus S) → M) (k : Fin (genus S)) {e' : κ → ℂ}
    (he' : Jac.mk _ e' = m.ajSum p₀ P - m.abelJacobi p₀ (P k) + riemannConstant h)
    (l : Fin (genus S)) (hl : l ≠ k) :
    evalForm (S := S) (P l) (zetaForm m (fderiv ℂ (riemannTheta m.periodMatrix) e')) = 0 := by
  set i := atlasChartIdx S (P l)
  set φ := S.chart i
  set w₁ := φ (P l)
  have hsrc : P l ∈ φ.source := mem_atlasChartIdx S (P l)
  have hw₁t : w₁ ∈ φ.target := φ.map_source hsrc
  have hφw₁ : φ.symm w₁ = P l := φ.left_inv hsrc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target w₁ hw₁t
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hsrc hball
  have hF₁ : m.abelJacobi p₀ (P l) = Jac.mk _ (F w₁) := by
    have := hAJ w₁ (Metric.mem_ball_self hr); rwa [hφw₁] at this
  set ψ : ℂ → ℂ := fun w => riemannTheta m.periodMatrix (e' + F w - F w₁)
  have hψ0 : ∀ w ∈ Metric.ball w₁ r, ψ w = 0 := by
    intro w hw
    rw [← mk_mem_thetaDivisor_iff m.isSiegel.1, riemannConstant_spec h]
    obtain ⟨R', hR'⟩ := exists_ajSum_sub m p₀ hg (Function.update P k (φ.symm w)) l
    refine ⟨R', ?_⟩
    rw [← hR', ajSum_update, Function.update_of_ne hl, map_sub, map_add, he', ← hF₁,
      ← hAJ w hw]
    abel
  set D := fderiv ℂ (riemannTheta m.periodMatrix) e'
  have hd : HasDerivAt ψ (D (fun j => (m.normalizedBasis j).1 i w₁)) w₁ := by
    have hV : HasDerivAt (fun w => e' + F w - F w₁) (fun j => (m.normalizedBasis j).1 i w₁) w₁ :=
      ((hF w₁ (Metric.mem_ball_self hr)).const_add e').sub_const _
    have hD : HasFDerivAt (riemannTheta m.periodMatrix) D (e' + F w₁ - F w₁) := by
      rw [add_sub_cancel_right]
      exact ((riemannTheta_differentiable m.isSiegel.2) e').hasFDerivAt
    exact hD.comp_hasDerivAt w₁ hV
  have hd0 : HasDerivAt ψ 0 w₁ := by
    refine (hasDerivAt_const w₁ (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds w₁ hr] with w hw
    exact hψ0 w hw
  change (zetaForm m D).1 i w₁ = 0
  rw [zetaForm_apply]
  exact hd.unique hd0

end NondegChainMarking

/-! ### Linear algebra: Cramer's rule for the determinant of point values -/

/-- The matrix `(ω'_a(P_l))_{a,l}`. -/
def evalMatrix (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) (P : Fin (genus S) → M) :
    Matrix (Fin (genus S)) (Fin (genus S)) ℂ :=
  Matrix.of fun a l => evalForm (S := S) (P l) (ω' a)

theorem evalMatrix_update (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (P : Fin (genus S) → M) (k : Fin (genus S)) (x : M) :
    evalMatrix ω' (Function.update P k x) =
      (evalMatrix ω' P).updateCol k (fun a => evalForm (S := S) x (ω' a)) := by
  ext a l
  by_cases hl : l = k
  · subst hl; simp [evalMatrix]
  · simp [evalMatrix, hl]

theorem evalForm_eq_dotProduct (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (ζ : holForms S) (x : M) :
    evalForm (S := S) x ζ = ω'.repr ζ ⬝ᵥ fun a => evalForm (S := S) x (ω' a) := by
  have := congrArg (evalForm (S := S) x) (ω'.sum_repr ζ)
  rw [map_sum] at this
  simp only [map_smul, smul_eq_mul] at this
  rw [← this]
  rfl

/-- **Cramer**: if `ζ` vanishes at `P_l` for all `l ≠ k` and `det(ω'_a(P_l)) ≠ 0`, then
`ζ(x) = λ · det(ω'_a(P[k ↦ x]_l))` for every `x`, with `λ = ζ(P_k) / det(ω'_a(P_l))`. -/
theorem zeta_eq_smul_det (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (P : Fin (genus S) → M) (k : Fin (genus S)) (hdet : (evalMatrix ω' P).det ≠ 0)
    (ζ : holForms S) (hζ : ∀ l, l ≠ k → evalForm (S := S) (P l) ζ = 0) (x : M) :
    evalForm (S := S) x ζ = evalForm (S := S) (P k) ζ / (evalMatrix ω' P).det *
      (evalMatrix ω' (Function.update P k x)).det := by
  set A := evalMatrix ω' P
  set c := ω'.repr ζ
  set μ := evalForm (S := S) (P k) ζ
  have hcol : ∀ l, c ᵥ* A ⬝ᵥ Pi.single l 1 = evalForm (S := S) (P l) ζ := by
    intro l
    rw [dotProduct_single, mul_one, evalForm_eq_dotProduct ω' ζ (P l)]
    simp only [vecMul, dotProduct, A, evalMatrix, Matrix.of_apply, c]
  have hvA : c ᵥ* A = Pi.single k μ := by
    funext l
    have := hcol l
    rw [dotProduct_single, mul_one] at this
    rw [this]
    by_cases hl : l = k
    · subst hl; simp [μ]
    · rw [hζ l hl, Pi.single_eq_of_ne hl]
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hc : c = Pi.single k μ ᵥ* A⁻¹ := by
    rw [← hvA, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
  have hdetu : (A.updateCol k (fun a => evalForm (S := S) x (ω' a))).det =
      A.det * (A⁻¹ *ᵥ fun a => evalForm (S := S) x (ω' a)) k := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  rw [evalMatrix_update, hdetu, evalForm_eq_dotProduct ω' ζ x, hc, ← dotProduct_mulVec,
    single_dotProduct]
  field_simp

/-! ### Pair products -/

theorem pairProd_split {n : ℕ} {G : M → M → ℝ} (hsym : ∀ p q, G p q = G q p) (R : Fin n → M)
    (k : Fin n) :
    pairProd G R = (∏ j ∈ Finset.univ.erase k, G (R j) (R k)) *
      ∏ j ∈ Finset.univ.erase k, ∏ l ∈ (Finset.Ioi j).erase k, G (R j) (R l) := by
  unfold pairProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have h1 : ∀ j ∈ Finset.univ.erase k, ∏ l ∈ Finset.Ioi j, G (R j) (R l) =
      (if j < k then G (R j) (R k) else 1) * ∏ l ∈ (Finset.Ioi j).erase k, G (R j) (R l) := by
    intro j _
    by_cases hjk : j < k
    · rw [if_pos hjk]
      exact (Finset.mul_prod_erase (Finset.Ioi j) (fun l => G (R j) (R l))
        (Finset.mem_Ioi.2 hjk)).symm
    · rw [if_neg hjk, one_mul, Finset.erase_eq_of_notMem (by simpa using hjk)]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  have h2 : ∏ j ∈ Finset.univ.erase k, (if j < k then G (R j) (R k) else 1) =
      ∏ j ∈ (Finset.univ.erase k).filter (fun j => j < k), G (R j) (R k) := by
    rw [Finset.prod_filter]
  have h3 : ∏ l ∈ Finset.Ioi k, G (R k) (R l) =
      ∏ j ∈ (Finset.univ.erase k).filter (fun j => ¬ j < k), G (R j) (R k) := by
    have : (Finset.univ.erase k).filter (fun j => ¬ j < k) = Finset.Ioi k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
        not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h2 (Ne.symm h1)
      · intro h; exact ⟨ne_of_gt h, h.le⟩
    rw [this]
    exact Finset.prod_congr rfl fun l _ => hsym _ _
  rw [h2, h3, mul_comm, Finset.prod_filter_mul_prod_filter_not]

theorem pairProd_rest_update {n : ℕ} (G : M → M → ℝ) (R : Fin n → M) (k : Fin n) (x : M) :
    ∏ j ∈ Finset.univ.erase k, ∏ l ∈ (Finset.Ioi j).erase k,
        G (Function.update R k x j) (Function.update R k x l) =
      ∏ j ∈ Finset.univ.erase k, ∏ l ∈ (Finset.Ioi j).erase k, G (R j) (R l) := by
  refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hl)]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- **Faltings' ratio** `‖θ‖(ΣP − Q) / R(P, Q)`, `R = ‖det ω'_a(P_l)‖ Π_j G(P_j, Q) / Π_{j<l} G(P_j, P_l)`. -/
def faltingsRatio (h : RiemannClassical m p₀) (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (G : M → M → ℝ) (P : Fin (genus S) → M) (Q : M) : ℝ :=
  thetaNormPic h P Q * pairProd G P / (detNormG ω' G P * ∏ j, G (P j) Q)

/-- Good configurations: distinct points, `det(ω'_a(P_l)) ≠ 0`, `θ(ΣP − ·) ≢ 0`. -/
def GoodConfig (h : RiemannClassical m p₀) (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (P : Fin (genus S) → M) : Prop :=
  Function.Injective P ∧ (evalMatrix ω' P).det ≠ 0 ∧ ∃ Q₀, thetaNormPic h P Q₀ ≠ 0

private theorem ratio_algebra {t a W d r Rr Gq E l : ℝ} (hd : d ≠ 0) (hr : r ≠ 0) (hRr : Rr ≠ 0)
    (hGq : Gq ≠ 0) (hta : t * a = E * (l * d) * r) :
    t * Gq * (a * W) / (d * (r * Rr) * Gq) = E * l * W / Rr := by
  rw [show t * Gq * (a * W) = (t * a) * W * Gq by ring, hta]
  field_simp

/-- **The `P`-step** (Faltings p.402): moving one point `P_k` between good configurations does not
change Faltings' ratio (for any admissible `Q`, `Q'`). -/
theorem faltingsRatio_update [Nonempty M] (h : RiemannClassical m p₀)
    (hV : RiemannVanishingMult h) {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) (P : Fin (genus S) → M)
    (hP : GoodConfig h ω' P) (k : Fin (genus S)) (x : M)
    (hP' : GoodConfig h ω' (Function.update P k x)) (Q Q' : M) (hQ : ∀ j, Q ≠ P j)
    (hQ' : ∀ j, Q' ≠ Function.update P k x j) :
    faltingsRatio h ω' G P Q = faltingsRatio h ω' G (Function.update P k x) Q' := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  set P' := Function.update P k x with hP'def
  obtain ⟨t, -, ht⟩ := thetaGreen_Q_const h hV hG hg P hP.1 hP.2.2
  obtain ⟨t', -, ht'⟩ := thetaGreen_Q_const h hV hG hg P' hP'.1 hP'.2.2
  obtain ⟨e', he'⟩ := Jac.mk_surjective m.periodMatrix
    (m.ajSum p₀ P - m.abelJacobi p₀ (P k) + riemannConstant h)
  have he'' : Jac.mk _ e' = m.ajSum p₀ P' - m.abelJacobi p₀ (P' k) + riemannConstant h := by
    rw [he', hP'def, ajSum_update, Function.update_self]
    abel
  have hθe' : riemannTheta m.periodMatrix e' = 0 := by
    rw [← mk_mem_thetaDivisor_iff m.isSiegel.1, riemannConstant_spec h, he']
    obtain ⟨R', hR'⟩ := exists_ajSum_sub m p₀ hg P k
    exact ⟨R', by rw [hR']⟩
  set ζ := zetaForm m (fderiv ℂ (riemannTheta m.periodMatrix) e')
  have hvan : ∀ l, l ≠ k → evalForm (S := S) (P l) ζ = 0 := fun l hl =>
    zetaForm_vanish h hg P k he' l hl
  have hLA := zeta_eq_smul_det ω' P k hP.2.1 ζ hvan
  set lam := evalForm (S := S) (P k) ζ / (evalMatrix ω' P).det
  have hζk : evalForm (S := S) (P k) ζ = lam * (evalMatrix ω' P).det := by
    have := hLA (P k)
    rwa [Function.update_eq_self] at this
  have hζx : evalForm (S := S) x ζ = lam * (evalMatrix ω' P').det := hLA x
  have lim1 := limit_at_point h hG P hP.1 k he' hθe' ht
  have lim2 := limit_at_point h hG P' hP'.1 k he'' hθe' ht'
  have hP'k : P' k = x := Function.update_self _ _ _
  have hP'j : ∀ j ∈ Finset.univ.erase k, P' j = P j := fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [hP'k, Finset.prod_congr rfl fun j hj => by rw [hP'j j hj]] at lim2
  rw [hζk, norm_mul] at lim1
  rw [hζx, norm_mul] at lim2
  -- unfold the ratios
  have hGq : (∏ j, G (P j) Q) ≠ 0 := (Finset.prod_pos fun j _ => hG.pos _ _ (hQ j)).ne'
  have hGq' : (∏ j, G (P' j) Q') ≠ 0 := (Finset.prod_pos fun j _ => hG.pos _ _ (hQ' j)).ne'
  have hρ : ∀ p, resNorm (S := S) G p ≠ 0 := fun p => (hG.resNorm_pos p).ne'
  have hRr : (∏ l ∈ Finset.univ.erase k, resNorm (S := S) G (P l)) ≠ 0 :=
    (Finset.prod_pos fun l _ => hG.resNorm_pos _).ne'
  have hρ' : ∏ l ∈ Finset.univ.erase k, resNorm (S := S) G (P' l) =
      ∏ l ∈ Finset.univ.erase k, resNorm (S := S) G (P l) :=
    Finset.prod_congr rfl fun l hl => by rw [hP'j l hl]
  have hW := pairProd_rest_update G P k x
  have hGx : ∏ j ∈ Finset.univ.erase k, G (P' j) x = ∏ j ∈ Finset.univ.erase k, G (P j) x :=
    Finset.prod_congr rfl fun j hj => by rw [hP'j j hj]
  have hsplitρ : ∀ R : Fin (genus S) → M, ∏ l, resNorm (S := S) G (R l) =
      resNorm (S := S) G (R k) * ∏ l ∈ Finset.univ.erase k, resNorm (S := S) G (R l) :=
    fun R => (Finset.mul_prod_erase Finset.univ (fun l => resNorm (S := S) G (R l))
      (Finset.mem_univ k)).symm
  have e1 : faltingsRatio h ω' G P Q =
      t * (∏ j, G (P j) Q) * ((∏ j ∈ Finset.univ.erase k, G (P j) (P k)) *
        ∏ j ∈ Finset.univ.erase k, ∏ l ∈ (Finset.Ioi j).erase k, G (P j) (P l)) /
      (‖(evalMatrix ω' P).det‖ * (resNorm (S := S) G (P k) *
        ∏ l ∈ Finset.univ.erase k, resNorm (S := S) G (P l)) * ∏ j, G (P j) Q) := by
    unfold faltingsRatio detNormG
    rw [ht Q hQ, pairProd_split hG.symm P k, hsplitρ P]
    rfl
  have e2 : faltingsRatio h ω' G P' Q' =
      t' * (∏ j, G (P' j) Q') * ((∏ j ∈ Finset.univ.erase k, G (P j) x) *
        ∏ j ∈ Finset.univ.erase k, ∏ l ∈ (Finset.Ioi j).erase k, G (P j) (P l)) /
      (‖(evalMatrix ω' P').det‖ * (resNorm (S := S) G x *
        ∏ l ∈ Finset.univ.erase k, resNorm (S := S) G (P l)) * ∏ j, G (P' j) Q') := by
    unfold faltingsRatio detNormG
    rw [ht' Q' hQ', pairProd_split hG.symm P' k, hsplitρ P', hρ', hP'k, hGx, hW]
    rfl
  rw [e1, e2, ratio_algebra (norm_ne_zero_iff.2 hP.2.1) (hρ _) hRr hGq lim1,
    ratio_algebra (norm_ne_zero_iff.2 hP'.2.1) (hρ _) hRr hGq' lim2]

end NondegChainMarking

end ArithCoh.Theta
