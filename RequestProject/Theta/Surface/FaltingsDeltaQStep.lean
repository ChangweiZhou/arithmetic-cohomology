module

public import RequestProject.Theta.Surface.FaltingsThetaVanishing
public import RequestProject.Theta.Surface.HarmonicConstant
public import RequestProject.Theta.Surface.AbelJacobiCurvature

/-!
# D04 cut, the `Q`-step: `‖θ‖(P₁ + … + P_g − Q) / Π_j G(P_j, Q)` does not depend on `Q`

Faltings p.402. For a Green kernel `G` on a compact connected surface whose curvature is the
Bergman form `(1/g) · (Y⁻¹-form on ω(z))` (the abstract interface `ThetaGreenKernel`; on `X_σ` it is
`G_{μ_Ar}`), and `P₁, …, P_g` distinct with `θ(ΣP − ·) ≢ 0`:

* off `{P_j}` the function `log ‖θ‖(ΣP − Q) − Σ_j log G(P_j, Q)` is harmonic in `Q`
  (θ curvature `laplacian_log_thetaNorm_comp` against `g` Green curvatures);
* by `RiemannVanishingMult` (with Riemann's theorem for the zeros at the `P_j`), the zero divisor
  of `Q ↦ θ(ΣP − Q)` is exactly `P₁ + … + P_g`, each simple, so the singularities cancel against
  the logarithmic poles of the `G(P_j, ·)`;
* a function harmonic in local charts on a compact connected surface is constant.

Main result: **`NondegChainMarking.thetaGreen_Q_const`**.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

/-! ### Analytic helpers -/

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem thetaWeight_neg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaWeight Ω (-z) = thetaWeight Ω z := by
  have : imVec (-z) = -imVec z := by funext i; simp [imVec]
  simp [thetaWeight, this, mulVec_neg]

theorem thetaNorm_neg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : thetaNorm Ω (-z) = thetaNorm Ω z := by
  simp only [thetaNorm, thetaWeight_neg, riemannTheta_neg]

theorem thetaNormJac_neg (Ω : Matrix ι ι ℂ) [Fact (IsSiegel Ω)] (x : Jac Ω) :
    thetaNormJac Ω (-x) = thetaNormJac Ω x := by
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
  rw [← map_neg, thetaNormJac_mk, thetaNormJac_mk, thetaNorm_neg]

theorem thetaWeight_eq_sum (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaWeight Ω z = ∑ c, ∑ d, (z c).im * ((imMat Ω)⁻¹ c d * (z d).im) := by
  simp [thetaWeight, imVec, dotProduct, mulVec, Finset.mul_sum]

theorem contDiff_thetaWeight (Ω : Matrix ι ι ℂ) : ContDiff ℝ ∞ (thetaWeight Ω) := by
  have him : ∀ c, ContDiff ℝ ∞ (fun z : ι → ℂ => (z c).im) := fun c =>
    (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) c)).contDiff
  rw [show thetaWeight Ω = fun z => ∑ c, ∑ d, (z c).im * ((imMat Ω)⁻¹ c d * (z d).im) from
    funext (thetaWeight_eq_sum Ω)]
  exact ContDiff.sum fun c _ => ContDiff.sum fun d _ => (him c).mul (contDiff_const.mul (him d))

theorem contDiffAt_log_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h0 : f z ≠ 0) : ContDiffAt ℝ ∞ (fun w => Real.log ‖f w‖) z := by
  have hf' : ContDiffAt ℝ ∞ f z := (hf.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hn : ContDiffAt ℝ ∞ (fun w => ‖f w‖) z := (contDiffAt_norm ℝ h0).comp z hf'
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h0)).comp z hn

theorem log_thetaNorm_eq {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {z : ι → ℂ}
    (hz : riemannTheta Ω z ≠ 0) :
    Real.log (thetaNorm Ω z) = Real.log ((imMat Ω).det ^ (1 / 4 : ℝ)) +
      (-Real.pi * thetaWeight Ω z) + Real.log ‖riemannTheta Ω z‖ := by
  have hd : 0 < (imMat Ω).det ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΩ.2.det_pos _
  rw [thetaNorm, Real.log_mul (mul_pos hd (Real.exp_pos _)).ne' (norm_ne_zero_iff.2 hz),
    Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem analyticAt_riemannTheta_comp {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {V : ℂ → ι → ℂ}
    {w₀ : ℂ} (hV : AnalyticAt ℂ V w₀) : AnalyticAt ℂ (fun w => riemannTheta Ω (V w)) w₀ := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hV.eventually_analyticAt] with w hw
  exact (riemannTheta_differentiable hΩ.2 (V w)).comp w hw.differentiableAt

/-- `w ↦ log ‖1‖(V w)` is smooth where `θ(V w) ≠ 0`, for holomorphic `V`. -/
theorem contDiffAt_log_thetaNorm_comp {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {V : ℂ → ι → ℂ}
    {w₀ : ℂ} (hV : AnalyticAt ℂ V w₀) (h0 : riemannTheta Ω (V w₀) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => Real.log (thetaNorm Ω (V w))) w₀ := by
  have hθ := analyticAt_riemannTheta_comp hΩ hV
  have hne : ∀ᶠ w in 𝓝 w₀, riemannTheta Ω (V w) ≠ 0 :=
    hθ.continuousAt.eventually_ne h0
  have hV' : ContDiffAt ℝ ∞ V w₀ := (hV.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hW : ContDiffAt ℝ ∞ (fun w => thetaWeight Ω (V w)) w₀ :=
    (contDiff_thetaWeight Ω).contDiffAt.comp w₀ hV'
  have hsum : ContDiffAt ℝ ∞ (fun w => Real.log ((imMat Ω).det ^ (1 / 4 : ℝ)) +
      (-Real.pi * thetaWeight Ω (V w)) + Real.log ‖riemannTheta Ω (V w)‖) w₀ :=
    (contDiffAt_const.add (contDiffAt_const.mul hW)).add
      (contDiffAt_log_norm_of_analyticAt hθ h0)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hne] with w hw
  exact log_thetaNorm_eq hΩ hw

theorem laplacian_comp_add_left (f : ℂ → ℝ) (z t : ℂ) :
    Δ (fun s => f (z + s)) t = Δ f (z + t) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_left']

/-- The Laplacian of a function `C²` at `x` is continuous at `x`. -/
theorem continuousAt_laplacian {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (Δ f) x := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have h := hf.continuousAt_iteratedFDeriv (k := 2) le_rfl
  exact ((continuous_eval_const _).continuousAt.comp h).add
    ((continuous_eval_const _).continuousAt.comp h)

/-- If `f` is `C²` at `x` and `Δ f = 0` on a punctured neighbourhood of `x`, then `f` is
harmonic at `x`. -/
theorem harmonicAt_of_punctured {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (h0 : ∀ᶠ w in 𝓝[≠] x, Δ f w = 0) : HarmonicAt f x := by
  have hc := continuousAt_laplacian hf
  have hx : Δ f x = 0 := by
    have ht : Tendsto (Δ f) (𝓝[≠] x) (𝓝 (Δ f x)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h0.mono fun w hw => hw.symm))
  refine ⟨hf, ?_⟩
  have h1 : ∀ᶠ w in 𝓝 x, w ≠ x → Δ f w = 0 := eventually_nhdsWithin_iff.1 h0
  filter_upwards [h1] with w hw
  by_cases hwx : w = x
  · subst hwx; exact hx
  · exact hw hwx

theorem laplacian_sub_of {f g : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun w => f w - g w) x = Δ f x - Δ g x := by
  have e : (fun w => f w - g w) = f + fun y => (-1 : ℝ) • g y := by
    funext w; simp [sub_eq_add_neg]
  rw [e, hf.laplacian_add (hg.const_smul (-1 : ℝ)),
    show (fun y => (-1 : ℝ) • g y) = (-1 : ℝ) • g from rfl, laplacian_smul _ hg]
  simp [sub_eq_add_neg]

theorem laplacian_finset_sum_at {ι' : Type*} (s : Finset ι') (f : ι' → ℂ → ℝ) {x : ℂ}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x) :
    Δ (fun w => ∑ j ∈ s, f j w) x = ∑ j ∈ s, Δ (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [laplacian_eq_iteratedFDeriv_complexPlane]
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have e : (fun w => ∑ j ∈ insert a s, f j w) = f a + fun w => ∑ j ∈ s, f j w := by
      funext w; simp [Finset.sum_insert ha]
    rw [e, (hf a (Finset.mem_insert_self a s)).laplacian_add
      (ContDiffAt.sum fun j hj => hs j hj), ih hs, Finset.sum_insert ha]

end Helpers

/-! ### The surface -/

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

/-- The Bergman form `ᵗ(Re ω) Y⁻¹ (Re ω) + ᵗ(Im ω) Y⁻¹ (Im ω)` of the A-normalised basis in the
chart `i` (`= Σ_a |ω_a^{ON}(z)|²` for an orthonormal basis, `formInner_normalizedBasis`). -/
def bergmanForm (m : NondegChainMarking S κ) (i : S.ι) (z : ℂ) : ℝ :=
  thetaBil m.periodMatrix (fun j => ((m.normalizedBasis j).1 i z).re)
      (fun j => ((m.normalizedBasis j).1 i z).re) +
    thetaBil m.periodMatrix (fun j => ((m.normalizedBasis j).1 i z).im)
      (fun j => ((m.normalizedBasis j).1 i z).im)

/-- **Interface: a Green kernel with Bergman curvature** (`G p q`, pole `p`): positive off the
pole, symmetric, smooth off the pole with `Δ log G(p, ·) = −(2π/g)·(Bergman form)` in every chart,
and `log G(p, ·) = log |w − w(p)| + smooth` at the pole. On `X_σ`: `G_{μ_Ar}`. -/
structure ThetaGreenKernel (m : NondegChainMarking S κ) (G : M → M → ℝ) : Prop where
  pos : ∀ p q, q ≠ p → 0 < G p q
  symm : ∀ p q, G p q = G q p
  smooth : ∀ p (i : S.ι) z, z ∈ (S.chart i).target → (S.chart i).symm z ≠ p →
    ContDiffAt ℝ ∞ (fun w => Real.log (G p ((S.chart i).symm w))) z
  laplacian : ∀ p (i : S.ι) z, z ∈ (S.chart i).target → (S.chart i).symm z ≠ p →
    Δ (fun w => Real.log (G p ((S.chart i).symm w))) z =
      -(2 * Real.pi / genus S) * m.bergmanForm i z
  pole : ∀ p (i : S.ι), p ∈ (S.chart i).source → ∃ s : ℂ → ℝ, ContDiffAt ℝ ∞ s (S.chart i p) ∧
    ∀ᶠ w in 𝓝[≠] (S.chart i p),
      Real.log (G p ((S.chart i).symm w)) = Real.log ‖w - S.chart i p‖ + s w

variable {m : NondegChainMarking S κ} {p₀ : M}

theorem thetaNormPic_eq_sub (h : RiemannClassical m p₀) (P : Fin (genus S) → M) {e : κ → ℂ}
    (he : Jac.mk _ e = m.ajSum p₀ P + riemannConstant h) (Q : M) :
    letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
    thetaNormPic h P Q = thetaNormJac m.periodMatrix (m.abelJacobi p₀ Q - Jac.mk _ e) := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  rw [thetaNormPic, ← thetaNormJac_neg, picToJac, he]
  congr 1
  abel

/-- `log ‖θ‖(ΣP − Q) − Σ_j log G(P_j, Q)`. -/
def qStepFun (h : RiemannClassical m p₀) (G : M → M → ℝ) (P : Fin (genus S) → M) (Q : M) : ℝ :=
  Real.log (thetaNormPic h P Q) - ∑ j, Real.log (G (P j) Q)

/-- In a chart, at a point `w` where `θ(V w) ≠ 0` for a local lift `V = AJ − e`:
the θ-part of `qStepFun` is smooth with Laplacian `−2π · Bergman`. -/
theorem thetaPart_good (h : RiemannClassical m p₀) (P : Fin (genus S) → M) {e : κ → ℂ}
    (he : Jac.mk _ e = m.ajSum p₀ P + riemannConstant h)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hθ : thetaNormPic h P ((S.chart i).symm z) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => Real.log (thetaNormPic h P ((S.chart i).symm w))) z ∧
      Δ (fun w => Real.log (thetaNormPic h P ((S.chart i).symm w))) z =
        -2 * Real.pi * m.bergmanForm i z := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  have hp : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
  have hcz : S.chart i ((S.chart i).symm z) = z := (S.chart i).right_inv hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target z hz
  have hball' : Metric.ball (S.chart i ((S.chart i).symm z)) r ⊆ (S.chart i).target := by
    rwa [hcz]
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hp hball'
  rw [hcz] at hF hAJ
  set V : ℂ → κ → ℂ := fun w => F w - e with hVdef
  have hFd : DifferentiableOn ℂ F (Metric.ball z r) := fun w hw =>
    (hF w hw).differentiableAt.differentiableWithinAt
  have hVa : AnalyticAt ℂ V z :=
    (hFd.analyticAt (Metric.ball_mem_nhds z hr)).sub analyticAt_const
  have hθV : ∀ w ∈ Metric.ball z r,
      thetaNormPic h P ((S.chart i).symm w) = thetaNorm m.periodMatrix (V w) := by
    intro w hw
    rw [thetaNormPic_eq_sub h P he, hAJ w hw, ← map_sub, thetaNormJac_mk]
  have hθ0 : riemannTheta m.periodMatrix (V z) ≠ 0 := by
    rw [hθV z (Metric.mem_ball_self hr)] at hθ
    exact fun h0 => hθ ((thetaNorm_eq_zero_iff m.isSiegel.2 _).2 h0)
  have hev1 : (fun w => Real.log (thetaNormPic h P ((S.chart i).symm w))) =ᶠ[𝓝 z]
      fun w => Real.log (thetaNorm m.periodMatrix (V w)) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    rw [hθV w hw]
  refine ⟨(contDiffAt_log_thetaNorm_comp m.isSiegel hVa hθ0).congr_of_eventuallyEq hev1, ?_⟩
  rw [(laplacian_congr_nhds hev1).self_of_nhds]
  have htr := laplacian_comp_add_left (fun w => Real.log (thetaNorm m.periodMatrix (V w))) z 0
  rw [add_zero] at htr
  rw [← htr]
  have hLa : AnalyticAt ℂ (fun t => V (z + t)) 0 :=
    hVa.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hθL : riemannTheta m.periodMatrix ((fun t => V (z + t)) 0) ≠ 0 := by
    simpa using hθ0
  have hderiv : deriv (fun t => V (z + t)) 0 = fun j => (m.normalizedBasis j).1 i z := by
    have h2 : HasDerivAt (fun t => F (z + t)) (fun j => (m.normalizedBasis j).1 i z) 0 := by
      have := (hF (z + 0) (show z + 0 ∈ Metric.ball z r by
        rw [add_zero]; exact Metric.mem_ball_self hr)).comp_const_add z 0
      simpa using this
    exact (h2.sub_const e).deriv
  rw [laplacian_log_thetaNorm_comp m.isSiegel hLa hθL, hderiv]
  rfl

/-- **The `Q`-step away from the bad points**: `qStepFun` is smooth and harmonic. -/
theorem qStep_good (h : RiemannClassical m p₀) {G : M → M → ℝ} (hG : ThetaGreenKernel m G)
    (hg : 0 < genus S) (P : Fin (genus S) → M) {e : κ → ℂ}
    (he : Jac.mk _ e = m.ajSum p₀ P + riemannConstant h)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) (hP : ∀ j, (S.chart i).symm z ≠ P j)
    (hθ : thetaNormPic h P ((S.chart i).symm z) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => qStepFun h G P ((S.chart i).symm w)) z ∧
      Δ (fun w => qStepFun h G P ((S.chart i).symm w)) z = 0 := by
  obtain ⟨hT, hTΔ⟩ := thetaPart_good h P he i hz hθ
  have hGs : ∀ j ∈ (Finset.univ : Finset (Fin (genus S))),
      ContDiffAt ℝ ∞ (fun w => Real.log (G (P j) ((S.chart i).symm w))) z :=
    fun j _ => hG.smooth _ i z hz (hP j)
  have hsum : ContDiffAt ℝ ∞ (fun w => ∑ j, Real.log (G (P j) ((S.chart i).symm w))) z :=
    ContDiffAt.sum hGs
  refine ⟨hT.sub hsum, ?_⟩
  change Δ (fun w => Real.log (thetaNormPic h P ((S.chart i).symm w)) -
    ∑ j, Real.log (G (P j) ((S.chart i).symm w))) z = 0
  rw [laplacian_sub_of (hT.of_le (by norm_cast)) (hsum.of_le (by norm_cast)),
    laplacian_finset_sum_at _ _ (fun j hj => (hGs j hj).of_le (by norm_cast)), hTΔ]
  simp only [fun j => hG.laplacian (P j) i z hz (hP j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hg' : (genus S : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp
  ring

/-- Removing one point from `P₁ + … + P_g`. -/
theorem exists_ajSum_sub (m : NondegChainMarking S κ) (p₀ : M) (hg : 0 < genus S)
    (R : Fin (genus S) → M) (l : Fin (genus S)) :
    ∃ R' : Fin (genus S - 1) → M, m.ajSum p₀ R - m.abelJacobi p₀ (R l) = m.ajSum p₀ R' := by
  have hn : genus S - 1 + 1 = genus S := Nat.sub_add_cancel hg
  let e := finCongr hn
  let l' := e.symm l
  refine ⟨fun a => R (e (l'.succAbove a)), ?_⟩
  unfold ajSum
  have h1 : ∑ x : Fin (genus S), m.abelJacobi p₀ (R x) =
      ∑ y : Fin (genus S - 1 + 1), m.abelJacobi p₀ (R (e y)) :=
    (e.sum_comp (fun x => m.abelJacobi p₀ (R x))).symm
  rw [h1, Fin.sum_univ_succAbove _ l']
  have : e l' = l := e.apply_symm_apply l
  rw [this]
  abel

/-- The lift used in the definition of `thetaPullbackOrderChain` is analytic at the point. -/
theorem IsAJLiftChain.analyticAt_theta_dq {m : NondegChainMarking S κ} {p₀ : M} {i : S.ι}
    {U : Set ℂ} {L : ℂ → κ → ℂ} (hL : m.IsAJLiftChain p₀ i U L) (e : κ → ℂ) {z : ℂ}
    (hz : z ∈ U) : AnalyticAt ℂ (fun w => riemannTheta m.periodMatrix (L w - e)) z :=
  analyticAt_riemannTheta_comp m.isSiegel
    ((hL.2.2.1.analyticAt (hL.1.mem_nhds hz)).sub analyticAt_const)

open scoped Classical in
/-- **Zeros of `Q ↦ θ(ΣP − Q)`** (Riemann's theorem and `RiemannVanishingMult`): for distinct
`P_j` with `θ(ΣP − ·) ≢ 0`, the zeros are exactly the `P_j`, each simple (order one on a local lift
in the chart `atlasChartIdx S (P j)`). -/
theorem thetaPic_zeros (h : RiemannClassical m p₀) (hV : RiemannVanishingMult h)
    (hg : 0 < genus S) (P : Fin (genus S) → M) (hP : Function.Injective P) {e : κ → ℂ}
    (he : Jac.mk _ e = m.ajSum p₀ P + riemannConstant h)
    (hθ : ∃ Q₀, thetaNormPic h P Q₀ ≠ 0) :
    (∀ Q, thetaNormPic h P Q = 0 ↔ ∃ j, Q = P j) ∧
    ∀ j, ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S (P j)) U L ∧
      S.chart (atlasChartIdx S (P j)) (P j) ∈ U ∧
      analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
        (S.chart (atlasChartIdx S (P j)) (P j)) = 1 := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  have hzero : ∀ j, thetaNormPic h P (P j) = 0 := by
    intro j
    rw [thetaNormPic_eq_zero_iff]
    exact exists_ajSum_sub m p₀ hg P j
  have hpic := thetaNormPic_eq_sub h P he
  have hex : ∃ p, m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix := by
    obtain ⟨Q₀, hQ₀⟩ := hθ
    refine ⟨Q₀, fun hmem => hQ₀ ?_⟩
    rw [hpic, thetaNormJac_eq_zero_iff]
    exact hmem
  obtain ⟨D, -, hord⟩ := hV e hex
  -- the set in the definition of the order is nonempty when the order is finite
  have hmemS : ∀ p (n : ℕ), m.thetaPullbackOrderChain p₀ e p = n →
      ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S p) U L ∧ S.chart (atlasChartIdx S p) p ∈ U ∧
        analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
          (S.chart (atlasChartIdx S p) p) = n := by
    intro p n hp
    unfold thetaPullbackOrderChain at hp
    set T := {n : ℕ∞ | ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S p) U L ∧
      S.chart (atlasChartIdx S p) p ∈ U ∧
      analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
        (S.chart (atlasChartIdx S p) p) = n} with hT
    have hne : T.Nonempty := by
      by_contra hT0
      rw [Set.not_nonempty_iff_eq_empty] at hT0
      rw [hT0, sInf_empty] at hp
      exact ENat.top_ne_coe n hp
    have hmem := csInf_mem hne
    rw [hp] at hmem
    exact hmem
  have hord0 : ∀ p, m.thetaPullbackOrderChain p₀ e p = 0 → thetaNormPic h P p ≠ 0 := by
    intro p hp
    obtain ⟨U, L, hL, hpU, hL0⟩ := hmemS p 0 (by simpa using hp)
    have hLa := hL.analyticAt_theta_dq e hpU
    have h0 : riemannTheta m.periodMatrix (L (S.chart (atlasChartIdx S p) p) - e) ≠ 0 := by
      have := analyticOrderAt_eq_zero.1 (by simpa using hL0)
      tauto
    intro hz
    apply h0
    have hsrc := mem_atlasChartIdx S p
    have hlift := hL.2.2.2 _ hpU
    rw [(S.chart (atlasChartIdx S p)).left_inv hsrc] at hlift
    rw [hpic, ← hlift, ← map_sub, thetaNormJac_mk,
      thetaNorm_eq_zero_iff m.isSiegel.2] at hz
    exact hz
  -- counting
  set c : Fin (genus S) → ℕ := fun j => (Finset.univ.filter fun l => D l = P j).card with hc
  have hc1 : ∀ j, 1 ≤ c j := by
    intro j
    by_contra h1
    have h0 : c j = 0 := by omega
    have := hord (P j)
    rw [show ((Finset.univ.filter fun l => D l = P j).card : ℕ∞) = 0 by
      exact_mod_cast h0] at this
    exact hord0 (P j) this (hzero j)
  have hdisj : (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (genus S))))
      fun j => Finset.univ.filter fun l => D l = P j) := by
    intro j _ j' _ hjj'
    refine Finset.disjoint_left.2 fun l hl hl' => hjj' (hP ?_)
    simp only [Finset.mem_filter] at hl hl'
    rw [← hl.2, ← hl'.2]
  have hcard := Finset.card_biUnion hdisj
  have hle : (Finset.univ.biUnion fun j => Finset.univ.filter fun l => D l = P j).card ≤
      genus S := by
    simpa using Finset.card_le_univ
      (Finset.univ.biUnion fun j => Finset.univ.filter fun l => D l = P j)
  have hsum_ge : genus S ≤ ∑ j, c j := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hc1 j
  have hsum_eq : ∑ j, c j = genus S := le_antisymm (hcard ▸ hle) hsum_ge
  have hc_eq : ∀ j, c j = 1 := by
    intro j
    by_contra hj
    have h2 : 2 ≤ c j := by have := hc1 j; omega
    have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
    have hrest : genus S - 1 ≤ ∑ x ∈ Finset.univ.erase j, c x := by
      have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ.erase j) => hc1 x
      simpa [Finset.card_erase_of_mem] using this
    omega
  have hunion : ∀ l, ∃ j, D l = P j := by
    have hU : (Finset.univ.biUnion fun j => Finset.univ.filter fun l => D l = P j) =
        Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard]
      simpa using hsum_eq
    intro l
    have : l ∈ (Finset.univ.biUnion fun j => Finset.univ.filter fun l => D l = P j) := by
      rw [hU]; exact Finset.mem_univ l
    simpa using this
  refine ⟨fun Q => ⟨fun hQ => ?_, ?_⟩, fun j => ?_⟩
  · by_contra hQP
    push_neg at hQP
    refine hord0 Q ?_ hQ
    rw [hord Q]
    have : (Finset.univ.filter fun l => D l = Q) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun l _ hl => ?_
      obtain ⟨j, hj⟩ := hunion l
      exact hQP j (hl ▸ hj)
    simp [this]
  · rintro ⟨j, rfl⟩
    exact hzero j
  · refine hmemS (P j) 1 ?_
    rw [hord (P j)]
    have := hc_eq j
    simp only [hc] at this
    rw [this]

/-- **The `Q`-step at a bad point `P_j`**: on a punctured neighbourhood of `P_j` (in the chart
`atlasChartIdx S (P j)`), `qStepFun` agrees with a function harmonic at `P_j` (the simple zero of
`θ` cancels the simple pole of `log G(P_j, ·)`). -/
theorem qStep_bad (h : RiemannClassical m p₀) (hV : RiemannVanishingMult h)
    {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (P : Fin (genus S) → M) (hP : Function.Injective P) {e : κ → ℂ}
    (he : Jac.mk _ e = m.ajSum p₀ P + riemannConstant h)
    (hθ : ∃ Q₀, thetaNormPic h P Q₀ ≠ 0) (j : Fin (genus S)) :
    ∃ v : ℂ → ℝ, HarmonicAt v (S.chart (atlasChartIdx S (P j)) (P j)) ∧
      ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S (P j)) (P j)),
        qStepFun h G P ((S.chart (atlasChartIdx S (P j))).symm w) = v w := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  obtain ⟨hzeros, hlift⟩ := thetaPic_zeros h hV hg P hP he hθ
  set i := atlasChartIdx S (P j)
  set φ := S.chart i
  set w₀ := φ (P j)
  have hsrc : P j ∈ φ.source := mem_atlasChartIdx S (P j)
  have hw₀t : w₀ ∈ φ.target := φ.map_source hsrc
  have hφw₀ : φ.symm w₀ = P j := φ.left_inv hsrc
  obtain ⟨U, L, hL, hw₀U, hord⟩ := hlift j
  have hLa := hL.analyticAt_theta_dq e hw₀U
  obtain ⟨k, hka, hk0, hfac⟩ := (hLa.analyticOrderAt_eq_natCast (n := 1)).1 (by simpa using hord)
  obtain ⟨s, hs, hspole⟩ := hG.pole (P j) i hsrc
  -- the regular function
  set c₀ := Real.log ((imMat m.periodMatrix).det ^ (1 / 4 : ℝ))
  let Wf : ℂ → ℝ := fun w => -Real.pi * thetaWeight m.periodMatrix (L w - e)
  let rest : ℂ → ℝ := fun w => ∑ l ∈ Finset.univ.erase j, Real.log (G (P l) (φ.symm w))
  let v : ℂ → ℝ := fun w => c₀ + Wf w + Real.log ‖k w‖ - s w - rest w
  have hLc : ContDiffAt ℝ ∞ (fun w => L w - e) w₀ :=
    (((hL.2.2.1.analyticAt (hL.1.mem_nhds hw₀U)).sub analyticAt_const).contDiffAt
      (n := ∞)).restrict_scalars ℝ
  have hWc : ContDiffAt ℝ ∞ Wf w₀ :=
    contDiffAt_const.mul ((contDiff_thetaWeight m.periodMatrix).contDiffAt.comp w₀ hLc)
  have hrestc : ContDiffAt ℝ ∞ rest w₀ := by
    refine ContDiffAt.sum fun l hl => hG.smooth (P l) i w₀ hw₀t ?_
    rw [hφw₀]
    exact fun hlj => (Finset.ne_of_mem_erase hl) (hP hlj).symm
  have hvc : ContDiffAt ℝ ∞ v w₀ :=
    (((contDiffAt_const.add hWc).add (contDiffAt_log_norm_of_analyticAt hka hk0)).sub hs).sub
      hrestc
  -- `qStepFun = v` on a punctured neighbourhood
  have hkne : ∀ᶠ w in 𝓝 w₀, k w ≠ 0 := hka.continuousAt.eventually_ne hk0
  have hφc : Tendsto φ.symm (𝓝 w₀) (𝓝 (P j)) := by
    have := φ.continuousAt_symm hw₀t
    rw [ContinuousAt, hφw₀] at this
    exact this
  have hothers : ∀ᶠ w in 𝓝 w₀, ∀ l, l ≠ j → φ.symm w ≠ P l := by
    have : ∀ l, l ≠ j → ∀ᶠ w in 𝓝 w₀, φ.symm w ≠ P l := fun l hl =>
      hφc.eventually (isOpen_compl_singleton.mem_nhds fun hh => hl (hP hh).symm)
    filter_upwards [Filter.eventually_all.2 fun l => (Filter.eventually_imp_distrib_left.2
      (this l))] with w hw l hl
    exact hw l hl
  have hgood : ∀ᶠ w in 𝓝[≠] w₀, w ∈ φ.target ∧ ∀ l, φ.symm w ≠ P l := by
    filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds hw₀t),
      nhdsWithin_le_nhds hothers, self_mem_nhdsWithin] with w hwt hwo hww₀
    refine ⟨hwt, fun l => ?_⟩
    by_cases hl : l = j
    · subst hl
      intro hh
      apply hww₀
      change w = w₀
      rw [← φ.right_inv hwt, hh]
    · exact hwo l hl
  have heq : ∀ᶠ w in 𝓝[≠] w₀, qStepFun h G P (φ.symm w) = v w := by
    filter_upwards [nhdsWithin_le_nhds (hL.1.mem_nhds hw₀U), nhdsWithin_le_nhds hfac,
      nhdsWithin_le_nhds hkne, hspole, self_mem_nhdsWithin] with w hwU hwf hwk hws hww₀
    change w ≠ w₀ at hww₀
    have hlw := hL.2.2.2 w hwU
    have hθw : thetaNormPic h P (φ.symm w) = thetaNorm m.periodMatrix (L w - e) := by
      rw [thetaNormPic_eq_sub h P he, ← hlw, ← map_sub, thetaNormJac_mk]
    have hsub : w - w₀ ≠ 0 := sub_ne_zero.2 hww₀
    have hθf : riemannTheta m.periodMatrix (L w - e) = (w - w₀) * k w := by
      simpa using hwf
    have hθ0 : riemannTheta m.periodMatrix (L w - e) ≠ 0 := by
      rw [hθf]; exact mul_ne_zero hsub hwk
    unfold qStepFun
    rw [hθw, log_thetaNorm_eq m.isSiegel hθ0, hθf, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 hsub) (norm_ne_zero_iff.2 hwk),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hws]
    simp only [v, Wf, rest]
    ring
  refine ⟨v, harmonicAt_of_punctured (hvc.of_le (by norm_cast)) ?_, heq⟩
  -- `Δ v = 0` on the punctured neighbourhood
  have hev2 : ∀ᶠ w in 𝓝 w₀, w ≠ w₀ →
      (w ∈ φ.target ∧ ∀ l, φ.symm w ≠ P l) ∧ qStepFun h G P (φ.symm w) = v w :=
    eventually_nhdsWithin_iff.1 (hgood.and heq)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds w₀ hr)]
    with w hww₀ hwb
  change w ≠ w₀ at hww₀
  obtain ⟨⟨hwt, hwP⟩, -⟩ := hball w hwb hww₀
  have hθw : thetaNormPic h P (φ.symm w) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := (hzeros _).1 h0
    exact hwP l hl
  have hloc : (fun w' => qStepFun h G P (φ.symm w')) =ᶠ[𝓝 w] v := by
    have hopen : IsOpen (Metric.ball w₀ r \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hwb, hww₀⟩] with w' hw'
    exact (hball w' hw'.1 hw'.2).2
  rw [← (laplacian_congr_nhds hloc).self_of_nhds]
  exact (qStep_good h hG hg P he i hwt hwP hθw).2

end NondegChainMarking

/-! ### Constancy -/

/-- **A function harmonic in the chosen chart at every point of a compact connected surface is
constant.** -/
theorem const_of_locallyHarmonic [Nonempty M] {u : M → ℝ}
    (hu : ∀ p, HarmonicAt (u ∘ (S.chart (atlasChartIdx S p)).symm)
      (S.chart (atlasChartIdx S p) p)) : ∃ c, ∀ p, u p = c := by
  have hcont : Continuous u := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hp := mem_atlasChartIdx S p
    have hev : (u ∘ (S.chart (atlasChartIdx S p)).symm) ∘ (S.chart (atlasChartIdx S p)) =ᶠ[𝓝 p]
        u := by
      filter_upwards [(S.chart (atlasChartIdx S p)).open_source.mem_nhds hp] with q hq
      simp [(S.chart (atlasChartIdx S p)).left_inv hq]
    refine ContinuousAt.congr ?_ hev
    exact (hu p).1.continuousAt.comp ((S.chart (atlasChartIdx S p)).continuousAt hp)
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨u q, fun p => ?_⟩
  set Z := {p | u p = u q}
  have hZc : IsClosed Z := isClosed_eq hcont continuous_const
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    set i := atlasChartIdx S x
    have hxi : x ∈ (S.chart i).source := mem_atlasChartIdx S x
    have hev : ∀ᶠ w in 𝓝 (S.chart i x), w ∈ (S.chart i).target ∧
        HarmonicAt (u ∘ (S.chart i).symm) w :=
      Filter.Eventually.and ((S.chart i).open_target.mem_nhds ((S.chart i).map_source hxi))
        (hu x).eventually
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨F, hFa, hFeq⟩ := harmonic_is_realOfHolomorphic (f := u ∘ (S.chart i).symm)
      (z := S.chart i x) (R := r) fun w hw => (hball w hw).2
    have hcx : (S.chart i).symm (S.chart i x) = x := (S.chart i).left_inv hxi
    have hmax : ∀ z ∈ Metric.ball (S.chart i x) r, (F z).re ≤ (F (S.chart i x)).re := by
      intro z hz
      have e1 : (F z).re = (u ∘ (S.chart i).symm) z := hFeq hz
      have e2 : (F (S.chart i x)).re = (u ∘ (S.chart i).symm) (S.chart i x) :=
        hFeq (Metric.mem_ball_self hr)
      rw [e1, e2]
      simp only [Function.comp_apply, hcx]
      have : u x = u q := hx
      rw [this]
      exact hq (mem_univ _)
    have hev' := re_eventually_eq_of_isLocalMax hr
      (fun z hz => (hFa z hz).differentiableAt) hmax
    have hev'' : ∀ᶠ z in 𝓝 (S.chart i x), z ∈ Metric.ball (S.chart i x) r ∧
        cexp (F z) = cexp (F (S.chart i x)) :=
      (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr)).and hev'
    have h1 : (S.chart i) ⁻¹' {z | z ∈ Metric.ball (S.chart i x) r ∧
        cexp (F z) = cexp (F (S.chart i x))} ∈ 𝓝 x := (S.chart i).continuousAt hxi hev''
    filter_upwards [h1, (S.chart i).open_source.mem_nhds hxi] with y hy hys
    obtain ⟨hyb, hye⟩ := hy
    have hre : (F (S.chart i y)).re = (F (S.chart i x)).re := by
      have := congrArg (fun w => Real.log ‖w‖) hye
      simpa only [Complex.norm_exp, Real.log_exp] using this
    have e1 : (F (S.chart i y)).re = (u ∘ (S.chart i).symm) (S.chart i y) := hFeq hyb
    have e2 : (F (S.chart i x)).re = (u ∘ (S.chart i).symm) (S.chart i x) :=
      hFeq (Metric.mem_ball_self hr)
    rw [e1, e2] at hre
    simp only [Function.comp_apply, (S.chart i).left_inv hys, hcx] at hre
    change u y = u q
    rw [hre]
    exact hx
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨q, rfl⟩
  have : p ∈ Z := hZ ▸ mem_univ p
  exact this

/-- **Constancy with removable singularities**: if `u` is harmonic (in the chosen charts) off a
finite set `F` and near each point of `F` agrees on a punctured neighbourhood with a function
harmonic at that point, then `u` is constant off `F`. -/
theorem const_of_harmonic_off_finite [Nonempty M] {u : M → ℝ} (F : Finset M)
    (hgood : ∀ p ∉ F, HarmonicAt (u ∘ (S.chart (atlasChartIdx S p)).symm)
      (S.chart (atlasChartIdx S p) p))
    (hbad : ∀ p ∈ F, ∃ v : ℂ → ℝ, HarmonicAt v (S.chart (atlasChartIdx S p) p) ∧
      ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S p) p),
        u ((S.chart (atlasChartIdx S p)).symm w) = v w) :
    ∃ c, ∀ p ∉ F, u p = c := by
  classical
  choose! v hvh hveq using hbad
  let ũ : M → ℝ := fun p => if p ∈ F then v p (S.chart (atlasChartIdx S p) p) else u p
  have hFc : ∀ p, IsClosed ((F.erase p : Set M)) := fun p => (F.erase p).finite_toSet.isClosed
  have key : ∀ p, HarmonicAt (ũ ∘ (S.chart (atlasChartIdx S p)).symm)
      (S.chart (atlasChartIdx S p) p) := by
    intro p
    set i := atlasChartIdx S p
    have hsrc : p ∈ (S.chart i).source := mem_atlasChartIdx S p
    have ht : S.chart i p ∈ (S.chart i).target := (S.chart i).map_source hsrc
    have hcp : (S.chart i).symm (S.chart i p) = p := (S.chart i).left_inv hsrc
    have hφc : Tendsto (S.chart i).symm (𝓝 (S.chart i p)) (𝓝 p) := by
      have := (S.chart i).continuousAt_symm ht
      rw [ContinuousAt, hcp] at this
      exact this
    have hoff : ∀ᶠ w in 𝓝 (S.chart i p), (S.chart i).symm w ∉ (F.erase p : Set M) :=
      hφc.eventually ((hFc p).isOpen_compl.mem_nhds (by simp))
    by_cases hp : p ∈ F
    · refine (harmonicAt_congr_nhds ?_).2 (hvh p hp)
      have h2 := eventually_nhdsWithin_iff.1 (hveq p hp)
      filter_upwards [hoff, h2, (S.chart i).open_target.mem_nhds ht] with w hw hw2 hwt
      by_cases hwp : w = S.chart i p
      · subst hwp
        simp only [Function.comp_apply, hcp, ũ, if_pos hp]
        rfl
      · have hne : (S.chart i).symm w ≠ p := by
          intro hh; apply hwp; rw [← hh, (S.chart i).right_inv hwt]
        have hnF : (S.chart i).symm w ∉ F := fun hF => hw (by simp [hne, hF])
        simp only [Function.comp_apply, ũ, if_neg hnF]
        exact hw2 hwp
    · refine (harmonicAt_congr_nhds ?_).2 (hgood p hp)
      filter_upwards [hoff] with w hw
      have hnF : (S.chart i).symm w ∉ F := by
        intro hF
        by_cases hwp : (S.chart i).symm w = p
        · exact hp (hwp ▸ hF)
        · exact hw (by simp [hwp, hF])
      simp only [Function.comp_apply, ũ, if_neg hnF]
      rfl
  obtain ⟨c, hc⟩ := const_of_locallyHarmonic (S := S) key
  refine ⟨c, fun p hp => ?_⟩
  have := hc p
  simp only [ũ, if_neg hp] at this
  exact this

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- **The `Q`-step** (Faltings p.402): for distinct `P₁, …, P_g` with `θ(ΣP − ·) ≢ 0`,
`‖θ‖(ΣP − Q) = c · Π_j G(P_j, Q)` for all `Q ∉ {P_j}`, with a constant `c > 0`. -/
theorem thetaGreen_Q_const [Nonempty M] (h : RiemannClassical m p₀) (hV : RiemannVanishingMult h)
    {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (hg : 0 < genus S)
    (P : Fin (genus S) → M) (hP : Function.Injective P)
    (hθ : ∃ Q₀, thetaNormPic h P Q₀ ≠ 0) :
    ∃ c, 0 < c ∧ ∀ Q, (∀ j, Q ≠ P j) → thetaNormPic h P Q = c * ∏ j, G (P j) Q := by
  classical
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  obtain ⟨e, he⟩ := Jac.mk_surjective m.periodMatrix (m.ajSum p₀ P + riemannConstant h)
  have hzeros := (thetaPic_zeros h hV hg P hP he hθ).1
  have hgood : ∀ p ∉ Finset.univ.image P, HarmonicAt (qStepFun h G P ∘ (S.chart (atlasChartIdx S p)).symm)
      (S.chart (atlasChartIdx S p) p) := by
    intro p hp
    have hpP : ∀ j, p ≠ P j := by
      intro j hj; apply hp; rw [hj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    set i := atlasChartIdx S p
    have hsrc : p ∈ (S.chart i).source := mem_atlasChartIdx S p
    have ht : S.chart i p ∈ (S.chart i).target := (S.chart i).map_source hsrc
    have hcp : (S.chart i).symm (S.chart i p) = p := (S.chart i).left_inv hsrc
    have hφc : Tendsto (S.chart i).symm (𝓝 (S.chart i p)) (𝓝 p) := by
      have := (S.chart i).continuousAt_symm ht
      rw [ContinuousAt, hcp] at this
      exact this
    have hFc : IsClosed ((Finset.univ.image P : Finset M) : Set M) :=
      (Finset.univ.image P).finite_toSet.isClosed
    have hoff : ∀ᶠ w in 𝓝 (S.chart i p), w ∈ (S.chart i).target ∧
        ∀ j, (S.chart i).symm w ≠ P j := by
      filter_upwards [(S.chart i).open_target.mem_nhds ht,
        hφc.eventually (hFc.isOpen_compl.mem_nhds (by simpa using hp))] with w hwt hw
      refine ⟨hwt, fun j hj => hw ?_⟩
      simp [hj]
    have hgoodw : ∀ᶠ w in 𝓝 (S.chart i p),
        ContDiffAt ℝ ∞ (fun w => qStepFun h G P ((S.chart i).symm w)) w ∧
        Δ (fun w => qStepFun h G P ((S.chart i).symm w)) w = 0 := by
      filter_upwards [hoff] with w ⟨hwt, hwP⟩
      refine qStep_good h hG hg P he i hwt hwP fun h0 => ?_
      obtain ⟨j, hj⟩ := (hzeros _).1 h0
      exact hwP j hj
    refine ⟨(hgoodw.self_of_nhds.1).of_le (by norm_cast), ?_⟩
    filter_upwards [hgoodw] with w hw
    exact hw.2
  have hbad : ∀ p ∈ Finset.univ.image P, ∃ v : ℂ → ℝ, HarmonicAt v (S.chart (atlasChartIdx S p) p) ∧
      ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S p) p),
      qStepFun h G P ((S.chart (atlasChartIdx S p)).symm w) = v w := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    exact qStep_bad h hV hG hg P hP he hθ j
  obtain ⟨c₀, hc₀⟩ := const_of_harmonic_off_finite (S := S) (u := qStepFun h G P)
    (Finset.univ.image P) hgood hbad
  refine ⟨Real.exp c₀, Real.exp_pos _, fun Q hQ => ?_⟩
  have hQF : Q ∉ Finset.univ.image P := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj => hQ j hj.symm
  have hu := hc₀ Q hQF
  have hθpos : 0 < thetaNormPic h P Q := lt_of_le_of_ne (thetaNormPic_nonneg h P Q)
    fun h0 => by obtain ⟨j, hj⟩ := (hzeros Q).1 h0.symm; exact hQ j hj
  have hGpos : ∀ j, 0 < G (P j) Q := fun j => hG.pos _ _ (hQ j)
  unfold qStepFun at hu
  rw [← Real.exp_log hθpos, show Real.log (thetaNormPic h P Q) =
    c₀ + ∑ j, Real.log (G (P j) Q) by linarith, Real.exp_add, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ => Real.exp_log (hGpos j)

end NondegChainMarking

end ArithCoh.Theta
