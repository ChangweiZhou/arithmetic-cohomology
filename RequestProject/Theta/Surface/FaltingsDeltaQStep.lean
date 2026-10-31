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
theorem IsAJLiftChain.analyticAt_theta {m : NondegChainMarking S κ} {p₀ : M} {i : S.ι}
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
    have hLa := hL.analyticAt_theta e hpU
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

end NondegChainMarking

end ArithCoh.Theta
