module

public import RequestProject.Theta.Support.RiemannZeroDisc
public import RequestProject.Theta.Support.RiemannDegreeAux
public import RequestProject.Theta.Support.RiemannPlanarParts

/-!
# Riemann's theorem, layer R6 (local analysis): `G_k`, the cutoff `ψ` and `F_k = ψ G_k`

Plan step R6 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `localDbar_congr`, `localDbar_eq_zero_of_holo`, `localDbar_add`, `localDbar_sub`,
  `localDbar_const_mul`, `localDbar_finset_sum`, `localDbar_const`: `∂̄` calculus;
* `exists_lift_nonzero`: off the zeros, a lift with `θ(L − e) ≠ 0` on a disc;
* `eventuallyEq_G_comp`: there `G_u ∘ φ⁻¹ = thetaLogDerivCorr Ω (L − e) u`;
* **`contDiffAt_G_comp`**: `G_u` is smooth off the zeros;
* **`localDbar_G_comp`**: `∂̄(G_k ∘ φ⁻¹) = 2πi (i/2) Σ_l (Y⁻¹)_{kl} conj ω_l` off the zeros.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter MeasureTheory
open scoped Topology Real ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface
open ArithCoh.Archimedean (localDbar dbarCoefficient dbarCoefficient_apply)

/-! ### `∂̄` calculus -/

theorem localDbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    localDbar f z = localDbar g z := by
  unfold ArithCoh.Archimedean.localDbar
  rw [h.fderiv_eq]

theorem localDbar_eq_zero_of_eventuallyEq_const {f : ℂ → ℂ} {z c : ℂ}
    (h : f =ᶠ[𝓝 z] fun _ => c) : localDbar f z = 0 := by
  rw [localDbar_congr h]
  simp [ArithCoh.Archimedean.localDbar]

/-- `∂̄ f = 0` for complex-differentiable `f`. -/
theorem localDbar_eq_zero_of_holo {f : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ f z) : localDbar f z = 0 := by
  rw [ArithCoh.Archimedean.localDbar, (h.hasFDerivAt.restrictScalars ℝ).fderiv,
    dbarCoefficient_apply]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    rw [show (I : ℂ) = I • (1 : ℂ) by simp, map_smul, smul_eq_mul]; simp
  rw [this]
  ring_nf
  rw [I_sq]
  ring

theorem localDbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w + g w) z = localDbar f z + localDbar g z := by
  simp [ArithCoh.Archimedean.localDbar, fderiv_fun_add hf hg]
  ring

theorem localDbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w - g w) z = localDbar f z - localDbar g z := by
  simp [ArithCoh.Archimedean.localDbar, fderiv_fun_sub hf hg]
  ring

theorem localDbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    localDbar (fun w => c * f w) z = c * localDbar f z := by
  simp [ArithCoh.Archimedean.localDbar, fderiv_const_mul hf]

theorem localDbar_const_sub {f : ℂ → ℂ} {z : ℂ} (c : ℂ) :
    localDbar (fun w => c - f w) z = -localDbar f z := by
  simp [ArithCoh.Archimedean.localDbar, fderiv_const_sub]
  ring

theorem localDbar_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    localDbar (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, localDbar (f i) z := by
  simp [ArithCoh.Archimedean.localDbar, fderiv_fun_sum hf]

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- **Off the zeros, a lift with `θ(L − e) ≠ 0` on a disc.** -/
theorem exists_lift_nonzero (e : κ → ℂ) (j : S.ι) {z : ℂ} (hz : z ∈ (S.chart j).target)
    (hZ : (S.chart j).symm z ∉ m.thetaZeros p₀ e) :
    ∃ r > 0, ∃ L : ℂ → κ → ℂ, m.IsAJLiftChain p₀ j (Metric.ball z r) L ∧
      (∀ w ∈ Metric.ball z r, HasDerivAt L (fun l => (m.normalizedBasis l).1 j w) w) ∧
      ∀ w ∈ Metric.ball z r, riemannTheta m.periodMatrix (L w - e) ≠ 0 := by
  obtain ⟨r₀, hr₀, L, hL, hLd⟩ := m.exists_isAJLiftChain_ball p₀ j hz
  have hθz : riemannTheta m.periodMatrix (L z - e) ≠ 0 := by
    rw [Ne, hL.theta_eq_zero_iff e (Metric.mem_ball_self hr₀)]; exact hZ
  have hcont : ContinuousAt (fun w => riemannTheta m.periodMatrix (L w - e)) z :=
    (riemannTheta_continuous m.isSiegel.2).continuousAt.comp
      ((hLd z (Metric.mem_ball_self hr₀)).continuousAt.sub continuousAt_const)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_ne hθz)
  set r := min r₀ ε
  have hsub : Metric.ball z r ⊆ Metric.ball z r₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub' : Metric.ball z r ⊆ Metric.ball z ε := Metric.ball_subset_ball (min_le_right _ _)
  exact ⟨r, lt_min hr₀ hε, L, ⟨Metric.isOpen_ball, hsub.trans hL.subset_target,
      hL.differentiableOn.mono hsub, fun w hw => hL.mk_eq (hsub hw)⟩,
    fun w hw => hLd w (hsub hw), fun w hw => hball w (hsub' hw)⟩

theorem eventuallyEq_G_comp (e u : κ → ℂ) {j : S.ι} {r : ℝ} {z : ℂ} (hr : 0 < r)
    {L : ℂ → κ → ℂ} (hL : m.IsAJLiftChain p₀ j (Metric.ball z r) L)
    (hθ : ∀ w ∈ Metric.ball z r, riemannTheta m.periodMatrix (L w - e) ≠ 0) :
    (fun w => m.corrLogDeriv p₀ e u ((S.chart j).symm w)) =ᶠ[𝓝 z]
      fun w => thetaLogDerivCorr m.periodMatrix (L w - e) u := by
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact hL.corrLogDeriv_eq e u hw (hθ w hw)

/-- **`G_u` is smooth off the zeros.** -/
theorem contDiffAt_G_comp (e u : κ → ℂ) (j : S.ι) {z : ℂ} (hz : z ∈ (S.chart j).target)
    (hZ : (S.chart j).symm z ∉ m.thetaZeros p₀ e) :
    ContDiffAt ℝ ∞ (fun w => m.corrLogDeriv p₀ e u ((S.chart j).symm w)) z := by
  obtain ⟨r, hr, L, hL, -, hθ⟩ := exists_lift_nonzero (m := m) (p₀ := p₀) e j hz hZ
  refine (contDiffAt_thetaLogDerivCorr_comp m.isSiegel.2 Metric.isOpen_ball hL.differentiableOn
    e u (Metric.mem_ball_self hr) (hθ z (Metric.mem_ball_self hr))).congr_of_eventuallyEq ?_
  exact eventuallyEq_G_comp e u hr hL hθ

/-- **`∂̄G_k` off the zeros**: `2πi (i/2) Σ_l (Y⁻¹)_{kl} conj ω_l`. -/
theorem localDbar_G_comp (e : κ → ℂ) (k : κ) (j : S.ι) {z : ℂ} (hz : z ∈ (S.chart j).target)
    (hZ : (S.chart j).symm z ∉ m.thetaZeros p₀ e) :
    localDbar (fun w => m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart j).symm w)) z =
      2 * π * I * (I / 2 * ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
        (starRingEnd ℂ) ((m.normalizedBasis l).1 j z)) := by
  obtain ⟨r, hr, L, hL, hLd, hθ⟩ := exists_lift_nonzero (m := m) (p₀ := p₀) e j hz hZ
  have hz' := Metric.mem_ball_self (x := z) hr
  rw [localDbar_congr (eventuallyEq_G_comp e _ hr hL hθ)]
  unfold thetaLogDerivCorr
  have hLda : DifferentiableAt ℂ (fun w => L w - e) z := (hLd z hz').differentiableAt.sub_const e
  have h1 : DifferentiableAt ℂ (fun w => thetaLogDeriv m.periodMatrix (L w - e) (Pi.single k 1))
      z := by
    unfold thetaLogDeriv
    exact (((differentiable_fderiv_riemannTheta_apply m.isSiegel.2 _) _).comp z hLda).div
      (((riemannTheta_differentiable m.isSiegel.2) _).comp z hLda) (hθ z hz')
  have h2 : DifferentiableAt ℝ (fun w => thetaImCorr m.periodMatrix (L w - e) (Pi.single k 1)) z :=
    ((contDiff_thetaImCorr _ _).differentiable (by simp) _).comp z
      (hLda.restrictScalars ℝ)
  rw [localDbar_add (h1.restrictScalars ℝ) ((h2.const_mul _)),
    localDbar_eq_zero_of_holo h1, zero_add, localDbar_const_mul _ h2,
    localDbar_thetaImCorr m.periodMatrix (hLd z hz') e]
  simp [Pi.single_apply]

end NondegChainMarking

end ArithCoh.Theta
