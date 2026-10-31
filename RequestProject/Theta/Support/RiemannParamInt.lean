module

public import RequestProject.Theta.Support.RiemannPlanarParts
public import RequestProject.Theta.Support.RiemannThetaDeriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Riemann's theorem, layer R4 (planar analysis): parametric cutoff integrals, `∫ ∂̄χ F′ = 0`

Plan step R4 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `continuous_smul_of_continuousAt_tsupport`: `z ↦ g z • φ z` is continuous if `g` is and `φ` is
  continuous on `tsupport g`;
* **`hasFDerivAt_integral_mul_comp_sub`** (differentiation under the integral): for `g` continuous with
  compact support, `Λ` continuous near `tsupport g` and `h` holomorphic on an open `V` with
  `Λ(tsupport g) − e₀ ⊆ V`, `e ↦ ∫ g · h(Λ − e)` has derivative `−∫ g • Dh(Λ − e₀)` at `e₀`;
* **`integral_localDbar_mul_deriv_eq_zero`**: `∫ ∂̄χ · F′ = 0` if `F` is holomorphic at every point
  of `Ω₀` near which `χ ≢ 1` (via `∂̄χ ∂F = ∂(F ∂̄χ) − ∂̄(F ∂χ)` and symmetry of `D²χ`);
* **`fderiv_fderiv_riemannTheta_symm`**, **`fderiv_thetaLogDeriv_symm`**: `∂_v ∂_u θ = ∂_u ∂_v θ`,
  hence `∂_v (∂_u θ/θ) = ∂_u (∂_v θ/θ)` (no Hartogs: `second_derivative_symmetric` only needs
  differentiability of `Dθ`).
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory TopologicalSpace Metric
open scoped Topology Real ContDiff Distributions

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Archimedean (localDbar dbarCoefficient_apply)

/-! ### Continuity and differentiation under the integral -/

theorem continuous_smul_of_continuousAt_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → ℂ} (hg : Continuous g) {φ : ℂ → E}
    (hφ : ∀ z ∈ tsupport g, ContinuousAt φ z) : Continuous fun z => g z • φ z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport g
  · exact hg.continuousAt.smul (hφ z hz)
  · have h0 : (fun z => g z • φ z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    exact continuousAt_const.congr h0.symm

/-- **Differentiation under a cutoff integral.** -/
theorem hasFDerivAt_integral_mul_comp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] {g : ℂ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {Λ : ℂ → E} {W : Set ℂ} (hW : IsOpen W) (hgW : tsupport g ⊆ W) (hΛ : ContinuousOn Λ W)
    {h : E → ℂ} {V : Set E} (hV : IsOpen V) (hh1 : ContDiffOn ℂ 1 h V) {e₀ : E}
    (he₀ : ∀ z ∈ tsupport g, Λ z - e₀ ∈ V) :
    HasFDerivAt (fun e => ∫ z, g z * h (Λ z - e))
      (∫ z, -(g z • fderiv ℂ h (Λ z - e₀))) e₀ := by
  set K := tsupport g
  have hK : IsCompact K := hgc
  set K' := (fun z => Λ z - e₀) '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn
    ((hΛ.mono hgW).sub continuousOn_const)
  have hK'V : K' ⊆ V := by rintro _ ⟨z, hz, rfl⟩; exact he₀ z hz
  obtain ⟨δ, hδ, hδV⟩ := hK'.exists_cthickening_subset_open hV hK'V
  have hK'' : IsCompact (cthickening δ K') := hK'.cthickening
  have hh : DifferentiableOn ℂ h V := hh1.differentiableOn one_ne_zero
  have hdf : ContinuousOn (fderiv ℂ h) V := hh1.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨C, hC⟩ := hK''.exists_bound_of_continuousOn (hdf.mono hδV)
  have hmemV : ∀ z ∈ K, ∀ e ∈ ball e₀ δ, Λ z - e ∈ V := by
    intro z hz e he
    refine hδV (mem_cthickening_of_dist_le _ (Λ z - e₀) δ K' ⟨z, hz, rfl⟩ ?_)
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
    exact (mem_ball.1 he).le
  have hmemK'' : ∀ z ∈ K, ∀ e ∈ ball e₀ δ, Λ z - e ∈ cthickening δ K' := by
    intro z hz e he
    refine mem_cthickening_of_dist_le _ (Λ z - e₀) δ K' ⟨z, hz, rfl⟩ ?_
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
    exact (mem_ball.1 he).le
  have hΛat : ∀ z ∈ K, ContinuousAt Λ z := fun z hz => hΛ.continuousAt (hW.mem_nhds (hgW hz))
  have hcontF : ∀ e ∈ ball e₀ δ, Continuous fun z => g z * h (Λ z - e) := by
    intro e he
    have := continuous_smul_of_continuousAt_tsupport hg (φ := fun z => h (Λ z - e))
      fun z hz => ((hh.differentiableAt (hV.mem_nhds (hmemV z hz e he))).continuousAt).comp
        (f := fun x => Λ x - e) ((hΛat z hz).sub continuousAt_const)
    simpa [smul_eq_mul] using this
  have hcontF' : Continuous fun z => -(g z • fderiv ℂ h (Λ z - e₀)) := by
    refine (continuous_smul_of_continuousAt_tsupport (E := E →L[ℂ] ℂ) hg
      (φ := fun z => fderiv ℂ h (Λ z - e₀)) fun z hz => ?_).neg
    exact (hdf.continuousAt (hV.mem_nhds (he₀ z hz))).comp (f := fun x => Λ x - e₀)
      ((hΛat z hz).sub continuousAt_const)
  have he₀b : e₀ ∈ ball e₀ δ := mem_ball_self hδ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (bound := fun z => ‖g z‖ * C)
    (F' := fun e z => -(g z • fderiv ℂ h (Λ z - e))) (ball_mem_nhds e₀ hδ) ?_ ?_
    hcontF'.aestronglyMeasurable ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds e₀ hδ] with e he
    exact (hcontF e he).aestronglyMeasurable
  · exact (hcontF e₀ he₀b).integrable_of_hasCompactSupport hgc.mul_right
  · refine Eventually.of_forall fun z e he => ?_
    by_cases hz : z ∈ K
    · rw [norm_neg, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _ (hmemK'' z hz e he)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · exact (hg.norm.mul continuous_const).integrable_of_hasCompactSupport hgc.norm.mul_right
  · refine Eventually.of_forall fun z e he => ?_
    by_cases hz : z ∈ K
    · have hd : HasFDerivAt h (fderiv ℂ h (Λ z - e)) (Λ z - e) :=
        (hh.differentiableAt (hV.mem_nhds (hmemV z hz e he))).hasFDerivAt
      have hs : HasFDerivAt (fun e : E => Λ z - e) (-ContinuousLinearMap.id ℂ E) e :=
        (hasFDerivAt_id e).const_sub (Λ z)
      have := (hd.comp e hs).const_mul (g z)
      convert this using 1
      ext v
      simp
    · have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport hz
      have h1 : -(g z • fderiv ℂ h (Λ z - e)) = 0 := by ext v; simp [h0]
      beta_reduce
      rw [h1]
      simp only [h0, zero_mul]
      exact hasFDerivAt_const (0 : ℂ) e

/-! ### `∫ ∂̄χ · F′ = 0` -/

/-- The Wirtinger derivative `∂ = (∂_x − i ∂_y)/2`. -/
def localDel (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * fderiv ℝ f z 1 - ((2 : ℂ)⁻¹ * I) * fderiv ℝ f z I

theorem localDbar_eq (f : ℂ → ℂ) (z : ℂ) :
    localDbar f z = (2 : ℂ)⁻¹ * fderiv ℝ f z 1 + ((2 : ℂ)⁻¹ * I) * fderiv ℝ f z I := by
  simp only [localDbar, dbarCoefficient_apply]
  ring

theorem integral_localDel_test (Ω₀ : Opens ℂ) (φ : 𝓓(Ω₀, ℂ)) : ∫ z, localDel φ z = 0 := by
  unfold localDel
  rw [integral_sub ((ArithCoh.Archimedean.integrable_test_fderiv φ 1).const_mul _)
      ((ArithCoh.Archimedean.integrable_test_fderiv φ I).const_mul _),
    integral_const_mul, integral_const_mul, ArithCoh.Archimedean.integral_test_fderiv_eq_zero,
    ArithCoh.Archimedean.integral_test_fderiv_eq_zero]
  simp

/-- The second derivative applied: `D(z ↦ Df(z)u)(z)v = D²f(z) v u`. -/
theorem fderiv_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℂ (fderiv ℂ f) x) (u v : E) :
    fderiv ℂ (fun y => fderiv ℂ f y u) x v = fderiv ℂ (fderiv ℂ f) x v u := by
  rw [fderiv_clm_apply hf (differentiableAt_const u)]
  simp

theorem fderiv_fderiv_apply_real {f : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
  rw [fderiv_clm_apply hf (differentiableAt_const u)]
  simp

/-- **Integration by parts for a holomorphic derivative**: `∫ ∂̄χ · F′ = 0` when `F` is holomorphic at
every point of `tsupport χ` near which `χ ≢ 1`. -/
theorem integral_localDbar_mul_deriv_eq_zero {Ω₀ : Opens ℂ} (χ : 𝓓(Ω₀, ℂ)) {F : ℂ → ℂ}
    (hF : ∀ z ∈ tsupport χ, (∀ᶠ w in 𝓝 z, χ w = 1) ∨ AnalyticAt ℂ F z) :
    ∫ z, localDbar χ z * deriv F z = 0 := by
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℂ) := χ.contDiff
  have hD1 : ContDiff ℝ ∞ (fderiv ℝ (χ : ℂ → ℂ)) := (contDiff_infty_iff_fderiv.1 hχ).2
  set a : ℂ → ℂ := fun z => (2 : ℂ)⁻¹ * fderiv ℝ χ z 1 + ((2 : ℂ)⁻¹ * I) * fderiv ℝ χ z I
  set b : ℂ → ℂ := fun z => (2 : ℂ)⁻¹ * fderiv ℝ χ z 1 - ((2 : ℂ)⁻¹ * I) * fderiv ℝ χ z I
  have haeq : ∀ z, localDbar χ z = a z := fun z => localDbar_eq _ z
  have ha : ContDiff ℝ ∞ a := (contDiff_const.mul (hD1.clm_apply contDiff_const)).add
    (contDiff_const.mul (hD1.clm_apply contDiff_const))
  have hb : ContDiff ℝ ∞ b := (contDiff_const.mul (hD1.clm_apply contDiff_const)).sub
    (contDiff_const.mul (hD1.clm_apply contDiff_const))
  have hvan : ∀ z, (z ∉ tsupport χ ∨ ∀ᶠ w in 𝓝 z, χ w = 1) →
      ∀ᶠ w in 𝓝 z, fderiv ℝ χ w = 0 := by
    intro z hz
    rcases hz with hz | hz
    · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
      have : (χ : ℂ → ℂ) =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [this.fderiv_eq]
      simp
    · filter_upwards [hz.eventually_nhds] with w hw
      have hw' : (χ : ℂ → ℂ) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := hw
      rw [hw'.fderiv_eq]
      simp
  have hca : ∀ w, fderiv ℝ χ w = 0 → a w = 0 := fun w hw => by simp [a, hw]
  have hcb : ∀ w, fderiv ℝ χ w = 0 → b w = 0 := fun w hw => by simp [b, hw]
  have hsmooth : ∀ c : ℂ → ℂ, ContDiff ℝ ∞ c → (∀ w, fderiv ℝ χ w = 0 → c w = 0) →
      ContDiff ℝ ∞ fun z => F z * c z := by
    intro c hc hc0
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∉ tsupport χ ∨ ∀ᶠ w in 𝓝 z, χ w = 1
    · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hvan z hz] with w hw
      simp [hc0 w hw]
    · rw [not_or, not_not] at hz
      have hFa : AnalyticAt ℂ F z := (hF z hz.1).resolve_left hz.2
      exact (hFa.contDiffAt.restrict_scalars ℝ).mul hc.contDiffAt
  have hsupp : ∀ c : ℂ → ℂ, (∀ w, fderiv ℝ χ w = 0 → c w = 0) →
      tsupport (fun z => F z * c z) ⊆ tsupport χ := by
    intro c hc0
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra h
    exact hz (by simp [hc0 z (hvan z (Or.inl h)).self_of_nhds])
  let φ₁ : 𝓓(Ω₀, ℂ) :=
    { toFun := fun z => F z * a z
      contDiff' := hsmooth a ha hca
      hasCompactSupport' := IsCompact.of_isClosed_subset χ.hasCompactSupport (isClosed_tsupport _)
        (hsupp a hca)
      tsupport_subset' := (hsupp a hca).trans χ.tsupport_subset }
  let φ₂ : 𝓓(Ω₀, ℂ) :=
    { toFun := fun z => F z * b z
      contDiff' := hsmooth b hb hcb
      hasCompactSupport' := IsCompact.of_isClosed_subset χ.hasCompactSupport (isClosed_tsupport _)
        (hsupp b hcb)
      tsupport_subset' := (hsupp b hcb).trans χ.tsupport_subset }
  have hφ₁ : (φ₁ : ℂ → ℂ) = fun z => F z * a z := rfl
  have hφ₂ : (φ₂ : ℂ → ℂ) = fun z => F z * b z := rfl
  have hpt : ∀ z, localDbar χ z * deriv F z = localDel φ₁ z - localDbar φ₂ z := by
    intro z
    rw [haeq, localDbar_eq, localDel, hφ₁, hφ₂]
    by_cases hz : z ∉ tsupport χ ∨ ∀ᶠ w in 𝓝 z, χ w = 1
    · have hev := hvan z hz
      have h1 : (fun z => F z * a z) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hev] with w hw
        simp [hca w hw]
      have h2 : (fun z => F z * b z) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hev] with w hw
        simp [hcb w hw]
      rw [h1.fderiv_eq, h2.fderiv_eq, hca z hev.self_of_nhds]
      simp
    · rw [not_or, not_not] at hz
      have hFa : AnalyticAt ℂ F z := (hF z hz.1).resolve_left hz.2
      have hFr : HasFDerivAt F (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv F z)).restrictScalars ℝ) z :=
        hFa.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      set D2 := fderiv ℝ (fderiv ℝ (χ : ℂ → ℂ)) z
      have hD2 : HasFDerivAt (fderiv ℝ (χ : ℂ → ℂ)) D2 z :=
        (hD1.differentiable (by simp) z).hasFDerivAt
      have hA := ((hD2.clm_apply (hasFDerivAt_const (1 : ℂ) z)).const_mul (2 : ℂ)⁻¹).add
        ((hD2.clm_apply (hasFDerivAt_const I z)).const_mul ((2 : ℂ)⁻¹ * I))
      have hB := ((hD2.clm_apply (hasFDerivAt_const (1 : ℂ) z)).const_mul (2 : ℂ)⁻¹).sub
        ((hD2.clm_apply (hasFDerivAt_const I z)).const_mul ((2 : ℂ)⁻¹ * I))
      have hm1 : HasFDerivAt (fun z => F z * a z) _ z := hFr.mul hA
      have hm2 : HasFDerivAt (fun z => F z * b z) _ z := hFr.mul hB
      rw [hm1.fderiv, hm2.fderiv]
      have hsym : D2 1 I = D2 I 1 := (hχ.contDiffAt.isSymmSndFDerivAt (by
        simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) 1 I
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply, smul_eq_mul, one_mul]
      simp only [a]
      rw [hsym]
      linear_combination ((fderiv ℝ χ z) 1 * deriv F z / 2) * I_sq
  have hi1 : Integrable fun z => localDel φ₁ z :=
    ((ArithCoh.Archimedean.integrable_test_fderiv φ₁ 1).const_mul _).sub
      ((ArithCoh.Archimedean.integrable_test_fderiv φ₁ I).const_mul _)
  have hi2 : Integrable fun z => localDbar φ₂ z := by
    simp only [localDbar_eq]
    exact ((ArithCoh.Archimedean.integrable_test_fderiv φ₂ 1).const_mul _).add
      ((ArithCoh.Archimedean.integrable_test_fderiv φ₂ I).const_mul _)
  simp only [hpt]
  rw [integral_sub hi1 hi2, integral_localDel_test, ArithCoh.Archimedean.integral_test_localDbar_eq_zero,
    sub_zero]

end ArithCoh.Theta

/-! ### Smoothness of `θ` and symmetry of its second derivative -/

namespace ArithCoh.Theta

variable {κ : Type*} [Fintype κ]

theorem ExpBounded.mul {c d : (κ → ℤ) → ℂ} (hc : ExpBounded c) (hd : ExpBounded d) :
    ExpBounded fun n => c n * d n := by
  obtain ⟨B, C, hB, hC, hcb⟩ := hc.exists_nonneg
  obtain ⟨B', C', hB', hC', hdb⟩ := hd.exists_nonneg
  refine ⟨B + B', C * C', fun n => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  calc ‖c n‖ * ‖d n‖ ≤ (C * Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|)) *
        (C' * Real.exp (B' * ∑ i, |((n i : ℤ) : ℝ)|)) :=
        mul_le_mul (hcb n) (hdb n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem expBounded_one : ExpBounded (fun _ : κ → ℤ => (1 : ℂ)) :=
  ⟨0, 1, fun n => by simp⟩

/-- **Directional derivatives of weighted theta series are weighted theta series.** -/
theorem fderiv_thetaW_apply {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {c : (κ → ℤ) → ℂ} (hc : ExpBounded c) (x u : κ → ℂ) :
    fderiv ℂ (thetaW Ω c) x u =
      thetaW Ω (fun n => c n * (2 * π * I * thetaPair (intVec n) u)) x := by
  rw [(hasFDerivAt_thetaW hΩ hc x).fderiv]
  obtain ⟨B, C, hB, hC, hcb⟩ := hc.exists_nonneg
  obtain ⟨b, hb, hbb⟩ := exists_summable_bound hΩ ‖x‖ (B + 2 * π)
  have hS : ∀ n : κ → ℤ, 0 ≤ ∑ i, |((n i : ℤ) : ℝ)| := fun n =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsum : Summable fun n => c n • thetaTermFDeriv Ω x n := by
    refine Summable.of_norm_bounded (hb.mul_left C) fun n => ?_
    rw [norm_smul]
    calc ‖c n‖ * ‖thetaTermFDeriv Ω x n‖
        ≤ (C * Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|)) *
            (Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω x n‖) :=
          mul_le_mul (hcb n) (norm_thetaTermFDeriv_le Ω x n) (norm_nonneg _) (by positivity)
      _ = C * (Real.exp ((B + 2 * π) * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω x n‖) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ C * b n := mul_le_mul_of_nonneg_left (hbb x le_rfl n) hC
  have := (ContinuousLinearMap.apply ℂ ℂ u).map_tsum hsum
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this]
  simp only [thetaW, ContinuousLinearMap.smul_apply, thetaTermFDeriv_apply, smul_eq_mul]
  congr 1
  funext n
  ring

/-- **Weighted theta series are `C^∞`.** -/
theorem contDiff_thetaW {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {c : (κ → ℤ) → ℂ} (hc : ExpBounded c) : ContDiff ℂ ∞ (thetaW Ω c) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing c with
  | zero => exact contDiff_zero.2 (differentiable_thetaW hΩ hc).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_thetaW hΩ hc, by simp, contDiff_clm_apply_iff.2 fun u => ?_⟩
    have : (fun x => fderiv ℂ (thetaW Ω c) x u) =
        thetaW Ω (fun n => c n * (2 * π * I * thetaPair (intVec n) u)) :=
      funext fun x => fderiv_thetaW_apply hΩ hc x u
    rw [this]
    exact ih (hc.mul (expBounded_pair u))

theorem riemannTheta_eq_thetaW (Ω : Matrix κ κ ℂ) :
    riemannTheta Ω = thetaW Ω (fun _ => 1) := by
  funext z
  simp [riemannTheta, thetaW]

theorem contDiff_riemannTheta {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    ContDiff ℂ ∞ (riemannTheta Ω) := by
  rw [riemannTheta_eq_thetaW]
  exact contDiff_thetaW hΩ expBounded_one

theorem contDiff_fderiv_riemannTheta_apply {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) (u : κ → ℂ) :
    ContDiff ℂ ∞ fun x => fderiv ℂ (riemannTheta Ω) x u := by
  have : (fun x => fderiv ℂ (riemannTheta Ω) x u) =
      thetaW Ω (fun n => 2 * π * I * thetaPair (intVec n) u) :=
    funext fun x => fderiv_riemannTheta_apply hΩ x u
  rw [this]
  exact contDiff_thetaW hΩ (expBounded_pair u)

/-- **`∂_v ∂_u θ = ∂_u ∂_v θ`.** -/
theorem fderiv_fderiv_riemannTheta_symm {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (x u v : κ → ℂ) :
    fderiv ℂ (fun y => fderiv ℂ (riemannTheta Ω) y u) x v =
      fderiv ℂ (fun y => fderiv ℂ (riemannTheta Ω) y v) x u := by
  have h := contDiff_riemannTheta hΩ
  have hd : DifferentiableAt ℂ (fderiv ℂ (riemannTheta Ω)) x :=
    ((contDiff_infty_iff_fderiv.1 h).2.differentiable (by simp)) x
  rw [fderiv_fderiv_apply hd, fderiv_fderiv_apply hd]
  exact (h.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) v u

/-- A directional derivative as a one-variable derivative along the line. -/
theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ}
    {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (v : E) :
    HasDerivAt (fun t : ℂ => f (x + t • v)) (f' v) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  exact hf.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem contDiffOn_thetaLogDeriv [DecidableEq κ] {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) (u : κ → ℂ) :
    ContDiffOn ℂ ∞ (fun y => thetaLogDeriv Ω y u) {y | riemannTheta Ω y ≠ 0} :=
  ((contDiff_fderiv_riemannTheta_apply hΩ u).contDiffOn).div (contDiff_riemannTheta hΩ).contDiffOn
    fun _ hy => hy

/-- **`∂_v (∂_u θ/θ) = ∂_u (∂_v θ/θ)`.** -/
theorem fderiv_thetaLogDeriv_symm [DecidableEq κ] {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) {x : κ → ℂ} (hx : riemannTheta Ω x ≠ 0) (u v : κ → ℂ) :
    fderiv ℂ (fun y => thetaLogDeriv Ω y u) x v = fderiv ℂ (fun y => thetaLogDeriv Ω y v) x u := by
  have hθ := contDiff_riemannTheta hΩ
  have hθd : ∀ y, HasFDerivAt (riemannTheta Ω) (fderiv ℂ (riemannTheta Ω) y) y := fun y =>
    ((hθ.differentiable (by simp)) y).hasFDerivAt
  have hud : ∀ w : κ → ℂ, HasFDerivAt (fun y => fderiv ℂ (riemannTheta Ω) y w)
      (fderiv ℂ (fun y => fderiv ℂ (riemannTheta Ω) y w) x) x := fun w =>
    (((contDiff_fderiv_riemannTheta_apply hΩ w).differentiable (by simp)) x).hasFDerivAt
  have hopen : IsOpen {y | riemannTheta Ω y ≠ 0} :=
    isOpen_ne_fun (riemannTheta_continuous hΩ) continuous_const
  have key : ∀ w w' : κ → ℂ, fderiv ℂ (fun y => thetaLogDeriv Ω y w) x w' =
      (fderiv ℂ (fun y => fderiv ℂ (riemannTheta Ω) y w) x w' * riemannTheta Ω x -
        fderiv ℂ (riemannTheta Ω) x w * fderiv ℂ (riemannTheta Ω) x w') /
        riemannTheta Ω x ^ 2 := by
    intro w w'
    have hdiff : DifferentiableAt ℂ (fun y => thetaLogDeriv Ω y w) x :=
      ((contDiffOn_thetaLogDeriv hΩ w).differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hx)
    have h1 := hasDerivAt_line hdiff.hasFDerivAt w'
    have h2 := (hasDerivAt_line (hud w) w').div (hasDerivAt_line (hθd x) w') (by simpa using hx)
    simp only [zero_smul, add_zero] at h2
    exact h1.unique h2
  rw [key, key, fderiv_fderiv_riemannTheta_symm hΩ x u v]
  ring

end ArithCoh.Theta
