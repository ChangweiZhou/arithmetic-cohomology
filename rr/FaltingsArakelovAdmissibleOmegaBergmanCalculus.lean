import FaltingsArakelovAdmissibleOmegaBergmanLocal
import RequestProject.Archimedean.ChartScalarAdjointCovariance
import RequestProject.Archimedean.ChartWirtingerCovariance
import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # MBerg, calculus for steps (3)–(4)

Pure one- and two-variable Wirtinger calculus on `ℂ`, `ℂ × ℂ`.

* `arakelovDpartial_comp_of_hasDerivAt`: `∂(f ∘ T) = (∂f ∘ T) · T'` for holomorphic `T`;
* `arakelovMixedWirtinger_eq_dpartial_dbar`: `∂_z ∂̄_w F = ∂_z (z ↦ ∂̄ (w ↦ F(z, w)))` at `w`;
* `arakelovDbar_log_norm_sub`: `∂̄_w log |w - z| = 1 / (2 conj (w - z))`;
* `arakelovDpartial_inv_conj_sub`: `∂_z (1 / (2 conj (w - z))) = 0` off `z = w`.
-/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ComplexConjugate ContDiff
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

theorem arakelovDpartial_eq_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    localDpartial f z = localDpartial g z := by
  unfold localDpartial
  rw [h.fderiv_eq]

/-- `∂(f ∘ T) = (∂f ∘ T) · T'` for `T` complex differentiable. -/
theorem arakelovDpartial_comp_of_hasDerivAt {f T : ℂ → ℂ} {z a : ℂ}
    (hf : DifferentiableAt ℝ f (T z)) (hT : HasDerivAt T a z) :
    localDpartial (f ∘ T) z = localDpartial f (T z) * a := by
  have hfT : DifferentiableAt ℝ (f ∘ T) z :=
    hf.comp z hT.complexToReal_fderiv.differentiableAt
  have hs : DifferentiableAt ℝ (fun w => star (f w)) (T z) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (T z) hf.hasFDerivAt).differentiableAt
  rw [localDpartial_eq_star_localDbar_star hfT, localDpartial_eq_star_localDbar_star hf]
  have h := localDbar_comp_of_hasDerivAt hs hT
  change localDbar ((fun w => star (f w)) ∘ T) z = _ at h
  have he : (fun w => star ((f ∘ T) w)) = (fun w => star (f w)) ∘ T := rfl
  rw [he, h, star_mul, star_star, mul_comm]

/-- **The mixed Wirtinger derivative as an iterated one-variable derivative.** -/
theorem arakelovMixedWirtinger_eq_dpartial_dbar {F : ℂ × ℂ → ℂ} {z w : ℂ}
    (hF : ContDiffAt ℝ 2 F (z, w)) :
    arakelovMixedWirtinger F (z, w) =
      localDpartial (fun z' => localDbar (fun w' => F (z', w')) w) z := by
  set p : ℂ × ℂ := (z, w) with hp
  have hD : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpair : Tendsto (fun z' : ℂ => ((z', w) : ℂ × ℂ)) (𝓝 z) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).tendsto z
  have hev : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ F (z', w) :=
    hpair.eventually ((hF.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp))
  let g : ℂ → ℂ := fun z' => (2 : ℂ)⁻¹ * (fderiv ℝ F (z', w) (0, 1) +
    Complex.I * fderiv ℝ F (z', w) (0, Complex.I))
  have hslice : (fun z' => localDbar (fun w' => F (z', w')) w) =ᶠ[𝓝 z] g := by
    filter_upwards [hev] with z' hz'
    have h := (hz'.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) z' w)).fderiv
    unfold localDbar
    change dbarCoefficient (fderiv ℝ (F ∘ fun w' => (z', w')) w) = _
    rw [h, dbarCoefficient_apply]
    simp [g]
  have hΦ : ∀ v : ℂ × ℂ, HasFDerivAt (fun z' => fderiv ℝ F (z', w) v)
      ((fderiv ℝ (fun q => fderiv ℝ F q v) p).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z := by
    intro v
    exact ((hD.clm_apply (differentiableAt_const v)).hasFDerivAt).comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
  have hg : HasFDerivAt g ((2 : ℂ)⁻¹ • ((fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p).comp
      (ContinuousLinearMap.inl ℝ ℂ ℂ) + Complex.I • (fderiv ℝ (fun q => fderiv ℝ F q (0, Complex.I)) p).comp
      (ContinuousLinearMap.inl ℝ ℂ ℂ))) z :=
    ((hΦ (0, 1)).add ((hΦ (0, Complex.I)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  rw [arakelovDpartial_eq_of_eventuallyEq hslice]
  unfold localDpartial arakelovMixedWirtinger
  rw [hg.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul,
    arakelovFDeriv_apply_const hD]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((1 / 4 : ℂ) * fderiv ℝ (fderiv ℝ F) p (Complex.I, 0) (0, Complex.I)) * hI

/-- `∂̄_w log |w - z| = 1 / (2 conj (w - z))` for `w ≠ z`. -/
theorem arakelovDbar_log_norm_sub {z w : ℂ} (hw : w ≠ z) :
    localDbar (fun w' => ((Real.log ‖w' - z‖ : ℝ) : ℂ)) w = (2 * conj (w - z))⁻¹ := by
  set u := w - z with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hw
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu0)
  have hsub : HasFDerivAt (fun w' : ℂ => w' - z) (ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).sub_const z
  have h2 := hsub.norm_sq
  have hl := h2.log hn
  have hfun : (fun w' => ((Real.log ‖w' - z‖ : ℝ) : ℂ)) =
      fun w' => Complex.ofRealCLM ((1 / 2 : ℝ) * Real.log (‖w' - z‖ ^ 2)) := by
    funext w'
    rw [Real.log_pow]
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  have hd := (Complex.ofRealCLM.hasFDerivAt).comp w (hl.const_mul (1 / 2 : ℝ))
  rw [hfun]
  unfold localDbar
  change dbarCoefficient (fderiv ℝ (Complex.ofRealCLM ∘ fun w' =>
    (1 / 2 : ℝ) * Real.log (‖w' - z‖ ^ 2)) w) = _
  rw [hd.fderiv, dbarCoefficient_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.inner]
  rw [← hu]
  set n := ‖u‖ ^ 2 with hn_def
  have hnu : ((n : ℝ) : ℂ) = u * conj u := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc : conj u ≠ 0 := (map_ne_zero _).mpr hu0
  have key : (2 * conj u)⁻¹ = (((2 * n)⁻¹ : ℝ) : ℂ) * u := by
    push_cast
    rw [hnu]
    field_simp
  rw [key]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> field_simp <;> ring

/-- `∂_z (1 / (2 conj (w - z))) = 0` for `z ≠ w`. -/
theorem arakelovDpartial_inv_conj_sub {z w : ℂ} (hz : z ≠ w) :
    localDpartial (fun z' => (2 * conj (w - z'))⁻¹) z = 0 := by
  have h0 : (2 * (w - z)) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hz))
  have h1 : HasDerivAt (fun z' : ℂ => 2 * (w - z')) (2 * (-1)) z :=
    ((hasDerivAt_id z).const_sub w).const_mul 2
  have hg : HasDerivAt (fun z' : ℂ => (2 * (w - z'))⁻¹) _ z := h1.inv h0
  have hgd : DifferentiableAt ℝ (fun z' : ℂ => (2 * (w - z'))⁻¹) z :=
    hg.complexToReal_fderiv.differentiableAt
  have hfun : (fun z' => (2 * conj (w - z'))⁻¹) = fun z' => star ((2 * (w - z'))⁻¹) := by
    funext z'
    simp [star_inv₀, star_mul, mul_comm]
  rw [hfun]
  have hsd : DifferentiableAt ℝ (fun z' => star ((2 * (w - z'))⁻¹)) z :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hgd.hasFDerivAt).differentiableAt
  rw [localDpartial_eq_star_localDbar_star hsd]
  simp only [star_star]
  rw [localDbar_of_hasDerivAt hg, star_zero]

theorem arakelovLocalDbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w + g w) z = localDbar f z + localDbar g z := by
  unfold localDbar
  rw [fderiv_fun_add hf hg, map_add]

theorem arakelovLocalDpartial_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDpartial (fun w => f w + g w) z = localDpartial f z + localDpartial g z := by
  unfold localDpartial
  rw [fderiv_fun_add hf hg]
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- The `w`-slice `∂̄` of a smooth function on `ℂ × ℂ` is smooth in `z`. -/
theorem arakelovDbarSlice_contDiffAt {F : ℂ × ℂ → ℂ} {z w : ℂ} (hF : ContDiffAt ℝ ∞ F (z, w)) :
    ContDiffAt ℝ ∞ (fun z' => localDbar (fun w' => F (z', w')) w) z := by
  have hpair : Tendsto (fun z' : ℂ => ((z', w) : ℂ × ℂ)) (𝓝 z) (𝓝 (z, w)) :=
    (continuous_id.prodMk continuous_const).tendsto z
  have hev : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ F (z', w) :=
    hpair.eventually (((hF.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun q hq => hq.differentiableAt (by simp))
  have hslice : (fun z' => localDbar (fun w' => F (z', w')) w) =ᶠ[𝓝 z]
      fun z' => (2 : ℂ)⁻¹ * (fderiv ℝ F (z', w) (0, 1) +
        Complex.I * fderiv ℝ F (z', w) (0, Complex.I)) := by
    filter_upwards [hev] with z' hz'
    have h := (hz'.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) z' w)).fderiv
    unfold localDbar
    change dbarCoefficient (fderiv ℝ (F ∘ fun w' => (z', w')) w) = _
    rw [h, dbarCoefficient_apply]
    simp
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ F) (z, w) := hF.fderiv_right (m := ∞) (by simp)
  have hDc : ContDiffAt ℝ ∞ (fun z' : ℂ => fderiv ℝ F (z', w)) z :=
    hD.comp z ((contDiff_id.prodMk contDiff_const).contDiffAt)
  have hv : ∀ v : ℂ × ℂ, ContDiffAt ℝ ∞ (fun z' : ℂ => fderiv ℝ F (z', w) v) z := fun v =>
    hDc.clm_apply contDiffAt_const
  refine ContDiffAt.congr_of_eventuallyEq ?_ hslice
  exact contDiffAt_const.mul ((hv _).add (contDiffAt_const.mul (hv _)))

theorem arakelovInvConjSub_contDiffAt {z w : ℂ} (hz : z ≠ w) :
    ContDiffAt ℝ ∞ (fun z' => (2 * conj (w - z'))⁻¹) z := by
  have h0 : (2 * conj (w - z)) ≠ 0 :=
    mul_ne_zero two_ne_zero ((map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hz)))
  have hc : ContDiff ℝ ∞ (fun z' : ℂ => 2 * conj (w - z')) :=
    contDiff_const.mul (Complex.conjCLE.contDiff.comp (contDiff_const.sub contDiff_id))
  exact hc.contDiffAt.inv h0

end ArithCoh.Faltings.RiemannRochConstruction
