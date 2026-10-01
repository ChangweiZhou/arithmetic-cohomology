module

public import RequestProject.Lattice.Poisson

/-!
# T.02 for Gaussians, and T.03 (lattice Riemann–Roch)
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory Filter Topology
open scoped FourierTransform

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Gaussian `v ↦ exp(-π t ‖v‖²)` as a bundled continuous complex function. -/
def gaussianCM (t : ℝ) : C(V, ℂ) :=
  ⟨fun v => Complex.exp (-((π * t : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2), by fun_prop⟩

lemma gaussianCM_apply (t : ℝ) (v : V) :
    gaussianCM t v = ((Real.exp (-π * t * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  simp only [gaussianCM, ContinuousMap.coe_mk, Complex.ofReal_exp]
  push_cast; ring_nf

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma gaussian_compact_summable {t : ℝ} (ht : 0 < t) (K : TopologicalSpace.Compacts V) :
    Summable fun g : Λ =>
      ‖((gaussianCM t : C(V, ℂ)).comp (ContinuousMap.addRight (g : V))).restrict K‖ := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  set R' := max R 0
  have hs := (summable_gaussian Λ (half_pos ht)).mul_left (Real.exp (π * t * R' ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => ?_) hs
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_addRight, gaussianCM_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : ‖(x : V)‖ ≤ R' := by
    have := hR x.2
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have h1 : ‖(g : V)‖ ≤ ‖(x : V) + g‖ + ‖(x : V)‖ := by
    calc ‖(g : V)‖ = ‖((x : V) + g) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  have h2 : ‖(g : V)‖ ^ 2 ≤ 2 * ‖(x : V) + g‖ ^ 2 + 2 * R' ^ 2 := by
    have h0 : 0 ≤ ‖(x : V)‖ := norm_nonneg _
    have h3 : ‖(g : V)‖ ^ 2 ≤ (‖(x : V) + g‖ + ‖(x : V)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖(x : V) + g‖ - ‖(x : V)‖), mul_self_le_mul_self h0 hx]
  have hpt : 0 < π * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hpt.le]

variable [MeasurableSpace V] [BorelSpace V]

lemma fourier_gaussianCM {t : ℝ} (ht : 0 < t) (w : V) :
    𝓕 (gaussianCM t : V → ℂ) w =
      ((t ^ (-(finrank ℝ V : ℝ) / 2) * Real.exp (-π * t⁻¹ * ‖w‖ ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < ((π * t : ℝ) : ℂ).re := by simp; positivity
  have := fourier_gaussian_innerProductSpace (V := V) hb w
  have hf : (gaussianCM t : V → ℂ) = fun v => Complex.exp (-((π * t : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) :=
    rfl
  rw [hf, this]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 : (π : ℂ) / ((π * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [h1, Complex.ofReal_mul (t ^ _) (Real.exp _), Complex.ofReal_exp]
  congr 1
  · rw [show ((finrank ℝ V : ℂ) / 2) = (((finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    ring_nf
  · congr 1
    push_cast
    field_simp

lemma integrable_gaussianCM {t : ℝ} (ht : 0 < t) : Integrable (gaussianCM t : V → ℂ) := by
  have hb : 0 < ((π * t : ℝ) : ℂ).re := by simp; positivity
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb 0 0).congr
    (Eventually.of_forall fun v => ?_)
  simp [gaussianCM]

/-- **T.02 (shifted Gaussian form).** For `t > 0` and `x ∈ V`,
`∑_{v∈Λ} e^{-πt‖x+v‖²} = t^{-r/2} covol(Λ)⁻¹ ∑_{w∈Λ^#} e^{-π‖w‖²/t} cos(2π⟪w,x⟫)`. -/
theorem poisson_gaussian_shift {t : ℝ} (ht : 0 < t) (x : V) :
    ∑' g : Λ, Real.exp (-π * t * ‖x + g‖ ^ 2) =
      (ZLattice.covolume Λ)⁻¹ * t ^ (-(finrank ℝ V : ℝ) / 2) *
        ∑' w : dualLattice Λ, Real.exp (-π * t⁻¹ * ‖(w : V)‖ ^ 2) *
          Real.cos (2 * π * inner ℝ (w : V) x) := by
  have key := tsum_eq_tsum_fourier Λ (gaussianCM t) (gaussian_compact_summable Λ ht)
    (integrable_gaussianCM ht) ?_ x
  swap
  · simp_rw [fourier_gaussianCM ht]
    exact Complex.summable_ofReal.mpr
      ((summable_gaussian (dualLattice Λ) (inv_pos.mpr ht)).mul_left _)
  simp_rw [gaussianCM_apply, fourier_gaussianCM ht] at key
  rw [← Complex.ofReal_tsum] at key
  have hsum : Summable fun w : dualLattice Λ =>
      ((t ^ (-(finrank ℝ V : ℝ) / 2) * Real.exp (-π * t⁻¹ * ‖(w : V)‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * inner ℝ (w : V) x) := by
    refine Summable.of_norm ?_
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ∀ w : dualLattice Λ, ‖Complex.exp (2 * π * Complex.I * inner ℝ (w : V) x)‖ = 1 := by
      intro w
      rw [Complex.norm_exp]; simp
    simp_rw [this, mul_one]
    refine Summable.abs ?_
    exact (summable_gaussian (dualLattice Λ) (inv_pos.mpr ht)).mul_left _
  have hre := congrArg Complex.re key
  rw [Complex.ofReal_re] at hre
  rw [hre, ← Complex.ofReal_inv (ZLattice.covolume Λ volume), Complex.re_ofReal_mul,
    Complex.re_tsum hsum, mul_assoc (ZLattice.covolume Λ volume)⁻¹]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [Complex.re_ofReal_mul]
  rw [show 2 * (π : ℂ) * Complex.I * (inner ℝ (w : V) x : ℂ) =
    ((2 * π * inner ℝ (w : V) x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  ring

/-- **T.02 (scalar form).** `Θ_Λ(t) = t^{-r/2} covol(Λ)⁻¹ Θ_{Λ^#}(t⁻¹)` for `t > 0`. -/
theorem theta_poisson {t : ℝ} (ht : 0 < t) :
    theta Λ t = t ^ (-(finrank ℝ V : ℝ) / 2) * (ZLattice.covolume Λ)⁻¹ *
      theta (dualLattice Λ) t⁻¹ := by
  have := poisson_gaussian_shift Λ ht 0
  simp only [zero_add, inner_zero_right, mul_zero, Real.cos_zero, mul_one] at this
  rw [theta, this, theta]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- A full lattice in a nonzero space contains a nonzero vector. -/
lemma exists_ne_zero_mem (hr : 0 < finrank ℝ V) : ∃ v ∈ Λ, v ≠ 0 := by
  by_contra h
  push_neg at h
  have hsub : (Λ : Set V) ⊆ {0} := fun v hv => h v hv
  have := IsZLattice.span_top (K := ℝ) (L := Λ)
  have h0 : span ℝ (Λ : Set V) = ⊥ := by
    rw [eq_bot_iff, span_le]; intro v hv; simp [hsub hv]
  rw [h0] at this
  have := finrank_top ℝ V
  rw [← ‹(⊥ : Submodule ℝ V) = ⊤›, finrank_bot] at this
  omega

omit [MeasurableSpace V] [BorelSpace V] in
/-- A positive-rank theta sum is strictly greater than one. -/
lemma one_lt_theta (hr : 0 < finrank ℝ V) {t : ℝ} (ht : 0 < t) : 1 < theta Λ t := by
  classical
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem Λ hr
  have hs := summable_gaussian Λ ht
  have hle := hs.sum_le_tsum ({0, ⟨v, hv⟩} : Finset Λ) (fun _ _ => (Real.exp_pos _).le)
  have hne : (0 : Λ) ≠ ⟨v, hv⟩ := fun h => hv0 (congrArg Subtype.val h).symm
  rw [Finset.sum_pair hne] at hle
  simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero] at hle
  unfold theta
  linarith [Real.exp_pos (-π * t * ‖v‖ ^ 2)]

omit [MeasurableSpace V] [BorelSpace V] in
lemma h0_nonneg : 0 ≤ h0 Λ := Real.log_nonneg (one_le_theta Λ one_pos)

omit [MeasurableSpace V] [BorelSpace V] in
lemma h0_pos (hr : 0 < finrank ℝ V) : 0 < h0 Λ := Real.log_pos (one_lt_theta Λ hr one_pos)

/-- **T.03 (lattice Riemann–Roch and duality).** `h⁰_θ(Λ) - h¹_θ(Λ) = -log covol(Λ)`,
`h¹_θ(Λ) = h⁰_θ(Λ^#)`, both theta numbers are nonnegative, and they are strictly positive when
the rank is positive. -/
theorem lattice_riemann_roch :
    h0 Λ - h1 Λ = -Real.log (ZLattice.covolume Λ) ∧ h1 Λ = h0 (dualLattice Λ) ∧
      0 ≤ h0 Λ ∧ 0 ≤ h1 Λ ∧
      (0 < finrank ℝ V → 0 < h0 Λ ∧ 0 < h1 Λ) := by
  refine ⟨?_, rfl, h0_nonneg Λ, h0_nonneg (dualLattice Λ), fun hr => ⟨h0_pos Λ hr, h0_pos _ hr⟩⟩
  have hP := theta_poisson Λ one_pos
  simp only [Real.one_rpow, one_mul, inv_one] at hP
  have hc := covolume_pos' Λ
  have hθ := theta_pos (dualLattice Λ) one_pos
  rw [h1, h0, h0, hP, Real.log_mul (inv_pos.mpr hc).ne' hθ.ne', Real.log_inv]
  ring

/-- The shifted theta sum is dominated by the unshifted one: `∑ e^{-πt‖x+v‖²} ≤ Θ_Λ(t)`. -/
theorem shifted_theta_le {t : ℝ} (ht : 0 < t) (x : V) :
    ∑' g : Λ, Real.exp (-π * t * ‖x + g‖ ^ 2) ≤ theta Λ t := by
  rw [poisson_gaussian_shift Λ ht x, theta_poisson Λ ht, theta, mul_comm (t ^ _)]
  have hs := summable_gaussian (dualLattice Λ) (inv_pos.mpr ht)
  have hsc : Summable fun w : dualLattice Λ =>
      Real.exp (-π * t⁻¹ * ‖(w : V)‖ ^ 2) * Real.cos (2 * π * inner ℝ (w : V) x) := by
    refine hs.of_norm_bounded (fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hle := Summable.tsum_le_tsum
    (fun w => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hsc hs
  exact mul_le_mul_of_nonneg_left hle
    (mul_nonneg (inv_pos.mpr (covolume_pos' Λ)).le (by positivity))

end ArithCoh
