module

public import RequestProject.Theta.Support.ThetaModularFourier
public import RequestProject.Theta.Analytic.ThetaMetric
public import RequestProject.Theta.Analytic.Holomorphic
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Characterisation of `‖θ‖` by its periodicity (marking independence of `‖θ‖`, layer C)

* **`eq_mul_of_norm_eq`**: two entire functions on `ℂ^ι` with the same modulus differ by a
  unimodular constant (maximum modulus near a point where `g ≠ 0`, then the identity theorem on
  complex lines);
* **`exists_eq_mul_thetaNorm`**: if `F` is entire and `e^{-π yᵀY⁻¹y} |F|` is invariant under
  the period lattice of `Ω`, then `e^{-π yᵀY⁻¹y} |F(z)| = c · ‖θ‖_Ω(z + s)` for some constant
  `c` and shift `s`. (The modulus lemma turns the invariance into the functional equations of a
  theta function with real characteristic `(a, b)`; translating by `Ωa + b` and the uniqueness
  of `θ`, `eq_mul_riemannTheta_of_functional_eq`, conclude.)
-/

@[expose] public noncomputable section

open Complex Set Filter Topology Metric Matrix
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

/-! ### Equal modulus -/

section Modulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Two entire functions with the same modulus differ by a unimodular constant.** -/
theorem eq_mul_of_norm_eq {f g : E → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, ‖f z‖ = ‖g z‖) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z, f z = u * g z := by
  by_cases hg0 : ∀ z, g z = 0
  · refine ⟨1, by simp, fun z => ?_⟩
    have := h z
    rw [hg0 z, norm_zero, norm_eq_zero] at this
    rw [this, hg0 z, mul_zero]
  push_neg at hg0
  obtain ⟨z₀, hz₀⟩ := hg0
  set u := f z₀ / g z₀
  have hu : ‖u‖ = 1 := by
    rw [norm_div, h z₀, div_self (norm_ne_zero_iff.2 hz₀)]
  refine ⟨u, hu, ?_⟩
  -- near `z₀`
  have hne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuous.continuousAt.eventually_ne hz₀
  have hd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => f z * (g z)⁻¹) z :=
    hne.mono fun z hz => (hf z).mul ((hg z).inv hz)
  have hmax : IsLocalMax (norm ∘ fun z => f z * (g z)⁻¹) z₀ := by
    filter_upwards [hne] with z hz
    simp only [Function.comp_apply, norm_mul, norm_inv, h z,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), h z₀, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz₀),
      le_refl]
  have hloc : ∀ᶠ z in 𝓝 z₀, f z = u * g z := by
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hmax, hne] with z hz hgz
    rw [show u = f z₀ * (g z₀)⁻¹ from div_eq_mul_inv _ _, ← hz, mul_assoc,
      inv_mul_cancel₀ hgz, mul_one]
  -- globally, along the complex line through `z₀` and `z`
  intro z
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) - u * g (z₀ + t • (z - z₀))
  have hφd : Differentiable ℂ φ := by
    have hl : Differentiable ℂ fun t : ℂ => z₀ + t • (z - z₀) :=
      (differentiable_const _).add (differentiable_id.smul_const _)
    exact (hf.comp hl).sub ((differentiable_const u).mul (hg.comp hl))
  have hφ : AnalyticOnNhd ℂ φ univ := analyticOnNhd_univ_iff_differentiable.2 hφd
  have hl0 : Tendsto (fun t : ℂ => z₀ + t • (z - z₀)) (𝓝 0) (𝓝 z₀) := by
    have : Continuous fun t : ℂ => z₀ + t • (z - z₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have hφ0 : φ =ᶠ[𝓝 0] 0 := by
    filter_upwards [hl0.eventually hloc] with t ht
    simp only [φ, Pi.zero_apply, ht, sub_self]
  have := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hφ0
    (mem_univ 1)
  simp only [φ, one_smul, add_sub_cancel, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end Modulus

/-! ### Weights and automorphy factors -/

section Char

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem imVec_realVec (a : ι → ℝ) : imVec (realVec a) = 0 := by
  funext i; simp [imVec, realVec]

theorem imVec_mulVec_realVec' (Ω : Matrix ι ι ℂ) (a : ι → ℝ) :
    imVec (Ω *ᵥ realVec a) = imMat Ω *ᵥ a := by
  funext k
  simp [imVec, realVec, mulVec, dotProduct, Complex.im_sum]

/-- The weight of a translate by a real point `b + Ωa`. -/
theorem thetaWeight_add_real {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (z : ι → ℂ) (a b : ι → ℝ) :
    thetaWeight Ω (z + (Ω *ᵥ realVec a + realVec b)) = thetaWeight Ω z +
      2 * (a ⬝ᵥ imVec z) + a ⬝ᵥ (imMat Ω *ᵥ a) := by
  have hY := imMat_transpose hΩ.1
  have hu := isUnit_det_imMat hΩ.2
  rw [thetaWeight, imVec_add, imVec_add, imVec_realVec, add_zero, imVec_mulVec_realVec',
    quad_add_of_symm hY, thetaWeight, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec,
    dotProduct_comm (imMat Ω *ᵥ a)]

/-- The automorphy factor of `θ` along `Ωn`. -/
def thetaFactor (Ω : Matrix ι ι ℂ) (n : ι → ℤ) (z : ι → ℂ) : ℂ :=
  cexp (-π * I * thetaQuad Ω (intVec n) - 2 * π * I * thetaPair (intVec n) z)

theorem norm_thetaFactor (Ω : Matrix ι ι ℂ) (n : ι → ℤ) (z : ι → ℂ) :
    ‖thetaFactor Ω n z‖ = Real.exp (π * (intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n)) +
      2 * π * (intRVec n ⬝ᵥ imVec z)) := by
  rw [thetaFactor, Complex.norm_exp]
  congr 1
  have hQ : (thetaQuad Ω (intVec n)).im = intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n) := by
    simp only [thetaQuad, Complex.im_sum, intVec, intRVec, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hP : (thetaPair (intVec n) z).im = intRVec n ⬝ᵥ imVec z := by
    simp [thetaPair, Complex.im_sum, intVec, intRVec, dotProduct, imVec, Complex.mul_im]
  have h1 : (-π * I * thetaQuad Ω (intVec n) - 2 * π * I * thetaPair (intVec n) z).re =
      π * (thetaQuad Ω (intVec n)).im + 2 * π * (thetaPair (intVec n) z).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h1, hQ, hP]

theorem differentiable_thetaFactor (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    Differentiable ℂ (thetaFactor Ω n) := by
  unfold thetaFactor thetaPair
  fun_prop

theorem thetaPair_single_realVec (k : ι) (b : ι → ℝ) :
    thetaPair (intVec (Pi.single k 1)) (realVec b) = b k := by
  simp [thetaPair, intVec, realVec, Pi.single_apply]

theorem thetaPair_realVec_single (a : ι → ℝ) (k : ι) :
    thetaPair (realVec a) (intVec (Pi.single k 1)) = a k := by
  simp [thetaPair, intVec, realVec, Pi.single_apply]

theorem thetaPair_single_mulVec_symm {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (k : ι) (a : ι → ℝ) :
    thetaPair (intVec (Pi.single k 1)) (Ω *ᵥ realVec a) =
      thetaPair (realVec a) (Ω *ᵥ intVec (Pi.single k 1)) := by
  rw [thetaPair_eq_dotProduct, thetaPair_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
    hΩ.eq, dotProduct_comm]

theorem unimodular_eq_cexp {u : ℂ} (hu : ‖u‖ = 1) : u = cexp (2 * π * I * (arg u / (2 * π) : ℝ)) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I u, hu]
  rw [Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  field_simp

/-- **Characterisation of `‖θ‖`**: if `F` is entire and `e^{-π yᵀY⁻¹y}|F|` is invariant under the
period lattice, then `e^{-π yᵀY⁻¹y}|F(z)| = c · ‖θ‖_Ω(z + s)`. -/
theorem exists_eq_mul_thetaNorm {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (hper : ∀ v ∈ periodLattice Ω, ∀ z, Real.exp (-π * thetaWeight Ω (z + v)) * ‖F (z + v)‖ =
      Real.exp (-π * thetaWeight Ω z) * ‖F z‖) :
    ∃ (c : ℝ) (s : ι → ℂ), ∀ z,
      Real.exp (-π * thetaWeight Ω z) * ‖F z‖ = c * thetaNorm Ω (z + s) := by
  set e : ι → ι → ℂ := fun k => intVec (Pi.single k 1)
  -- (a) the moduli on the generators
  have hmod1 : ∀ k z, ‖F (z + e k)‖ = ‖F z‖ := by
    intro k z
    have h := hper (e k) (intVec_mem_periodLattice Ω _) z
    have hw : thetaWeight Ω (z + e k) = thetaWeight Ω z := by
      have := thetaWeight_add_lattice hΩ z (Pi.single k 1) 0
      have h0 : intRVec (0 : ι → ℤ) = 0 := by funext i; simp [intRVec]
      simp only [intVec_zero, mulVec_zero, add_zero, h0, zero_dotProduct, mul_zero] at this
      simpa [e] using this
    rw [hw] at h
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h
  have hmod2 : ∀ k z, ‖F (z + Ω *ᵥ e k)‖ = ‖thetaFactor Ω (Pi.single k 1) z * F z‖ := by
    intro k z
    have h := hper (Ω *ᵥ e k) (mulVec_intVec_mem_periodLattice Ω _) z
    have hw := thetaWeight_add_lattice hΩ z 0 (Pi.single k 1)
    simp only [intVec_zero, zero_add] at hw
    rw [hw] at h
    rw [norm_mul, norm_thetaFactor]
    set b := intRVec (Pi.single k 1) ⬝ᵥ imVec z
    set c := intRVec (Pi.single k 1) ⬝ᵥ (imMat Ω *ᵥ intRVec (Pi.single k 1))
    have e1 : Real.exp (-π * (thetaWeight Ω z + 2 * b + c)) * Real.exp (π * c + 2 * π * b) =
        Real.exp (-π * thetaWeight Ω z) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 < Real.exp (-π * (thetaWeight Ω z + 2 * b + c)) := Real.exp_pos _
    rw [← e1, mul_assoc] at h
    exact mul_left_cancel₀ hpos.ne' h
  -- (b) the phases
  have hd1 : ∀ k, Differentiable ℂ fun z => F (z + e k) := fun k =>
    hF.comp (differentiable_id.add_const _)
  have hd2 : ∀ k, Differentiable ℂ fun z => F (z + Ω *ᵥ e k) := fun k =>
    hF.comp (differentiable_id.add_const _)
  choose u hu hu1 using fun k => eq_mul_of_norm_eq (hd1 k) hF (hmod1 k)
  choose u' hu' hu2 using fun k => eq_mul_of_norm_eq (hd2 k)
    (g := fun z => thetaFactor Ω (Pi.single k 1) z * F z)
    ((differentiable_thetaFactor Ω (Pi.single k 1)).mul hF) (fun z => hmod2 k z)
  -- (c) the characteristic
  set a : ι → ℝ := fun k => arg (u k) / (2 * π)
  set b : ι → ℝ := fun k => -(arg (u' k) / (2 * π))
  have hua : ∀ k, u k = cexp (2 * π * I * a k) := fun k => unimodular_eq_cexp (hu k)
  have hub : ∀ k, u' k = cexp (-(2 * π * I * b k)) := fun k => by
    rw [unimodular_eq_cexp (hu' k)]
    congr 1
    simp only [b]
    push_cast
    ring
  set c : ι → ℂ := Ω *ᵥ realVec a + realVec b
  set G : (ι → ℂ) → ℂ := fun z => F (z - c) * cexp (-2 * π * I * thetaPair (realVec a) z)
  have hG : Differentiable ℂ G := by
    refine (hF.comp (differentiable_id.sub_const _)).mul ?_
    unfold thetaPair
    fun_prop
  have hG1 : ∀ k z, G (z + intVec (Pi.single k 1)) = G z := by
    intro k z
    simp only [G]
    rw [show z + intVec (Pi.single k 1) - c = z - c + e k by simp only [e]; abel, hu1 k,
      thetaPair_add_right, thetaPair_realVec_single, hua]
    rw [mul_add, Complex.exp_add]
    have : cexp (2 * π * I * a k) * cexp (-2 * π * I * a k) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    linear_combination (F (z - c) * cexp (-2 * π * I * thetaPair (realVec a) z)) * this
  have hG2 : ∀ k z, G (z + Ω *ᵥ intVec (Pi.single k 1)) =
      cexp (-π * I * thetaQuad Ω (intVec (Pi.single k 1)) -
        2 * π * I * thetaPair (intVec (Pi.single k 1)) z) * G z := by
    intro k z
    simp only [G]
    rw [show z + Ω *ᵥ intVec (Pi.single k 1) - c = z - c + Ω *ᵥ e k by simp only [e]; abel,
      hu2 k]
    simp only [thetaFactor]
    rw [thetaPair_add_right, hub]
    have hc : thetaPair (intVec (Pi.single k 1)) (z - c) =
        thetaPair (intVec (Pi.single k 1)) z -
          (thetaPair (realVec a) (Ω *ᵥ intVec (Pi.single k 1)) + b k) := by
      rw [sub_eq_add_neg, thetaPair_add_right, thetaPair_neg_right, thetaPair_add_right,
        thetaPair_single_mulVec_symm hΩ.1, thetaPair_single_realVec]
      ring
    rw [hc]
    set Q := thetaQuad Ω (intVec (Pi.single k 1))
    set P := thetaPair (intVec (Pi.single k 1)) z
    set R := thetaPair (realVec a) (Ω *ᵥ intVec (Pi.single k 1))
    set S := thetaPair (realVec a) z
    have : cexp (-(2 * π * I * b k)) * cexp (-π * I * Q - 2 * π * I * (P - (R + b k))) *
        cexp (-2 * π * I * (S + R)) =
        cexp (-π * I * Q - 2 * π * I * P) * cexp (-2 * π * I * S) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
    linear_combination F (z - c) * this
  -- (d) uniqueness of `θ`
  set A := ∫ x, G (realVec x) ∂(MeasureTheory.Measure.pi fun _ : ι =>
    MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1))
  have hGθ : ∀ z, G z = A * riemannTheta Ω z := eq_mul_riemannTheta_of_functional_eq hΩ hG hG1 hG2
  -- (e) back to `F`
  have hdet : 0 < (imMat Ω).det := hΩ.2.det_pos
  have hd4 : 0 < (imMat Ω).det ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hdet _
  refine ⟨‖A‖ * Real.exp (-π * (a ⬝ᵥ (imMat Ω *ᵥ a))) / (imMat Ω).det ^ (1 / 4 : ℝ), c,
    fun z => ?_⟩
  have hFz : F z = A * riemannTheta Ω (z + c) * cexp (2 * π * I * thetaPair (realVec a) (z + c)) := by
    rw [← hGθ]
    simp only [G, add_sub_cancel_right, mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  have hnorm : ‖cexp (2 * π * I * thetaPair (realVec a) (z + c))‖ =
      Real.exp (-2 * π * (a ⬝ᵥ (imVec z + imMat Ω *ᵥ a))) := by
    rw [Complex.norm_exp]
    congr 1
    have him : imVec (z + c) = imVec z + imMat Ω *ᵥ a := by
      simp only [c, imVec_add, imVec_realVec, add_zero, imVec_mulVec_realVec']
    rw [← him]
    simp [thetaPair, Complex.mul_re, Complex.re_sum, realVec, imVec, dotProduct,
      Finset.mul_sum]
  have hw := thetaWeight_add_real hΩ z a b
  rw [hFz, norm_mul, norm_mul, hnorm, thetaNorm, hw]
  have e1 : Real.exp (-π * thetaWeight Ω z) * Real.exp (-2 * π * (a ⬝ᵥ (imVec z + imMat Ω *ᵥ a))) =
      Real.exp (-π * (a ⬝ᵥ (imMat Ω *ᵥ a))) * Real.exp (-π * (thetaWeight Ω z +
        2 * (a ⬝ᵥ imVec z) + a ⬝ᵥ (imMat Ω *ᵥ a))) := by
    rw [← Real.exp_add, ← Real.exp_add, dotProduct_add]; congr 1; ring
  calc Real.exp (-π * thetaWeight Ω z) * (‖A‖ * ‖riemannTheta Ω (z + c)‖ *
        Real.exp (-2 * π * (a ⬝ᵥ (imVec z + imMat Ω *ᵥ a))))
      = ‖A‖ * ‖riemannTheta Ω (z + c)‖ * (Real.exp (-π * thetaWeight Ω z) *
        Real.exp (-2 * π * (a ⬝ᵥ (imVec z + imMat Ω *ᵥ a)))) := by ring
    _ = _ := by
      rw [e1, div_mul_eq_mul_div, eq_div_iff hd4.ne']
      ring

end Char

end ArithCoh.Theta
