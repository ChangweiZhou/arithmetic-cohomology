module

public import RequestProject.Archimedean.WentworthCircleWeakDomain
public import RequestProject.Archimedean.WentworthSmoothDiskDtN

set_option autoImplicit false

/-! Actual smooth harmonic disk data carry the genuine weak H¹ boundary
structure, with the exact radius converting angular to arclength differentiation. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

/-- The actual smooth boundary has a unique weak angular derivative; its norm is
radius times the actual outward normal derivative norm. No mean restriction on
the boundary value is imposed. -/
theorem roundDiskTrace_weakDerivative_normal_norm (u : Plane → ℝ)
    (hu : ContDiff ℝ 2 u) (b : ℝ) (huH : ∀ z ∈ roundDisk b, laplace u z = 0) :
    ∃ g : H, WeakAngularDerivative (roundDiskTrace u hu b) g ∧
      ‖g‖ = Real.exp b * ‖roundDiskNormalTrace u hu b‖ := by
  let f : absDDomain := ⟨roundDiskTrace u hu b, roundDiskTrace_mem_absDDomain u hu b⟩
  refine ⟨angularDerivative f, angularDerivative_isWeak f, ?_⟩
  rw [angularDerivative_norm]
  change ‖absD ⟨roundDiskTrace u hu b, roundDiskTrace_mem_absDDomain u hu b⟩‖ = _
  rw [← roundDiskNormalTrace_scaled_eq_absD u hu b huH, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos b)]

/-- On the radius-exp(b) circle, dividing the weak angular derivative by the
radius gives an actual weak tangential derivative with the same L² norm as DtN. -/
theorem roundDiskTrace_weakTangential_normal_norm (u : Plane → ℝ)
    (hu : ContDiff ℝ 2 u) (b : ℝ) (huH : ∀ z ∈ roundDisk b, laplace u z = 0) :
    ∃ g : H, WeakAngularDerivative (roundDiskTrace u hu b) ((Real.exp b : ℂ) • g) ∧
      ‖g‖ = ‖roundDiskNormalTrace u hu b‖ := by
  obtain ⟨g, hg, hn⟩ := roundDiskTrace_weakDerivative_normal_norm u hu b huH
  refine ⟨((Real.exp b : ℂ)⁻¹) • g, ?_, ?_⟩
  · simpa only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero b)),
      one_smul] using hg
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos b), hn]
    field_simp [Real.exp_ne_zero b]

end ArithCoh.Archimedean.WentworthCollar
end
