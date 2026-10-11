module

public import RequestProject.Archimedean.WentworthCircleWeakDerivative
public import RequestProject.Archimedean.WentworthCircleSmoothDomain

set_option autoImplicit false

/-!
# The maximal |V| domain is the genuine first weak-derivative domain

Both implications use actual circle L² and all C¹ periodic tests. In particular,
weak H¹ membership is not a supplied Fourier/Sobolev assumption.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open scoped ENNReal
attribute [-simp] coeff_eq_integral

theorem signed_weight_norm (n : ℤ) (z : ℂ) :
    ‖(Complex.I * (n : ℂ)) * z‖ = ‖(frequency n : ℂ) * z‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    norm_intCast_eq_frequency, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (frequency_nonneg n)]

/-- Signed angular differentiation and |V| have the same exact maximal domain. -/
theorem memℓp_signed_iff (f : H) :
    Memℓp (fun n : ℤ => (Complex.I * (n : ℂ)) * coeff f n) 2 ↔ f ∈ absDDomain := by
  change Memℓp _ 2 ↔ Memℓp _ 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal),
    memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [signed_weight_norm]

/-- The weak angular derivative constructed in genuine circle L². -/
def angularDerivative (f : absDDomain) : H :=
  transform.symm ⟨fun n => (Complex.I * (n : ℂ)) * coeff f.val n,
    (memℓp_signed_iff f.val).mpr f.property⟩

theorem coeff_angularDerivative (f : absDDomain) (n : ℤ) :
    coeff (angularDerivative f) n = (Complex.I * (n : ℂ)) * coeff f.val n := by
  change transform (transform.symm _) n = _
  rw [transform.apply_symm_apply]

/-- Maximal Fourier-domain membership produces the full weak integration-by-parts identity. -/
theorem angularDerivative_isWeak (f : absDDomain) :
    WeakAngularDerivative f.val (angularDerivative f) :=
  weakAngularDerivative_of_coeff (coeff_angularDerivative f)

/-- Conversely, an actual L² weak derivative forces maximal weighted square summability. -/
theorem WeakAngularDerivative.mem_absDDomain {f g : H} (h : WeakAngularDerivative f g) :
    f ∈ absDDomain := by
  apply (memℓp_signed_iff f).mp
  have he : (fun n : ℤ => (Complex.I * (n : ℂ)) * WentworthCircle.coeff f n) =
      fun n => WentworthCircle.coeff g n :=
    funext fun n => (h.coeff n).symm
  rw [he]
  exact (transform g).property

/-- Exact identification with the genuine weak angular H¹ domain. -/
theorem mem_absDDomain_iff_exists_weak (f : H) :
    f ∈ absDDomain ↔ ∃ g : H, WeakAngularDerivative f g := by
  constructor
  · intro hf
    exact ⟨angularDerivative ⟨f, hf⟩, angularDerivative_isWeak ⟨f, hf⟩⟩
  · rintro ⟨g, hg⟩
    exact hg.mem_absDDomain

/-- The weak angular derivative and |V| have exactly the same L² norm. -/
theorem angularDerivative_norm (f : absDDomain) : ‖angularDerivative f‖ = ‖absD f‖ := by
  have he : ‖angularDerivative f‖ ^ 2 = ‖absD f‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    apply tsum_congr
    intro n
    rw [coeff_angularDerivative, coeff_absD, signed_weight_norm]
  nlinarith [norm_nonneg (angularDerivative f), norm_nonneg (absD f)]

end ArithCoh.Archimedean.WentworthCircle
end
