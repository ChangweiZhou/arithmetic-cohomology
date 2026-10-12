module

public import RequestProject.Archimedean.WentworthCircleSmoothDomain
public import RequestProject.Archimedean.WentworthCollarExteriorGreen

set_option autoImplicit false

/-!
# Smooth geometric collar traces in the maximal circle multiplier domain

Both the actual value trace and the actual exterior normal trace of a C²
collar field belong to the previously constructed maximal |V| domain. Their
weighted Fourier summability is proved from angular derivatives, not assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle

/-- The genuine smooth value trace lies in the existing maximal operator domain. -/
theorem boundaryTrace_mem_absDDomain (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi)) (t : ℝ) :
    boundaryTrace u hu hper t ∈ absDDomain := by
  have hs : ContDiff ℝ 1 (fun θ => u (t, θ)) :=
    (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (contDiff_const.prodMk contDiff_id)
  exact periodicTrace_mem_absDDomain _ hs (hper t)

/-- Actual angular smoothness of the exterior normal derivative follows from
C² regularity and the already-proved radial chain rule. -/
theorem innerNormal_contDiff {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (ε : ℝ) (hε : ε ≠ 0) : ContDiff ℝ 1 (innerNormal u ε) := by
  have heq : innerNormal u ε = fun θ => -ε⁻¹ * dx u (Real.log ε, θ) :=
    funext (innerNormal_eq (hu.differentiable (by norm_num)) ε hε)
  rw [heq]
  exact contDiff_const.mul ((contDiff_dx hu).comp (contDiff_const.prodMk contDiff_id))

/-- The genuine exterior normal trace also belongs to the maximal |V| domain. -/
theorem innerNormalTrace_mem_absDDomain (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : ε ≠ 0) : innerNormalTrace u hu hper ε hε ∈ absDDomain := by
  exact periodicTrace_mem_absDDomain _ (innerNormal_contDiff hu ε hε)
    (innerNormal_periodic hu hper ε hε)

end ArithCoh.Archimedean.WentworthCollar

end
