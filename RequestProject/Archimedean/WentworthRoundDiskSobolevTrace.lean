module

public import RequestProject.Archimedean.WentworthCircleSmoothDomain
public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen

set_option autoImplicit false

/-!
# Actual smooth disk boundary value and normal lie in the two-sided H¹ domain

The source is the literal C² Cartesian field and its radial derivative.
The weighted |n| Fourier domain is the previously proved maximal domain
on the genuine complex Haar L² circle, with all positive/negative modes.
No harmonicity, abstract DtN symbol or boundary elliptic regularity is
assumed. These are core-level regularity facts, not bounds on the
closure of a boundary operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle

/-- Every actual C² planar field has its genuine circle value trace
in the full two-sided first-weak-derivative Fourier domain. -/
theorem roundDiskTrace_mem_absDDomain
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    roundDiskTrace u hu b ∈ absDDomain := by
  have hc : ContDiff ℝ 1 (fun θ : ℝ => logPullback u (b, θ)) :=
    ((contDiff_logPullback hu).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
        (contDiff_const.prodMk contDiff_id)
  change periodicTrace (fun θ => logPullback u (b, θ))
    ((contDiff_logPullback hu).continuous.comp
      (continuous_const.prodMk continuous_id))
    (logPullback_periodic u b) ∈ absDDomain
  exact periodicTrace_mem_absDDomain _ hc (logPullback_periodic u b)

/-- The ACTUAL exterior-oriented normal derivative is C¹ in the
angular coordinate. This uses the radial chain rule at nonzero radius,
not an assumed derivative of boundary data. -/
theorem innerNormal_contDiff_one
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (ε : ℝ) (hε : ε ≠ 0) :
    ContDiff ℝ 1 (innerNormal u ε) := by
  have hEq : innerNormal u ε =
      (fun θ : ℝ => -ε⁻¹ * dx u (Real.log ε, θ)) := by
    funext θ
    exact innerNormal_eq (hu.differentiable (by norm_num)) ε hε θ
  rw [hEq]
  exact contDiff_const.mul
    ((contDiff_dx hu).comp (contDiff_const.prodMk contDiff_id))

/-- Every actual exterior-oriented normal L² trace is in the genuine
two-sided Fourier H¹ domain. -/
theorem innerNormalTrace_mem_absDDomain
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ))
      (2 * Real.pi))
    (ε : ℝ) (hε : ε ≠ 0) :
    innerNormalTrace u hu hper ε hε ∈ absDDomain := by
  change periodicTrace (innerNormal u ε)
    (innerNormal_continuous hu ε hε)
    (innerNormal_periodic hu hper ε hε) ∈ absDDomain
  exact periodicTrace_mem_absDDomain _
    (innerNormal_contDiff_one u hu ε hε)
    (innerNormal_periodic hu hper ε hε)

/-- The disk outward normal is the negative of the exterior
inner normal, and thus has the SAME weighted Fourier regularity. -/
theorem roundDiskNormalTrace_mem_absDDomain
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    roundDiskNormalTrace u hu b ∈ absDDomain := by
  change -(innerNormalTrace (logPullback u) (contDiff_logPullback hu)
    (logPullback_periodic u) (Real.exp b)
    (Real.exp_ne_zero b)) ∈ absDDomain
  exact absDDomain.neg_mem
    (innerNormalTrace_mem_absDDomain
      (logPullback u) (contDiff_logPullback hu)
      (logPullback_periodic u) (Real.exp b)
      (Real.exp_ne_zero b))

end ArithCoh.Archimedean.WentworthCollar

end
