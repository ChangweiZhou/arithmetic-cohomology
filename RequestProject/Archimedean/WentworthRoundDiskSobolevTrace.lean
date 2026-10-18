module

public import RequestProject.Archimedean.WentworthSmoothDiskDtN

set_option autoImplicit false

/-!
# Smooth disk normal belongs to two-sided H¹ without redeclaring core facts
The existing WentworthSmoothDiskDtN proves the disk value theorem, while
WentworthCollarSmoothDomain already supplies normal smoothness and H¹.
This file supplies ONLY the disk outward-normal sign bridge.
-/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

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
