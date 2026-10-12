module

public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen

set_option autoImplicit false

/-! Real linearity of the actual normalized circle trace. All maps are the
existing continuous quotient-circle map followed by genuine L² realization. -/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle

 theorem periodicTrace_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f (2 * Real.pi)) (hq : Function.Periodic g (2 * Real.pi)) :
    periodicTrace (f + g) (hf.add hg) (hp.add hq) =
      periodicTrace f hf hp + periodicTrace g hg hq := by
  unfold periodicTrace
  rw [← map_add]
  congr 1
  ext θ
  simp [periodicTraceMap, AddCircle.liftIoc]

 theorem periodicTrace_real_smul (r : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    periodicTrace (r • f) (hf.const_smul r) (fun θ => by simp only [Pi.smul_apply, hp θ]) =
      r • periodicTrace f hf hp := by
  unfold periodicTrace
  rw [← ContinuousLinearMap.map_smul_of_tower]
  congr 1
  ext θ
  simp [periodicTraceMap, AddCircle.liftIoc, Complex.real_smul]

end ArithCoh.Archimedean.WentworthCircle
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

 theorem roundDiskTrace_add (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (t : ℝ) :
    roundDiskTrace (u + v) (hu.add hv) t = roundDiskTrace u hu t + roundDiskTrace v hv t := by
  exact periodicTrace_add (fun θ => logPullback u (t, θ)) (fun θ => logPullback v (t, θ))
    ((contDiff_logPullback hu).continuous.comp (continuous_const.prodMk continuous_id))
    ((contDiff_logPullback hv).continuous.comp (continuous_const.prodMk continuous_id))
    (logPullback_periodic u t) (logPullback_periodic v t)

 theorem roundDiskTrace_real_smul (r : ℝ) (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    roundDiskTrace (r • u) (hu.const_smul r) t = r • roundDiskTrace u hu t := by
  exact periodicTrace_real_smul r (fun θ => logPullback u (t, θ))
    ((contDiff_logPullback hu).continuous.comp (continuous_const.prodMk continuous_id))
    (logPullback_periodic u t)

end ArithCoh.Archimedean.WentworthCollar
end
