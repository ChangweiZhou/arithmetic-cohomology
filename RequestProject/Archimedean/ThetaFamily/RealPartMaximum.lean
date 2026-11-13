module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real-part maximum principle on a complex disk

Apply the existing complex maximum-modulus principle to exp of the actual
holomorphic function. This records the real-part conclusion and its derivative
consequence without assuming a harmonic maximum principle.
-/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology

namespace ArithCoh.Archimedean.ThetaFamily

theorem realPart_eqOn_of_isMaxOn {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r)) (hz : z ∈ ball c r)
    (hm : IsMaxOn (fun w => (f w).re) (ball c r) z) :
    ∀ w ∈ ball c r, (f w).re = (f z).re := by
  have hmax : IsMaxOn (norm ∘ (fun w => Complex.exp (f w))) (ball c r) z := by
    intro w hw
    simpa only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp] using hm hw
  have he := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball c r).isPreconnected isOpen_ball hd.cexp hz hmax
  intro w hw
  simpa only [Function.comp_apply, Function.const, Complex.norm_exp, Real.exp_eq_exp] using he hw

theorem derivative_eq_zero_of_realPart_isMaxOn {f : ℂ → ℂ} {c z f' : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r)) (hz : z ∈ ball c r)
    (hm : IsMaxOn (fun w => (f w).re) (ball c r) z)
    (hf : HasDerivAt f f' z) : f' = 0 := by
  have hmax : IsMaxOn (norm ∘ (fun w => Complex.exp (f w))) (ball c r) z := by
    intro w hw
    simpa only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp] using hm hw
  have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball c r).isPreconnected isOpen_ball hd.cexp hz hmax
  have hev : (fun w => Complex.exp (f w)) =ᶠ[𝓝 z] (fun _ => Complex.exp (f z)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) he
  have hzero : HasDerivAt (fun w => Complex.exp (f w)) 0 z :=
    (hasDerivAt_const z (Complex.exp (f z))).congr_of_eventuallyEq hev
  have heq := hf.cexp.unique hzero
  exact (mul_eq_zero.mp heq).resolve_left (Complex.exp_ne_zero _)

end ArithCoh.Archimedean.ThetaFamily
