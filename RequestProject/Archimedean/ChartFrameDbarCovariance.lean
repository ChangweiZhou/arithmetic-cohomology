module

public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-!
# The local differential law for a holomorphic frame change

These are product/chain-rule lemmas for the actual chart differential.
The coefficient convention is `f = g * (t ∘ T)`: `g` converts the target
frame's coefficient to the source frame's coefficient. An equality near
the point suffices, so functions may be defined using different chart domains.
The geometric frame transitions and their analyticity are constructed in
separate modules; no global cohomology or metric comparison is asserted here.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem localDbar_eq_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) : localDbar f z = localDbar g z := by
  unfold localDbar
  rw [h.fderiv_eq]

/-- The frame multiplier contributes no anti-holomorphic derivative. -/
theorem localDbar_mul_comp_of_hasDerivAt {g t T : ℂ → ℂ} {z a b : ℂ}
    (ht : DifferentiableAt ℝ t (T z))
    (hT : HasDerivAt T a z) (hg : HasDerivAt g b z) :
    localDbar (fun w => g w * t (T w)) z =
      g z * localDbar t (T z) * star a := by
  have htT : DifferentiableAt ℝ (t ∘ T) z :=
    ht.comp z hT.complexToReal_fderiv.differentiableAt
  have hcomm : (fun w => g w * t (T w)) = (fun w => (t ∘ T) w * g w) := by
    funext w
    exact mul_comm _ _
  rw [hcomm, localDbar_mul_of_hasDerivAt htT hg,
    localDbar_comp_of_hasDerivAt ht hT]
  ring

/-- Actual coefficient agreement near a point determines the weighted dbar
transition; the derivative transition itself is a conclusion. -/
theorem localDbar_frame_covariance {f g t T : ℂ → ℂ} {z a b : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w => g w * t (T w))
    (ht : DifferentiableAt ℝ t (T z))
    (hT : HasDerivAt T a z) (hg : HasDerivAt g b z) :
    localDbar f z = g z * localDbar t (T z) * star a := by
  rw [localDbar_eq_of_eventuallyEq hfg]
  exact localDbar_mul_comp_of_hasDerivAt ht hT hg

/-- The same law as equality of continuous real-linear `(0,1)` forms. -/
theorem localDbarForm_frame_covariance {f g t T : ℂ → ℂ} {z a b : ℂ}
    (hfg : f =ᶠ[𝓝 z] fun w => g w * t (T w))
    (ht : DifferentiableAt ℝ t (T z))
    (hT : HasDerivAt T a z) (hg : HasDerivAt g b z) :
    localDbarForm f z =
      g z • (localDbarForm t (T z)).comp (fderiv ℝ T z) := by
  unfold localDbarForm
  rw [localDbar_frame_covariance hfg ht hT hg,
    hT.complexToReal_fderiv.fderiv, form01_comp_complex_smul]
  simp only [form01, smul_smul, mul_assoc]

end ArithCoh.Archimedean
