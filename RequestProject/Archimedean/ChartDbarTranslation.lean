module

public import RequestProject.Archimedean.ChartDbarEnergy
public import RequestProject.Archimedean.Imported.EllipticPDE.LpTranslation

/-!
# The actual chart translation modulus controlled by dbar energy

The real translation theorem ported from EllipticPDE is applied to the real
and imaginary parts of the original complex test function. The real-linear
derivative is bounded by its two coordinate energies; the proved dbar energy
identity then gives the constant four. This supplies the translation input
for local Rellich compactness, without assuming a global curve compact embedding.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

theorem test_re_fderiv (f : 𝓓(Ω, ℂ)) (z v : ℂ) :
    fderiv ℝ (fun x => (f x).re) z v = (fderiv ℝ f z v).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp z
    ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z).hasFDerivAt).fderiv
  exact congrArg (fun A : ℂ →L[ℝ] ℝ => A v) h

theorem test_im_fderiv (f : 𝓓(Ω, ℂ)) (z v : ℂ) :
    fderiv ℝ (fun x => (f x).im) z v = (fderiv ℝ f z v).im := by
  have h := (Complex.imCLM.hasFDerivAt.comp z
    ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z).hasFDerivAt).fderiv
  exact congrArg (fun A : ℂ →L[ℝ] ℝ => A v) h

/-- Hilbert-Schmidt bound in the actual real coordinate frame `(1,i)`. -/
theorem realLinear_norm_sq_le_coordinate_energy (A : ℂ →L[ℝ] ℂ) (v : ℂ) :
    ‖A v‖ ^ 2 ≤ ‖v‖ ^ 2 * (‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2) := by
  have hA : A v = (v.re : ℂ) * A 1 + (v.im : ℂ) * A Complex.I := by
    calc
      A v = A ((v.re : ℂ) + v.im * Complex.I) := congrArg A (Complex.re_add_im v).symm
      _ = _ := by
        rw [map_add]
        have hr := A.map_smul v.re (1 : ℂ)
        have hi := A.map_smul v.im Complex.I
        simpa only [Complex.real_smul, mul_one] using congrArg₂ (· + ·) hr hi
  rw [hA]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [sq_nonneg (v.re * (A Complex.I).re - v.im * (A 1).re),
    sq_nonneg (v.re * (A Complex.I).im - v.im * (A 1).im)]

/-- Integrability of the genuine translated difference follows from compact support. -/
theorem integrable_test_translation_norm_sq (f : 𝓓(Ω, ℂ)) (v : ℂ) :
    Integrable (fun z => ‖f (z + v) - f z‖ ^ 2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((f.contDiff.continuous.comp (by fun_prop)).sub f.contDiff.continuous).norm.pow 2
  · exact ((f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight v)).sub
      f.hasCompactSupport).comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)

/-- Extension of the imported real estimate to the original complex-valued function. -/
theorem test_translation_le_directional_energy (f : 𝓓(Ω, ℂ)) (v : ℂ) :
    (∫ z, ‖f (z + v) - f z‖ ^ 2) ≤ ∫ z, ‖fderiv ℝ f z v‖ ^ 2 := by
  let fr : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.reCLM f
  let fi : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.imCLM f
  have hr := EllipticPdes.Analysis.integral_sq_sub_translation_le_fderiv_apply
    (μ := volume) (fr.contDiff.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞))
    fr.hasCompactSupport v
  have hi := EllipticPdes.Analysis.integral_sq_sub_translation_le_fderiv_apply
    (μ := volume) (fi.contDiff.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞))
    fi.hasCompactSupport v
  change (∫ z, ((f (z + v)).re - (f z).re) ^ 2) ≤
    ∫ z, (fderiv ℝ (fun x => (f x).re) z v) ^ 2 at hr
  change (∫ z, ((f (z + v)).im - (f z).im) ^ 2) ≤
    ∫ z, (fderiv ℝ (fun x => (f x).im) z v) ^ 2 at hi
  simp_rw [test_re_fderiv] at hr
  simp_rw [test_im_fderiv] at hi
  have hLr : Integrable (fun z => ((f (z + v)).re - (f z).re) ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((fr.contDiff.continuous.comp (by fun_prop)).sub fr.contDiff.continuous).pow 2
    · exact ((fr.hasCompactSupport.comp_homeomorph (Homeomorph.addRight v)).sub
        fr.hasCompactSupport).comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  have hLi : Integrable (fun z => ((f (z + v)).im - (f z).im) ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((fi.contDiff.continuous.comp (by fun_prop)).sub fi.contDiff.continuous).pow 2
    · exact ((fi.hasCompactSupport.comp_homeomorph (Homeomorph.addRight v)).sub
        fi.hasCompactSupport).comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  have hRr : Integrable (fun z => (fderiv ℝ f z v).re ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Complex.continuous_re.comp
        (chartDirectional Ω v f).contDiff.continuous).pow 2
    · exact (chartDirectional Ω v f).hasCompactSupport.comp_left
        (g := fun a : ℂ => a.re ^ 2) (by simp)
  have hRi : Integrable (fun z => (fderiv ℝ f z v).im ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Complex.continuous_im.comp
        (chartDirectional Ω v f).contDiff.continuous).pow 2
    · exact (chartDirectional Ω v f).hasCompactSupport.comp_left
        (g := fun a : ℂ => a.im ^ 2) (by simp)
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, ← pow_two]
  rw [integral_add hLr hLi, integral_add hRr hRi]
  exact add_le_add hr hi

/-- The local equicontinuity estimate uses only the original dbar energy. -/
theorem test_translation_le_dbar_energy (f : 𝓓(Ω, ℂ)) (v : ℂ) :
    (∫ z, ‖f (z + v) - f z‖ ^ 2) ≤ (4 * ‖v‖ ^ 2) * ∫ z, ‖localDbar f z‖ ^ 2 := by
  have hx := integrable_test_norm_sq (chartDirectional Ω 1 f)
  have hy := integrable_test_norm_sq (chartDirectional Ω Complex.I f)
  have hv := integrable_test_norm_sq (chartDirectional Ω v f)
  simp only [chartDirectional_apply] at hx hy hv
  calc
    (∫ z, ‖f (z + v) - f z‖ ^ 2) ≤ ∫ z, ‖fderiv ℝ f z v‖ ^ 2 :=
      test_translation_le_directional_energy f v
    _ ≤ ∫ z, ‖v‖ ^ 2 * (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) :=
      integral_mono hv ((hx.add hy).const_mul _) fun z =>
        realLinear_norm_sq_le_coordinate_energy (fderiv ℝ f z) v
    _ = (4 * ‖v‖ ^ 2) * ∫ z, ‖localDbar f z‖ ^ 2 := by
      rw [integral_const_mul, test_localDbar_energy]
      ring

end ArithCoh.Archimedean
