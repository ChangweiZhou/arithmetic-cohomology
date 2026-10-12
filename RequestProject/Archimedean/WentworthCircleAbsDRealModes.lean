module

public import RequestProject.Archimedean.WentworthCircleAbsDPartialOperator
public import RequestProject.Archimedean.WentworthCircleRealProjection
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Real signed Fourier modes lie in the TRUE maximal |D| graph

The genuine cosine and sine Haar L² functions are combinations of
frequency n and frequency -n in the ORIGINAL signed Fourier Hilbert
basis. The two signed frequencies have the SAME absolute-frequency
eigenvalue. This constructs their exact maximal |D| eigenpairs.

No symmetry or self-adjointness of the geometric exterior operator
is invoked, and no real-L² operator domain is postulated.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open WentworthCollar MeasureTheory

/-- The real component of the genuine signed mode is even in n. -/
theorem modePartH_re_neg (n : ℤ) :
    modePartH Complex.reCLM (-n) = modePartH Complex.reCLM n := by
  have h : modePartBoundaryMap Complex.reCLM (-n) =
      modePartBoundaryMap Complex.reCLM n := by
    ext θ
    change ((fourier (-n) θ).re : ℂ) = ((fourier n θ).re : ℂ)
    rw [fourier_neg]
    simp
  exact congrArg
    (fun φ : C(Angle, ℂ) =>
      ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ φ) h

/-- The imaginary component of the genuine signed mode is odd in n. -/
theorem modePartH_im_neg (n : ℤ) :
    modePartH Complex.imCLM (-n) = -modePartH Complex.imCLM n := by
  have h : modePartBoundaryMap Complex.imCLM (-n) =
      -(modePartBoundaryMap Complex.imCLM n) := by
    ext θ
    change ((fourier (-n) θ).im : ℂ) = -((fourier n θ).im : ℂ)
    rw [fourier_neg]
    simp
  change ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ
      (modePartBoundaryMap Complex.imCLM (-n)) =
      -ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ
        (modePartBoundaryMap Complex.imCLM n)
  rw [h, map_neg]

/-- The ACTUAL real cosine Haar function is an exact combination
of two signed complex Fourier modes. -/
theorem modePartH_re_eq_half_modes (n : ℤ) :
    modePartH Complex.reCLM n =
      ((2 : ℂ)⁻¹) • (mode n + mode (-n)) := by
  have hn : mode n =
      modePartH Complex.reCLM n +
        Complex.I • modePartH Complex.imCLM n :=
    (modePartH_re_add_im n).symm
  have hm : mode (-n) =
      modePartH Complex.reCLM n -
        Complex.I • modePartH Complex.imCLM n := by
    calc
      mode (-n) = modePartH Complex.reCLM (-n) +
          Complex.I • modePartH Complex.imCLM (-n) :=
        (modePartH_re_add_im (-n)).symm
      _ = modePartH Complex.reCLM n -
          Complex.I • modePartH Complex.imCLM n := by
        rw [modePartH_re_neg, modePartH_im_neg]
        module
  rw [hn, hm]
  match_scalars <;> field_simp [Complex.I_ne_zero] <;> ring

/-- The ACTUAL real sine Haar function is an exact combination
of n and -n, with its sign and 2i factor accounted for. -/
theorem modePartH_im_eq_signed_modes (n : ℤ) :
    modePartH Complex.imCLM n =
      ((2 * Complex.I : ℂ)⁻¹) • (mode n - mode (-n)) := by
  have hn : mode n =
      modePartH Complex.reCLM n +
        Complex.I • modePartH Complex.imCLM n :=
    (modePartH_re_add_im n).symm
  have hm : mode (-n) =
      modePartH Complex.reCLM n -
        Complex.I • modePartH Complex.imCLM n := by
    calc
      mode (-n) = modePartH Complex.reCLM (-n) +
          Complex.I • modePartH Complex.imCLM (-n) :=
        (modePartH_re_add_im (-n)).symm
      _ = modePartH Complex.reCLM n -
          Complex.I • modePartH Complex.imCLM n := by
        rw [modePartH_re_neg, modePartH_im_neg]
        module
  rw [hn, hm]
  match_scalars <;> field_simp [Complex.I_ne_zero] <;> ring

/-- Each TRUE cosine real-mode component is in the maximal
weighted signed Fourier domain; no boundary extension supplied. -/
theorem modePartH_re_mem_absDDomain (n : ℤ) :
    modePartH Complex.reCLM n ∈ absDDomain := by
  rw [modePartH_re_eq_half_modes]
  exact absDDomain.smul_mem ((2 : ℂ)⁻¹)
    (absDDomain.add_mem (mode_mem_domain n) (mode_mem_domain (-n)))

/-- Each TRUE sine real-mode component is in the maximal
weighted signed Fourier domain. -/
theorem modePartH_im_mem_absDDomain (n : ℤ) :
    modePartH Complex.imCLM n ∈ absDDomain := by
  rw [modePartH_im_eq_signed_modes]
  exact absDDomain.smul_mem ((2 * Complex.I : ℂ)⁻¹)
    (absDDomain.sub_mem (mode_mem_domain n) (mode_mem_domain (-n)))

/-- The actual cosine REAL boundary mode is an |n|-eigenvector
of the genuine two-sided complex Haar |D|. -/
theorem absD_modePartH_re (n : ℤ) :
    absD ⟨modePartH Complex.reCLM n, modePartH_re_mem_absDDomain n⟩ =
      (frequency n : ℂ) • modePartH Complex.reCLM n := by
  let x : absDDomain :=
    ((2 : ℂ)⁻¹) •
      (⟨mode n, mode_mem_domain n⟩ +
       ⟨mode (-n), mode_mem_domain (-n)⟩)
  have hx : (x : H) = modePartH Complex.reCLM n := by
    change ((2 : ℂ)⁻¹) • (mode n + mode (-n)) = _
    exact (modePartH_re_eq_half_modes n).symm
  have heq : x =
      ⟨modePartH Complex.reCLM n, modePartH_re_mem_absDDomain n⟩ :=
    Subtype.ext hx
  rw [← heq]
  change absD x = (frequency n : ℂ) • (x : H)
  dsimp only [x]
  rw [absD_smul, absD_add, absD_mode, absD_mode, frequency_neg]
  module

/-- The genuine maximal two-sided Fourier multiplier respects subtraction
on its original complex linear domain. -/
theorem absD_sub (f g : absDDomain) :
    absD (f - g) = absD f - absD g := by
  have h : f - g = f + (-1 : ℂ) • g := by
    simp
  rw [h, absD_add, absD_smul]
  simp

/-- The actual sine REAL boundary mode is also an |n|-eigenvector
of the genuine two-sided complex Haar |D|. -/
theorem absD_modePartH_im (n : ℤ) :
    absD ⟨modePartH Complex.imCLM n, modePartH_im_mem_absDDomain n⟩ =
      (frequency n : ℂ) • modePartH Complex.imCLM n := by
  let x : absDDomain :=
    ((2 * Complex.I : ℂ)⁻¹) •
      (⟨mode n, mode_mem_domain n⟩ -
       ⟨mode (-n), mode_mem_domain (-n)⟩)
  have hx : (x : H) = modePartH Complex.imCLM n := by
    change ((2 * Complex.I : ℂ)⁻¹) • (mode n - mode (-n)) = _
    exact (modePartH_im_eq_signed_modes n).symm
  have heq : x =
      ⟨modePartH Complex.imCLM n, modePartH_im_mem_absDDomain n⟩ :=
    Subtype.ext hx
  rw [← heq]
  change absD x = (frequency n : ℂ) • (x : H)
  dsimp only [x]
  rw [absD_smul, absD_sub, absD_mode, absD_mode, frequency_neg]
  module

end ArithCoh.Archimedean.WentworthCircle
end
