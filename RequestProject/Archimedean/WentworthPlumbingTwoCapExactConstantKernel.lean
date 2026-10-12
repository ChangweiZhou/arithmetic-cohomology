module

public import RequestProject.Archimedean.WentworthPlumbingTwoCapMeanZeroCoercivity
public import RequestProject.Archimedean.WentworthPlumbingTwoCapZeroAndLength

set_option autoImplicit false

/-!
# Exact one-dimensional constant kernel of the sewn TWO-CAP DtN normal

On the genuine complex signed Fourier boundary H=L²(S¹,C), the
two-cap sewn scaled normal is the sum of the two ORIGINAL compact
exterior closed DtN operators after the ACTUAL balanced angular
sewing. The preceding source proves its coercivity on the
mean-zero sector whenever its explicit rank-one mass budget is
strictly below 2, the spectral gap of 2|D|.

Here we remove the constant component of ANY maximal H¹ input
by using the original Fourier constant mode e_0, already proved
to be annihilated by BOTH original harmonic compact-exterior
normals and fixed by the sewing. This makes the residual datum
mean zero, and the preceding coercivity forces that residual
to vanish if the sewn normal vanishes.

Thus the operator has EXACTLY the physical one-dimensional
constant Fourier kernel, not just the weaker fact that
constants lie in its kernel. This is an essential primitive
for the PRIMED jump determinant and the length normalization.

No new invertibility or selfadjointness is assumed. The mass
smallness is explicitly retained as a quantitative hypothesis.
Still NOT the global smoothing-surface physical jump, and no
Schatten-1 or zeta determinant theorem is claimed.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

/-- The complete physically sewn TWO ORIGINAL compact exterior
bounded geometric DtN correction annihilates the genuine
physical constant Fourier vector.  This is a consequence of
the two source cap constants and exact sewing invariance,
not a zero-mode condition imposed on the abstract sum. -/
theorem twoCapSewnQ_constant_zero
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) :
    (twoCapSewnQ σ plus minus t) (mode 0) = 0 := by
  let phi : Angle := (t.arg : Angle)
  have hPlus : plus.Q (mode 0) = 0 :=
    plus.Q_constant_zero
  have hMinus : minus.Q (mode 0) = 0 :=
    minus.Q_constant_zero
  have hS : sewingHaarCLM phi (mode 0) = mode 0 :=
    sewingHaarCLM_mode_zero phi
  change
    plus.Q (mode 0) +
      sewingHaarCLM phi (minus.Q
        (sewingHaarCLM phi (mode 0))) = 0
  rw [hPlus, hS, hMinus, map_zero]
  simp

/-- The true complex constant Fourier component is removed
IN THE ORIGINAL weighted signed Fourier H¹ domain. Its
remainder has zero signed Fourier coefficient at frequency 0.
There is no assumption that the original f was mean-zero. -/
def subtractFourierConstant (f : absDDomain) : absDDomain :=
  f - (coeff f.val 0) • ⟨mode 0, mode_mem_domain 0⟩

theorem subtractFourierConstant_mean_zero
    (f : absDDomain) :
    coeff (subtractFourierConstant f).val 0 = 0 := by
  change coeff (f.val - coeff f.val 0 • mode 0) 0 = 0
  rw [coeff_sub_genuine, coeff_smul, coeff_mode]
  simp

/-- Removing the original physical constant does not change
the true unbounded signed Fourier |D| derivative. -/
theorem subtractFourierConstant_absD
    (f : absDDomain) :
    absD (subtractFourierConstant f) = absD f := by
  unfold subtractFourierConstant
  rw [absD_sub, absD_smul, absD_mode,
      frequency_zero, Complex.ofReal_zero, zero_smul,
      smul_zero, sub_zero]

/-- Removing the original constant does not change the sum
of the TWO physical compact exterior geometric normal
corrections, because their original constant normals are zero. -/
theorem subtractFourierConstant_twoCapSewnQ
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain) :
    (twoCapSewnQ σ plus minus t)
      (subtractFourierConstant f).val =
    (twoCapSewnQ σ plus minus t) f.val := by
  let Q := twoCapSewnQ σ plus minus t
  change Q (f.val - coeff f.val 0 • mode 0) = Q f.val
  rw [map_sub, map_smul, twoCapSewnQ_constant_zero,
      smul_zero, sub_zero]

/-- In particular removing the physical constant leaves the
actual sewn sum of both original closed DtN normal values
unchanged on the full H¹ domain. -/
theorem subtractFourierConstant_twoCapSewnScaledNormal
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain) :
    twoCapSewnScaledNormal σ plus minus t
      (subtractFourierConstant f) =
    twoCapSewnScaledNormal σ plus minus t f := by
  calc
    twoCapSewnScaledNormal σ plus minus t
      (subtractFourierConstant f) =
      (2 : ℂ) • absD (subtractFourierConstant f) +
        (twoCapSewnQ σ plus minus t)
          (subtractFourierConstant f).val :=
      twoCapSewnScaledNormal_action σ plus minus t
        (subtractFourierConstant f)
    _ = (2 : ℂ) • absD f +
        (twoCapSewnQ σ plus minus t) f.val := by
      rw [subtractFourierConstant_absD,
        subtractFourierConstant_twoCapSewnQ]
    _ = twoCapSewnScaledNormal σ plus minus t f :=
      (twoCapSewnScaledNormal_action σ plus minus t f).symm

/-- EXACT physical constant kernel of the sewn TWO-CAP
closed geometric DtN model for sufficiently small, original
explicit rank-one correction mass.

The condition on mass is proved attainable as the physical
two original collar ratios tend to zero, but it is retained
here rather than silently asserting unconditional positivity.

This describes the original signed Fourier one-dimensional
zero mode, not a separate two-mode kernel or a determinant. -/
theorem twoCapSewnScaledNormal_kernel_iff_physical_constant
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain)
    (hSmall :
      twoCapOneSideMassBound (Real.exp (a-plus.b)) +
        twoCapOneSideMassBound (Real.exp (a-minus.b)) < 2) :
    twoCapSewnScaledNormal σ plus minus t f = 0 ↔
      f.val = coeff f.val 0 • mode 0 := by
  constructor
  · intro hKer
    have hG :=
      twoCapSewnScaledNormal_meanZero_kernel_trivial
        σ plus minus t (subtractFourierConstant f)
        (subtractFourierConstant_mean_zero f) hSmall
        ((subtractFourierConstant_twoCapSewnScaledNormal
          σ plus minus t f).trans hKer)
    have hValue :
        (subtractFourierConstant f).val =
          f.val - coeff f.val 0 • mode 0 := rfl
    rw [hValue] at hG
    exact sub_eq_zero.mp hG
  · intro hConst
    have hAbsZero : absD f = 0 :=
      (absD_eq_zero_iff f).mpr hConst
    have hQzero :
        (twoCapSewnQ σ plus minus t) f.val = 0 := by
      rw [hConst, map_smul,
        twoCapSewnQ_constant_zero, smul_zero]
    rw [twoCapSewnScaledNormal_action, hAbsZero,
        smul_zero, hQzero, add_zero]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
