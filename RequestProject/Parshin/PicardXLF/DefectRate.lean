import RequestProject.Parshin.PicardXLF.Defect
import RequestProject.Parshin.PicardXLF.EvenTaylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLF
open Set

def defectProfile (C : ℝ) (P delta : ℝ→ℝ) (e : ℝ) : ℝ :=
  normalizedDefect C e (P e) (delta e)

lemma defect_profile_even (C : ℝ) (P delta : ℝ→ℝ)
    (hP : ∀ e, P (-e)=P e) (hd : ∀ e, delta (-e)=delta e) :
    ∀ e, defectProfile C P delta (-e)=defectProfile C P delta e := by
  intro e
  have he4 : (-e)^4=e^4 := by ring
  simp [defectProfile,normalizedDefect,discriminantFactor,hP,hd,he4]

/-- C2 regularity is derived from the separate period/delta functions and
nonvanishing conditions, not supplied as regularity of the desired defect. -/
theorem defect_profile_contDiffOn (C r : ℝ) (P delta : ℝ→ℝ)
    (hP : ContDiffOn ℝ 2 P (Icc 0 r)) (hd : ContDiffOn ℝ 2 delta (Icc 0 r))
    (hnP : ∀ e ∈ Icc 0 r, P e≠0)
    (hnQ : ∀ e ∈ Icc 0 r, discriminantFactor e≠0) :
    ContDiffOn ℝ 2 (defectProfile C P delta) (Icc 0 r) := by
  have hQ : ContDiff ℝ 2 discriminantFactor := by unfold discriminantFactor;fun_prop
  exact (((contDiffOn_const.sub (contDiffOn_const.mul (hQ.contDiffOn.log hnQ))).sub
    (contDiffOn_const.mul (hP.log hnP))).sub (contDiffOn_const.mul hd))

/-- Analytic consumer for the eventual defect rate. The curve-specific period
and spectral regularity/identification remain explicitly separate inputs. -/
theorem defect_eventual_rate (C r : ℝ) (hr : 0<r) (P delta : ℝ→ℝ)
    (hPe : ∀ e, P (-e)=P e) (hde : ∀ e, delta (-e)=delta e)
    (hP : ContDiffOn ℝ 2 P (Icc 0 r)) (hd : ContDiffOn ℝ 2 delta (Icc 0 r))
    (hnP : ∀ e ∈ Icc 0 r, P e≠0)
    (hnQ : ∀ e ∈ Icc 0 r, discriminantFactor e≠0)
    (hP0 : DifferentiableAt ℝ P 0) (hd0 : DifferentiableAt ℝ delta 0) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ t : ℝ in Filter.atTop,
      |defectProfile C P delta (t^(-(3/4:ℝ)))-defectProfile C P delta 0|≤
        A*t^(-(3/2:ℝ)) := by
  have hQ : DifferentiableAt ℝ discriminantFactor 0 := by unfold discriminantFactor;fun_prop
  have hzero : (0:ℝ) ∈ Icc 0 r := by simp [hr.le]
  have h0 : DifferentiableAt ℝ (defectProfile C P delta) 0 :=
    (((differentiableAt_const C).sub ((hQ.log (hnQ 0 hzero)).const_mul (8/3))).sub
      ((hP0.log (hnP 0 hzero)).const_mul 6)).sub (hd0.const_mul 4)
  exact even_local_eventual_rate _ r hr (defect_profile_even C P delta hPe hde) h0
    (defect_profile_contDiffOn C r P delta hP hd hnP hnQ)

end ArithCoh.Parshin.PicardXLF
