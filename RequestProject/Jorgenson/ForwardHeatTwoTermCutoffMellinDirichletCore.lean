module

public import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainderCore
public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichletCore
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! The original cutoff reconstruction and generic regularized-zeta transfer.
The private cutoff helpers remain with their public Mellin caller; the
accepted remainder and positive-Dirichlet owners provide the prerequisites. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter Complex
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigen : ι → ℝ}

/-- Literal original t<=1 singular heat model, with both the
leading coefficient and the zero-mode-subtracted constant
taken from the already constructed heat expansion. -/
private def originalTwoTermCutoff (E : TwoTermExpansion eigen) :
    ℝ → ℂ :=
  (Ioc 0 1).indicator (fun t : ℝ =>
    (((E.leading / t + E.constantTerm -
      (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ))

/-- The only analytic inputs are Mathlib's genuine cutoff-power
and constant Mellin integrals, NOT a free Laurent value. -/
private theorem originalTwoTermCutoff_hasMellin
    (E : TwoTermExpansion eigen) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (originalTwoTermCutoff E) s
      ((E.leading : ℂ)/(s-1) +
        (((E.constantTerm -
          (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)/s) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 0 < (s-1).re := by
    simpa only [sub_re,one_re] using sub_pos.mpr hs
  have hpower := hasMellin_cpow_Ioc (-1 : ℂ) (by
    simpa only [add_re,neg_re,one_re] using hs1)
  have hconst := hasMellin_one_Ioc hs0
  have hscaledPower :=
    hasMellin_const_smul hpower.1 (E.leading : ℂ)
  have hscaledConst :=
    hasMellin_const_smul hconst.1
      (((E.constantTerm -
        (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)
  have hAdd := hasMellin_add hscaledPower.1 hscaledConst.1
  have hmodel :
      originalTwoTermCutoff E =
        (fun t : ℝ =>
          (E.leading : ℂ) *
            (Ioc 0 1).indicator
              (fun u : ℝ => (u : ℂ)^(-1 : ℂ)) t +
          (((E.constantTerm -
              (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ) *
            (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have ht0 : t ≠ 0 := ht.1.ne'
      simp only [originalTwoTermCutoff,indicator_of_mem ht,
        Complex.cpow_neg_one]
      push_cast
      field_simp [ht0] <;> ring
    · simp [originalTwoTermCutoff,indicator_of_notMem ht]
  rw [hmodel]
  convert hAdd using 1
  rw [hscaledPower.2,hscaledConst.2,hpower.2,hconst.2]
  simp only [smul_eq_mul]
  ring

/-- Reconstruct the original positive heat from its ACTUAL
cutoff-subtracted remainder and original singular heat model. -/
private theorem originalTwoTermHeat_reconstruct
    (E : TwoTermExpansion eigen) :
    (fun t : ℝ =>
      twoTermHeatRemainder eigen E 1 t +
        originalTwoTermCutoff E t) =
      positiveHeatFunction eigen := by
  funext t
  unfold twoTermHeatRemainder originalTwoTermCutoff
  ring

/-- Genuine Mellin expansion of the ORIGINAL positive spectral
heat, including the area pole and the counted harmonic modes. -/
theorem originalTwoTermPositiveHeat_mellin_eq
    (S : SpectralControl eigen) (E : TwoTermExpansion eigen)
    (hE : 1 ≤ E.time) {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction eigen) s =
      mellin (twoTermHeatRemainder eigen E 1) s +
      (E.leading : ℂ)/(s-1) +
      (((E.constantTerm -
        (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)/s := by
  have hr : MellinConvergent (twoTermHeatRemainder eigen E 1) s :=
    S.twoTermHeatRemainder_mellinConvergent E
      (a := (1 : ℝ)) (by norm_num) hE
      (s := s) (by
        have he := E.exponent_pos
        simp only [Complex.sub_re] at *
        linarith)
  have hc := originalTwoTermCutoff_hasMellin E hs
  have ha := hasMellin_add hr hc.1
  have hf := originalTwoTermHeat_reconstruct E
  rw [hf] at ha
  rw [ha.2,hc.2]
  ring

/-- Generic PROVED transfer (no free zeta constant): any ACTUAL
spectrum with spectral control and constructed 2-term heat
expansion has its explicit zero-regularized expression equal to
the ORIGINAL positive-eigenvalue spectral Dirichlet series for
Re(s)>1. The actual scalar and cover data are plugged in below. -/
theorem originalTwoTermRegularizedZeta_eq_Dirichlet
    (S : SpectralControl eigen) (E : TwoTermExpansion eigen)
    (hE : 1 ≤ E.time) {s : ℂ} (hs : 1 < s.re) :
    (s*(mellin (twoTermHeatRemainder eigen E 1) s +
      (E.leading : ℂ)/(s-1)) +
      (((E.constantTerm -
        (Nat.card (ZeroIndex eigen) : ℝ)) : ℝ) : ℂ)) /
      Complex.Gamma (s+1) =
      ∑' k : PositiveIndex eigen, (eigen k.val : ℂ)^(-s) := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    norm_num at hs
  have hGamma : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hM := originalTwoTermPositiveHeat_mellin_eq S E hE hs
  have hD := S.positive_dirichlet_tsum hs
  rw [hD,hM,Complex.Gamma_add_one s hs0]
  field_simp [hs0,hGamma] <;> ring

end ArithCoh.Jorgenson.ForwardFlatTorus
end
