import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLF

def discriminantFactor (e : ℝ) : ℝ := 256-27*e^4

def normalizedDefect (C e P delta : ℝ) : ℝ :=
  C-(8/3)*Real.log (discriminantFactor e)-6*Real.log P-4*delta

/-- Exact subtraction cancels the common normalization constant. This algebra
requires nonzero period/discriminant values, not a supplied target estimate. -/
theorem exact_defect_variation (C e P P0 delta delta0 : ℝ)
    (hQ : discriminantFactor e≠0) (hP : P≠0) (hP0 : P0≠0) :
    normalizedDefect C e P delta-normalizedDefect C 0 P0 delta0=
      -(8/3)*Real.log (1-27*e^4/256)-6*Real.log (P/P0)-4*(delta-delta0) := by
  have hq : 1-27*e^4/256=discriminantFactor e/256 := by
    unfold discriminantFactor;ring
  rw [hq,Real.log_div hQ (by norm_num),Real.log_div hP hP0]
  simp only [normalizedDefect,discriminantFactor,pow_zero,zero_pow (by decide : (4:ℕ)≠0),mul_zero,sub_zero]
  ring

/-- Wentworth comparison transports the same variation to spectral data.
This does not assert the analytic torsion theorem for a constructed curve. -/
theorem spectral_delta_difference (c Z Z0 delta delta0 : ℝ)
    (hZ : Z≠0) (hZ0 : Z0≠0)
    (hd : delta=c-6*Real.log Z) (hd0 : delta0=c-6*Real.log Z0) :
    -4*(delta-delta0)=24*Real.log (Z/Z0) := by
  rw [hd,hd0,Real.log_div hZ hZ0]
  ring

/-- Conditional arithmetic consumer: the precise height, boundary and Noether
identifications are explicit premises. No geometric producer is claimed here. -/
theorem noether_defect_identity (t e P delta h W D : ℝ)
    (ht : 0<t) (hQ : 0<discriminantFactor e)
    (hD : D=(1/6)*Real.log (t^3*discriminantFactor e))
    (hh : h=(2/3)*Real.log t-(1/6)*Real.log (t^3*discriminantFactor e)+
      2*Real.log 3-(1/2)*Real.log P)
    (hN : 12*h=W+D+delta-12*Real.log (2*Real.pi)) :
    W-3*(D+delta)=normalizedDefect
      (24*Real.log 3+12*Real.log (2*Real.pi)) e P delta := by
  have hl : Real.log (t^3*discriminantFactor e)=
      3*Real.log t+Real.log (discriminantFactor e) := by
    rw [Real.log_mul (pow_ne_zero _ ht.ne') hQ.ne',Real.log_pow]
    norm_num
  rw [hh,hD,hl] at hN
  rw [hD,hl]
  unfold normalizedDefect
  linear_combination -hN

end ArithCoh.Parshin.PicardXLF
