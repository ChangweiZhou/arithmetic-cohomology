module

public import RequestProject.Jorgenson.ForwardOriginalEllipticMellinFinitePartCore
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Original positive-real pi/b Gamma scale at one, its actual derivative, and its real-right divided-difference limit. Historical area-one names denote auxiliary analytic normalization; no geometric metric construction is made. -/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- The exact original area-one Mellin Gamma factor. pi/b is
positive; using complex powers of arbitrary products without this
positivity would invalidate the normalization. -/
def originalEllipticMellinScale (b : ℝ) (s : ℂ) : ℂ :=
  (((Real.pi/b : ℝ) : ℂ)^(-s)) * Complex.Gamma s

theorem originalEllipticMellinScale_one (b : ℝ) :
    originalEllipticMellinScale b 1 =
      (((Real.pi/b : ℝ) : ℂ))⁻¹ := by
  simp [originalEllipticMellinScale,Complex.Gamma_one,
    Complex.cpow_neg_one]

/-- Actual complex derivative of (pi/b)^(-s) at one, including
the negative complex logarithm and the inverse scale. -/
theorem originalEllipticPiOverBNegPower_hasDerivAt_one
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt
      (fun s : ℂ => (((Real.pi/b : ℝ) : ℂ)^(-s)))
      (-(Complex.log (((Real.pi/b : ℝ) : ℂ))) /
        (((Real.pi/b : ℝ) : ℂ))) 1 := by
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ))
  have hP : P ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by dsimp [P]; positivity)
  have hneg : HasDerivAt (fun s : ℂ => -s) (-1) 1 :=
    (hasDerivAt_id (1:ℂ)).neg
  have hpow := hneg.const_cpow (c := P) (Or.inl hP)
  change HasDerivAt (fun s : ℂ => P ^ (-s)) (-(Complex.log P) / P) 1
  convert hpow using 1
  · simp only [Complex.cpow_neg_one, div_eq_mul_inv] <;> ring

/-- Exact scale derivative, calculated from the ACTUAL Gamma
derivative at one and the independently positive real period b. -/
theorem originalEllipticMellinScale_hasDerivAt_one
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt (originalEllipticMellinScale b)
      (-(Complex.log (((Real.pi/b : ℝ) : ℂ)) +
        (Real.eulerMascheroniConstant : ℂ)) /
          (((Real.pi/b : ℝ) : ℂ))) 1 := by
  have h := (originalEllipticPiOverBNegPower_hasDerivAt_one b hb).mul
    Complex.hasDerivAt_Gamma_one
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ))
  have hP : P ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by dsimp [P]; positivity)
  convert h using 1
  · simp [originalEllipticMellinScale,Complex.Gamma_one,
      Complex.cpow_neg_one] <;> field_simp [hP] <;> ring

/-- Transport a real exponent approaching one from above to the
punctured COMPLEX one-neighborhood used by complex derivatives. -/
theorem originalRealAboveOne_to_complexPunctured :
    Tendsto (fun s : ℝ => (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  have ht : Tendsto (fun s : ℝ => (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hn : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      (s : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℂ) ≠ 1
    exact_mod_cast ne_of_gt hs
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun s : ℝ => (s : ℂ)) ht hn

/-- Genuine divided difference of the actual b-scaled Gamma
factor, not an inserted derivative value. -/
theorem originalEllipticMellinScale_realSlope_tendsto
    (b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ =>
        (originalEllipticMellinScale b (s : ℂ) -
          originalEllipticMellinScale b 1) / ((s : ℂ)-1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-(Complex.log (((Real.pi/b : ℝ) : ℂ)) +
        (Real.eulerMascheroniConstant : ℂ)) /
          (((Real.pi/b : ℝ) : ℂ)))) := by
  have h := (originalEllipticMellinScale_hasDerivAt_one b hb).tendsto_slope.comp originalRealAboveOne_to_complexPunctured
  have he : slope (originalEllipticMellinScale b) (1 : ℂ) =
      (fun z : ℂ => (originalEllipticMellinScale b z -
        originalEllipticMellinScale b 1) / (z - 1)) := by
    funext z
    exact slope_def_field (originalEllipticMellinScale b) 1 z
  rw [he] at h
  simpa only [Function.comp_def] using h

end ArithCoh.Jorgenson.ForwardElliptic
end
