module

public import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore
public import RequestProject.Jorgenson.ForwardSquareThetaFEPairCore
public import Mathlib.Data.Fintype.Card

/-! Exact existing definitions and zero/heat normalization for the original square spectrum.
Names, statements and bodies are preserved. Compatibility facades retain old imports. -/

@[expose] public noncomputable section
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardHeatZeta
variable {ι : Type*}

def spectralTrace (eigenvalue : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * eigenvalue i)

def ZeroIndex (eigenvalue : ι → ℝ) := {i : ι // eigenvalue i = 0}

def positiveHeatFunction (eigenvalue : ι → ℝ) (t : ℝ) : ℂ :=
  Complex.ofReal (spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ))

end ArithCoh.Jorgenson.ForwardHeatZeta

namespace ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian

theorem flatTorusFrequency_zero_card (a b : ℝ) (hb : b ≠ 0) :
    Nat.card {k : FlatTorusFrequency // flatTorusEigenvalue a b (k 0) (k 1) = 0} = 1 := by
  letI : Unique {k : FlatTorusFrequency // flatTorusEigenvalue a b (k 0) (k 1) = 0} :=
    { default := ⟨0, (flatTorusFrequencyEigenvalue_zero_iff a b hb 0).mpr rfl⟩
      uniq := fun k => Subtype.ext ((flatTorusFrequencyEigenvalue_zero_iff a b hb k).mp k.property) }
  exact Nat.card_unique

theorem flatTorusSpectral_zero_card (a b : ℝ) (hb : b ≠ 0) :
    Nat.card (ZeroIndex (fun k : FlatTorusFrequency =>
      flatTorusEigenvalue a b (k 0) (k 1))) = 1 :=
  flatTorusFrequency_zero_card a b hb

theorem squareTorusFourierHeat_eq_gaussian (t : ℝ) :
    (∑' k : Fin 2 → ℤ, Real.exp (-t * flatTorusEigenvalue 0 1 (k 0) (k 1))) =
      ∑' k : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) (4 * Real.pi * t) k := by
  apply tsum_congr
  intro k
  unfold flatTorusEigenvalue finiteLatticeGaussian
  simp only [Fin.sum_univ_two, add_zero, zero_mul, sub_zero, one_mul, one_pow, div_one]
  congr 1
  ring

theorem squarePositiveHeat_eq_theta (t : ℝ) :
    positiveHeatFunction squareEigenvalue t = squareThetaComplex (4 * Real.pi * t) - 1 := by
  unfold positiveHeatFunction
  have hz : Nat.card (ZeroIndex squareEigenvalue) = 1 :=
    flatTorusSpectral_zero_card 0 1 one_ne_zero
  rw [hz]
  simp only [spectralTrace, squareEigenvalue, Nat.cast_one]
  rw [squareTorusFourierHeat_eq_gaussian]
  simp only [squareThetaComplex, squareThetaReal, Complex.ofReal_sub, Complex.ofReal_one]

end ArithCoh.Jorgenson.ForwardFlatTorus
