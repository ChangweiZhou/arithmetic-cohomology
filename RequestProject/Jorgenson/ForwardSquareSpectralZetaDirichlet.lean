module

public import RequestProject.Jorgenson.ForwardSquareZetaRegularization
public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichlet
public import RequestProject.Jorgenson.ForwardFlatTorusZetaInputs

/-! Uncompiled identification of the constructed square zeta with the actual
positive Fourier spectrum of the original Euclidean square operator. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian

def squareEigenvalue (k : FlatTorusFrequency) : ℝ :=
  flatTorusEigenvalue 0 1 (k 0) (k 1)

theorem squarePositiveHeat_eq_theta (t : ℝ) :
    positiveHeatFunction squareEigenvalue t = squareThetaComplex (4 * Real.pi * t) - 1 := by
  unfold positiveHeatFunction
  have hz : Nat.card (ZeroIndex squareEigenvalue) = 1 :=
    flatTorusSpectral_zero_card 0 1 one_ne_zero
  rw [hz]
  simp only [spectralTrace, squareEigenvalue, Nat.cast_one]
  rw [squareTorusFourierHeat_eq_gaussian]
  simp only [squareThetaComplex, squareThetaReal, Complex.ofReal_sub, Complex.ofReal_one]

theorem squarePositiveHeat_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction squareEigenvalue) s =
      (4 * (Real.pi : ℂ)) ^ (-s) * squareCompletedMellin s := by
  have he : positiveHeatFunction squareEigenvalue =
      (fun t => (fun u => squareThetaComplex u - 1) ((4 * Real.pi) * t)) :=
    funext squarePositiveHeat_eq_theta
  rw [he, mellin_comp_mul_left (fun u => squareThetaComplex u - 1) s
    (a := 4 * Real.pi) (mul_pos (by norm_num) Real.pi_pos),
    (squareCompletedMellin_hasMellin hs).2]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]

theorem squareRegularizedZeta_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : PositiveIndex squareEigenvalue => (squareEigenvalue k.val : ℂ) ^ (-s))
      (squareRegularizedZeta s) := by
  have hz : s ≠ 0 := by intro h; norm_num [h] at hs
  rw [squareRegularizedZeta_eq_completed hz, ← squarePositiveHeat_mellin hs]
  exact (flatTorusSpectralControl 0 1 one_ne_zero).positive_dirichlet_hasSum hs

theorem squareRegularizedZeta_dirichlet {s : ℂ} (hs : 1 < s.re) :
    squareRegularizedZeta s =
      ∑' k : PositiveIndex squareEigenvalue, (squareEigenvalue k.val : ℂ) ^ (-s) :=
  (squareRegularizedZeta_hasSum hs).tsum_eq.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
