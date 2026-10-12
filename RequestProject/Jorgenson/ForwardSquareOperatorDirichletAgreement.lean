module

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichlet
public import RequestProject.Jorgenson.ForwardFlatTorusZetaInputs
public import RequestProject.Jorgenson.ForwardSquareZetaRegularization

/-!
# The genuine square-torus spectral Dirichlet/Mellin bridge

No analytic identity is installed as an assumption. The source ties the
original closed geometric square-torus Laplacian's computed frequencies
to the independently constructed completed theta Mellin continuation.
The general heat/Mellin-to-Dirichlet exchange has an existing checked
Archimedean producer and a narrow Jorgenson reuse. A remaining, *separate*
special-value producer is the Kronecker/eta finite-part evaluation.

This is source-level proof only. Lean compilation was expressly excluded.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardThetaGaussian

namespace ArithCoh.Jorgenson.ForwardSquareSpectral

def squareEigenvalue (k : FlatTorusFrequency) : ℝ :=
  flatTorusEigenvalue 0 1 (k 0) (k 1)

def squareSpectralDirichlet (s : ℂ) : ℂ :=
  ∑' k : PositiveIndex squareEigenvalue,
    (squareEigenvalue k.val : ℂ) ^ (-s)

/-- Exact heat-trace identification with the square theta function, with
the single genuine harmonic zero mode removed. No asymptotic is used. -/
theorem square_positiveHeat_eq_theta (t : ℝ) :
    positiveHeatFunction squareEigenvalue t =
      squareThetaComplex (4 * Real.pi * t) - 1 := by
  have hz : Nat.card (ZeroIndex squareEigenvalue) = 1 := by
    change Nat.card (ZeroIndex (fun k : FlatTorusFrequency =>
      flatTorusEigenvalue 0 1 (k 0) (k 1))) = 1
    exact flatTorusSpectral_zero_card 0 1 (by norm_num)
  change
    (↑(spectralTrace squareEigenvalue t -
      (Nat.card (ZeroIndex squareEigenvalue) : ℝ)) : ℂ) =
      (↑(∑' k : Fin 2 → ℤ,
          finiteLatticeGaussian 2 (fun _ => 0) (4 * Real.pi * t) k) : ℂ) - 1
  rw [hz, Nat.cast_one, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  change (∑' k : Fin 2 → ℤ,
    Real.exp (-t * flatTorusEigenvalue 0 1 (k 0) (k 1))) =
    ∑' k : Fin 2 → ℤ,
      finiteLatticeGaussian 2 (fun _ => 0) (4 * Real.pi * t) k
  exact squareTorusFourierHeat_eq_gaussian t

/-- The Mellin transform of the *actual* positive heat spectrum has the
factor (4*pi)^(-s), with the pi from the Gaussian theta already included. -/
theorem square_positiveHeat_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction squareEigenvalue) s =
      (4 * (Real.pi : ℂ)) ^ (-s) * squareCompletedMellin s := by
  have heq : positiveHeatFunction squareEigenvalue =
      fun t : ℝ => (fun u : ℝ => squareThetaComplex u - 1)
        (4 * Real.pi * t) := by
    funext t
    exact square_positiveHeat_eq_theta t
  rw [heq]
  have hpi : (0 : ℝ) < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [mellin_comp_mul_left (fun u : ℝ => squareThetaComplex u - 1) s hpi]
  have hm := (squareCompletedMellin_hasMellin hs).2
  rw [hm]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Identification on Re(s)>1 of the original geometric Laplacian's
nonzero Fourier spectrum with the constructed regularized zeta function. -/
theorem squareSpectralDirichlet_eq_regularized {s : ℂ} (hs : 1 < s.re) :
    squareSpectralDirichlet s = squareRegularizedZeta s := by
  have h0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs
  have hS : SpectralControl squareEigenvalue :=
    flatTorusSpectralControl 0 1 (by norm_num)
  calc
    squareSpectralDirichlet s =
        mellin (positiveHeatFunction squareEigenvalue) s /
          Complex.Gamma s := by
      exact hS.positive_dirichlet_tsum hs
    _ = (4 * (Real.pi : ℂ)) ^ (-s) * squareCompletedMellin s /
          Complex.Gamma s := by
      rw [square_positiveHeat_mellin hs]
    _ = squareRegularizedZeta s := by
      rw [squareRegularizedZeta_eq_completed h0]

theorem squareSpectralDirichlet_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : PositiveIndex squareEigenvalue =>
        (squareEigenvalue k.val : ℂ) ^ (-s)) :=
  (flatTorusSpectralControl 0 1 (by norm_num)).positive_complexPower_summable hs

end ArithCoh.Jorgenson.ForwardSquareSpectral
