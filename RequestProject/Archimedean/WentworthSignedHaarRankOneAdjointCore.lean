module

public import RequestProject.Archimedean.WentworthSignedHaarComposedNuclearCore
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false

/-!
# ORIGINAL geometric signed-Haar correction as ACTUAL rank-one operators

On complex Haar Hilbert H, composition with an arbitrary bounded
complex-linear map E sends rankOne(x,y) to rankOne(x,E†y).
Mathlib already proves this in the actual Hilbert-adjoint topology.

Applied to the canonical ORIGINAL geometric complex continuation
E_R^(-1), the two physical signs give literal rank-one terms

  w_epsilon(n) rankOne(e_{+m}, E_R† e_{+m}),
  w_epsilon(n) rankOne(e_{-m}, E_R† e_{-m}),
  m=n+1.

The nonorthogonality of the ORIGINAL outer restriction does not
destroy the rank-one structure or require Fourier diagonalization.

This is a structural step toward the genuine trace/Schatten ideal
and Fredholm determinant. Absolute operator-norm summability of
rank-one terms witnesses nuclearity in the elementary sense;
a library Schatten-1 determinant and its continuity are still not
constructed, and the series must still be attached to the original
jump normal before invoking Wentworth Corollary 3.6.

No Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open InnerProductSpace
open ArithCoh.Archimedean.WentworthFourierTransferOperator

/-- The + and - signed blocks after geometric continuation are
literally one rank-one projector each; the input vector is pulled
back under the Hilbert adjoint E†, not assumed to commute with E. -/
theorem signedHaarTransferComposed_rankOne_adjoint
    (eps : ℝ) (E : H →L[ℂ] H) (n : ℕ) :
    signedHaarTransferComposed eps E n =
      (transferAbsWeight eps n : ℂ) •
        (rankOne ℂ (mode (n.succ : ℤ))
          (E.adjoint (mode (n.succ : ℤ))) +
         rankOne ℂ (mode (-(n.succ : ℤ)))
          (E.adjoint (mode (-(n.succ : ℤ))))) := by
  calc
    signedHaarTransferComposed eps E n =
      (transferAbsWeight eps n : ℂ) •
        (((rankOne ℂ (mode (n.succ : ℤ))
           (mode (n.succ : ℤ))).comp E) +
         ((rankOne ℂ (mode (-(n.succ : ℤ)))
           (mode (-(n.succ : ℤ)))).comp E)) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [signedHaarTransferComposed,
        signedTwoModeTransfer, signedTwoModeProjector,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_add]
    _ = _ := by
      rw [InnerProductSpace.rankOne_comp,
        InnerProductSpace.rankOne_comp]

private theorem weighted_rankOne_adjoint_norm_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : V →L[ℂ] V) (x : V) (hx : ‖x‖ = 1)
    (w : ℝ) (hw : 0 ≤ w) :
    ‖(w : ℂ) • rankOne ℂ x (T.adjoint x)‖ ≤ w * ‖T‖ := by
  rw [← InnerProductSpace.rankOne_comp, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    ‖(rankOne ℂ x x).comp T‖ ≤ ‖rankOne ℂ x x‖ * ‖T‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖T‖ := by rw [norm_rankOne, hx, one_mul, one_mul]

/-- Each ACTUAL geometric signed rank-one operator contributes
at most the original scalar weight times the continuation norm.
No assumption that the continuation diagonalizes in Fourier. -/
theorem signedHaarRankOneAdjoint_norm_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (E : H →L[ℂ] H) (n : ℕ) :
    ‖(transferAbsWeight eps n : ℂ) •
      rankOne ℂ (mode (n.succ : ℤ))
        (E.adjoint (mode (n.succ : ℤ)))‖ ≤
      transferAbsWeight eps n * ‖E‖ ∧
    ‖(transferAbsWeight eps n : ℂ) •
      rankOne ℂ (mode (-(n.succ : ℤ)))
        (E.adjoint (mode (-(n.succ : ℤ))))‖ ≤
      transferAbsWeight eps n * ‖E‖ := by
  have hw : 0 ≤ transferAbsWeight eps n :=
    transferAbsWeight_nonneg eps heps0 heps1 n
  have hMode (m : ℤ) : ‖mode m‖ = 1 :=
    fourierBasis.orthonormal.norm_eq_one m
  have hBound (m : ℤ) :
      ‖(transferAbsWeight eps n : ℂ) •
          rankOne ℂ (mode m) (E.adjoint (mode m))‖ ≤
        transferAbsWeight eps n * ‖E‖ :=
    weighted_rankOne_adjoint_norm_le E (mode m) (hMode m)
      (transferAbsWeight eps n) hw
  exact ⟨hBound (n.succ : ℤ), hBound (-(n.succ : ℤ))⟩

end ArithCoh.Archimedean.WentworthForward
end
