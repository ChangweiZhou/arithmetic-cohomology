module

public import RequestProject.Archimedean.WentworthGeometricSignedHaarTransferOperator
public import Mathlib.Topology.Algebra.InfiniteSum.Module

set_option autoImplicit false

/-!
# The genuine complex signed-Haar geometric transfer kills the zero mode

The ORIGINAL canonical complex harmonic outer restriction
preserves the constant Fourier coefficient. Each actual two-sign
rank-two Fourier transfer block has output supported ONLY in
{+(n+1), -(n+1)}, independent of the input and of the geometric
outer restriction. Thus the full absolutely operator-norm-summable
geometric correction has precisely ZERO constant Fourier output.

The proof uses true Haar Fourier coefficients and TWO continuous
evaluation maps (operator evaluation and coefficient evaluation)
to pass through the actual operator-valued infinite sum; it does
not infer equality of an operator sum by bare pointwise summation.

This is necessary for separating the constant eigenmode and
mean-zero zeta determinant of Wentworth's jump operator. It does
not yet prove the actual jump determinant identity or ratio 1/2.

Source-only candidate. No Lean/lake compilation or axioms audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open ArithCoh.Archimedean.WentworthForward
open ContinuousLinearMap

/-- Literal n-th coefficient evaluation on complex probability-Haar
L², with complex linearity inherited from the signed Fourier
Hilbert isometry. -/
def signedHaarCoeffLinear (k : ℤ) : H →ₗ[ℂ] ℂ where
  toFun := fun x => coeff x k
  map_add' := by intro x y; exact coeff_add x y k
  map_smul' := by intro a x; exact coeff_smul a x k

def signedHaarCoeffCLM (k : ℤ) : H →L[ℂ] ℂ :=
  (signedHaarCoeffLinear k).mkContinuous 1 (by
    intro x
    change ‖coeff x k‖ ≤ 1 * ‖x‖
    rw [one_mul]
    calc
      ‖coeff x k‖ = ‖(transform x) k‖ := rfl
      _ ≤ ‖transform x‖ :=
        lp.norm_apply_le_norm
          (by norm_num : (2 : ENNReal) ≠ 0) (transform x) k
      _ = ‖x‖ := transform.norm_map x)

/-- Continuous complex-linear evaluation of an original bounded
complex Haar endomorphism at a fixed genuine boundary vector. -/
def signedHaarOperatorEvaluationLinear (x : H) :
    (H →L[ℂ] H) →ₗ[ℂ] H where
  toFun := fun T => T x
  map_add' := by intro T U; exact ContinuousLinearMap.add_apply T U x
  map_smul' := by intro a T; exact ContinuousLinearMap.smul_apply a T x

def signedHaarOperatorEvaluationCLM (x : H) :
    (H →L[ℂ] H) →L[ℂ] H :=
  (signedHaarOperatorEvaluationLinear x).mkContinuous ‖x‖ (by
    intro T
    simpa only [mul_comm] using T.le_opNorm x)

/-- Even before composing with the original harmonic continuation,
the ACTUAL two-sign rank-two transfer annihilates the physical
constant mode. For n=0 the two frequencies are ±1, NOT 0. -/
theorem signedTwoModeTransfer_coeff_zero
    (eps : ℝ) (n : ℕ) (x : H) :
    coeff (signedTwoModeTransfer eps n x) 0 = 0 := by
  have hp : (n.succ : ℤ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hm : -(n.succ : ℤ) ≠ 0 := neg_ne_zero.mpr hp
  change coeff ((transferAbsWeight eps n : ℂ) •
    (signedTwoModeProjector n x)) 0 = 0
  rw [coeff_smul, signedTwoModeProjector_apply,
    coeff_add, coeff_smul, coeff_smul,
    coeff_mode, coeff_mode]
  simp [hp, hm]

/-- Continuous signed-Haar coefficient evaluation commutes
with operator-valued series summation. This deliberately uses
the actual Banach continuous-map topology, not a formal series
of scalar coefficients. -/
theorem signedHaarOperatorTsum_coeff
    (F : ℕ → H →L[ℂ] H) (hF : Summable F)
    (x : H) (k : ℤ) :
    coeff ((∑' n : ℕ, F n) x) k =
      ∑' n : ℕ, coeff ((F n) x) k := by
  let Φ : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (signedHaarCoeffCLM k).comp
      (signedHaarOperatorEvaluationCLM x)
  have hMap := Φ.map_tsum hF
  simpa only [Φ, ContinuousLinearMap.comp_apply,
    signedHaarCoeffCLM, signedHaarCoeffLinear,
    signedHaarOperatorEvaluationCLM, signedHaarOperatorEvaluationLinear]
    using hMap

end ArithCoh.Archimedean.WentworthCircle

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthForward

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance signedGeometricZeroTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The ACTUAL complex-Haar composed original-surface geometric
transfer belongs to the mean-zero range, including for inputs
with nonzero mean. The original continuation's mean is retained
but the two-sided transfer annihilates its constant output. -/
theorem complexFibreGeometricSignedHaarTransferOperator_coeff_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (x : HC) :
    coeff (complexFibreGeometricSignedHaarTransferOperator
      C σ hSmooth P A j a b hab hBj eps x) 0 = 0 := by
  have hs := complexFibreGeometricSignedHaarTransfer_summable
    C σ hSmooth P A j a b hab hBj eps heps0 heps1
  have hTsum := signedHaarOperatorTsum_coeff
    (complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps) hs x 0
  change coeff ((∑' n : ℕ,
    complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps n) x) 0 = 0
  rw [hTsum]
  have hZero (n : ℕ) :
      coeff ((complexFibreGeometricSignedHaarTransferTerm
        C σ hSmooth P A j a b hab hBj eps n) x) 0 = 0 :=
    signedTwoModeTransfer_coeff_zero eps n
      (complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab hBj x)
  simp only [hZero, tsum_zero]

end ArithCoh.Archimedean
end
