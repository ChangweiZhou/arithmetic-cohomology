module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNTrueTransferClosedNormal
public import RequestProject.Archimedean.WentworthTrueTwoCircleHyperbolicWeights

set_option autoImplicit false

/-!
# Original geometric exterior DtN: exact signed Fourier annular symbol

For every n≠0 on the ORIGINAL complexified closed geometric
DtN graph, q_n=exp(-|n|(b-a)) is the PHYSICAL Fourier collar
decay and E is the TRUE completed compact-exterior harmonic
restriction. The actual geometric correction has coefficient

  coeff(Q_geom,C f,n) =
    [2|n|q_n²/(1-q_n²)] * coeff(f,n)
    - [2|n|q_n/(1-q_n²)] * coeff(E f,n).

The second coefficient is precisely the unsigned transfer weight
of Wentworth's V(U^-)^{-1}; the FIRST is the residual diagonal
annulus term, smaller by one factor q_n.

This proves the origin and MINUS sign of the geometry-linked
transfer directly from the original physical normal/Green
source, not by baptizing an independently defined operator.
A subsequent file must identify the corresponding full
operator-valued rank-one sums, including the separate zero mode.

SOURCE ONLY. No Lean compilation or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthFourier

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance trueGeometricModalSymbolTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The genuine normal-minus-|D| term at EVERY nonzero SIGNED
frequency is the original annulus diagonal correction MINUS
the composed harmonic-continuation transfer, with their exact
physical hyperbolic coefficients and no supplied normal identity. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_modal_factor
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : HC) (n : ℤ) (hn : n ≠ 0) :
    let m := frequency n
    let q := Real.exp (-(m*(b-a)))
    coeff (complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj x) n =
      ((2*m*q^2/(1-q^2) : ℝ) : ℂ) * coeff x n -
      ((2*m*q/(1-q^2) : ℝ) : ℂ) *
        coeff (complexFibreExteriorContinuationFullComplexHaar
          C σ hSmooth P A j a b hab.le hBj x) n := by
  dsimp only
  let m : ℝ := frequency n
  let L : ℝ := b-a
  let q : ℝ := Real.exp (-(m*L))
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab.le hBj
  let u : ℂ := coeff x n
  let v : ℂ := coeff (Eop x) n
  let z : ℂ := coeff (Q x) n
  have hm : 0 < m := by
    have hm0 : frequency n ≠ 0 :=
      (frequency_eq_zero n).not.mpr hn
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hm0)
  have hL : 0 < L := sub_pos.mpr hab
  have hSin : 0 < Real.sinh (m*L) :=
    Real.sinh_pos_iff.mpr (mul_pos hm hL)
  have hSinNe : (Real.sinh (m*L) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hSin)
  have hOrig :
      (Real.sinh (m*L) : ℂ)*z = (m : ℂ)*((q : ℂ)*u-v) :=
    complexFibreActualExteriorBoundedFourierDefectComplex_twoCircle
      C σ hSmooth P A j a b hab hAj hBj x n
  have hSolved : z = ((m : ℂ)/(Real.sinh (m*L) : ℂ)) *
      ((q : ℂ)*u-v) := by
    calc
      z = ((m : ℂ)*((q : ℂ)*u-v)) /
          (Real.sinh (m*L) : ℂ) := by
        apply (eq_div_iff hSinNe).mpr
        calc
          _ = (Real.sinh (m*L) : ℂ)*z := mul_comm _ _
          _ = (m : ℂ)*((q : ℂ)*u-v) := hOrig
      _ = _ := by ring
  have hWeightReal :
      m / Real.sinh (m*L) = 2*m*q/(1-q^2) :=
    geometric_twoCircle_transfer_weight m L hm hL
  have hWeight :
      (m : ℂ)/(Real.sinh (m*L) : ℂ) =
        ((2*m*q/(1-q^2) : ℝ) : ℂ) := by
    have h := congrArg Complex.ofReal hWeightReal
    simpa only [Complex.ofReal_div] using h
  change z =
      ((2*m*q^2/(1-q^2) : ℝ) : ℂ)*u -
      ((2*m*q/(1-q^2) : ℝ) : ℂ)*v
  rw [hSolved, hWeight]
  push_cast
  ring

/-- The original physical ratio epsilon is not a new free
spectral parameter: it is exactly exp(a-b), giving the same
q_n=epsilon^|n| on BOTH Fourier orientations. -/
theorem complexFibreActualExterior_geometric_mode_decay_eq_radius_power
    (a b : ℝ) (n : ℤ) :
    Real.exp (-(frequency n*(b-a))) =
      (Real.exp (a-b)) ^ n.natAbs :=
  geometric_fourier_radial_power a b n

end ArithCoh.Archimedean
end
