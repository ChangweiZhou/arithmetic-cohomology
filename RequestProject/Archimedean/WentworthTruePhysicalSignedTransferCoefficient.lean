module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNTrueTransferModalFactor
public import RequestProject.Archimedean.WentworthForwardSignedHaarNuclear

set_option autoImplicit false

/-!
# True geometric DtN correction has Wentworth's exact TWO-SIDED transfer weight

The preceding original-geometric modal identity gave
  Q_geom,n = A_n * f_n - B_n * (E_R^{-1}f)_n.

We now compare the ORIGINAL annulus weights to the ALREADY
CONSTRUCTED signed-Haar rank-one transfer weight:
  B_n = transferAbsWeight eps (|n|-1)
      = 2|n| eps^|n|/(1-eps^(2|n|)),
  A_n = eps^|n| B_n,
  eps = exp(a-b),  n in Z\{0}.

Thus the original geometric bounded exterior normal defect has
EXACTLY the same Fourier transfer coefficients as the rank-one
series, with a MINUS sign and a separate extra-decay diagonal term.
Both n>0 and n<0 are retained in the original Haar L²; this
statement is not a positive-sector model or a restatement of an
assumed jump identity.

The operator-valued Fourier summation and complete TWO-SIDED
plumbing jump relation remain next gates. Zero mode comes from
the separately proved original global Stokes identity.

SOURCE ONLY. No Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean.WentworthFourier

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourierTransferOperator

/-- EXACT matching of the physical original two-circle
hyperbolic normal coefficient with Wentworth's existing
two-sided rank-one transfer weight. Negative signed Haar
frequencies use the same natAbs weight, not an independent
copy of a real positive-frequency model. -/
theorem physical_geometric_transferWeight_eq_signedHaar
    (a b : ℝ) (n : ℤ) (hn : n ≠ 0) :
    let m := frequency n
    let q := Real.exp (-(m*(b-a)))
    let eps := Real.exp (a-b)
    2*m*q/(1-q^2) =
      transferAbsWeight eps (n.natAbs-1) := by
  dsimp only
  have hmne : n.natAbs ≠ 0 := by
    intro hzero
    apply hn
    exact (frequency_eq_zero n).mp (by
      change (n.natAbs : ℝ) = 0
      simp [hzero])
  have hmpos : 0 < n.natAbs := Nat.pos_of_ne_zero hmne
  have hsucc : (n.natAbs - 1).succ = n.natAbs :=
    Nat.succ_pred_eq_of_pos hmpos
  have hq :
      Real.exp (-(frequency n*(b-a))) =
        (Real.exp (a-b))^n.natAbs :=
    geometric_fourier_radial_power a b n
  change 2*frequency n*Real.exp (-(frequency n*(b-a))) /
      (1 - (Real.exp (-(frequency n*(b-a))))^2) =
      transferAbsWeight (Real.exp (a-b)) (n.natAbs-1)
  unfold transferAbsWeight twoSidedTransferSymbolWeight
  rw [hsucc, ← hq]
  dsimp [frequency]
  ring

end ArithCoh.Archimedean.WentworthFourier

namespace ArithCoh.Archimedean

open WentworthCircle WentworthFourier
open WentworthFourierTransferOperator

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance physicalGeometricModeWeightTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The ACTUAL geometric exterior normal-minus-|D| on the full
complex Haar L² has the exact old signed rank-one transfer B_n,
composed with the true geometric E_R^{-1}; the residual
positive diagonal annulus coefficient is q_n B_n.

There is no arbitrary operator correction or loss of one Fourier
orientation, and the true radius is epsilon=exp(a-b). -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_signedHaarWeight
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : HC) (n : ℤ) (hn : n ≠ 0) :
    let eps := Real.exp (a-b)
    let q := eps^n.natAbs
    let w := transferAbsWeight eps (n.natAbs-1)
    coeff (complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj x) n =
      ((q*w : ℝ) : ℂ)*coeff x n -
      (w : ℂ)*
        coeff (complexFibreExteriorContinuationFullComplexHaar
          C σ hSmooth P A j a b hab.le hBj x) n := by
  dsimp only
  let m : ℝ := frequency n
  let q0 : ℝ := Real.exp (-(m*(b-a)))
  let eps : ℝ := Real.exp (a-b)
  let w : ℝ := transferAbsWeight eps (n.natAbs-1)
  have hq : q0 = eps^n.natAbs :=
    geometric_fourier_radial_power a b n
  have hWeight : 2*m*q0/(1-q0^2) = w :=
    physical_geometric_transferWeight_eq_signedHaar a b n hn
  have hDiagonal : 2*m*q0^2/(1-q0^2) = q0*w := by
    rw [← hWeight]
    ring
  have hGeom :=
    complexFibreActualExteriorBoundedFourierDefectComplex_modal_factor
      C σ hSmooth P A j a b hab hAj hBj x n hn
  dsimp only at hGeom
  calc
    coeff (complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj x) n =
      ((2*m*q0^2/(1-q0^2) : ℝ) : ℂ)*coeff x n -
      ((2*m*q0/(1-q0^2) : ℝ) : ℂ)*
        coeff (complexFibreExteriorContinuationFullComplexHaar
          C σ hSmooth P A j a b hab.le hBj x) n := hGeom
    _ = ((q0*w : ℝ) : ℂ)*coeff x n -
        (w : ℂ)*
          coeff (complexFibreExteriorContinuationFullComplexHaar
            C σ hSmooth P A j a b hab.le hBj x) n := by
      rw [hDiagonal, hWeight]
    _ = _ := by rw [hq]

end ArithCoh.Archimedean
end
