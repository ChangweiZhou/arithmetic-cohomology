module

public import RequestProject.Archimedean.WentworthPlumbingHaarSewingSandwich
public import RequestProject.Archimedean.WentworthPlumbingBalancedRadiusNormal
public import RequestProject.Archimedean.WentworthActualGeometricDtNRankOneDecomposition

set_option autoImplicit false

/-!
# Two ORIGINAL compact exterior caps on a single balanced plumbing seam

Two independent original compact Riemann surface exterior harmonic
DtN corrections Q_plus and Q_minus already exist in the project.
On the physical sewing zw=t, the second boundary must be pulled
back along theta -> arg(t)-theta before it can be summed on the
FIRST component's genuine complex Haar L² circle.

The FULL-HILBERT geometry-linked bounded correction is therefore
  Q_sewn = Q_plus + S_t o Q_minus o S_t,
where S_t is the ACTUAL measure-preserving circle composition
operator, not an arbitrary unitary supplied by a hypothesis.

Both Q_plus and Q_minus are the original compact-fibre harmonic
Green/DtN corrections, and have separately proved source-level
explicit four-family rank-one representations and bounds.

We establish the two-cap bounded correction and its EXACT
eight-series operator decomposition, plus a bound equal to the
sum of both original geometric nuclear mass budgets.

IMPORTANT: This is the operator naturally associated to TWO
separately constructed compact exteriors after physically
correct angular identification, but it is not YET the physical
Neumann jump on a globally constructed smoothing X_t.
The latter needs global plumbing, trace matching, two-sided
harmonic PDE equivalence, and the metric/arclength normal law.
No Fredholm/zeta determinant is claimed.

SOURCE ONLY, no Lean/lake compilation or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthForward WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
    (Cplus Cminus : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hplus : SmoothOfRelativeDimension 1 (genericFibreMap Cplus))
    (hminus : SmoothOfRelativeDimension 1 (genericFibreMap Cminus))

local notation "HC" => WentworthCircle.H

local instance actualSewnTwoCapTopologyPlus :
    TopologicalSpace (ComplexRationalPoint Cplus σ) :=
  complexRationalPointTopology Cplus σ
local instance actualSewnTwoCapTopologyMinus :
    TopologicalSpace (ComplexRationalPoint Cminus σ) :=
  complexRationalPointTopology Cminus σ

variable
  (Pplus : ComplexFibreFiniteFramePartition Cplus σ hplus
    (SheafOfModules.unit Cplus.X.ringCatSheaf))
  (Aplus : ComplexFibreSmoothAreaDensity Cplus σ hplus
    (SheafOfModules.unit Cplus.X.ringCatSheaf))
  (Pminus : ComplexFibreFiniteFramePartition Cminus σ hminus
    (SheafOfModules.unit Cminus.X.ringCatSheaf))
  (Aminus : ComplexFibreSmoothAreaDensity Cminus σ hminus
    (SheafOfModules.unit Cminus.X.ringCatSheaf))

/-- Exact logarithmic source budget of one compact cap as
identified by its literal signed rank-one geometric series. -/
def twoCapOneSideMassBound (eps : ℝ) : ℝ :=
  4*eps^2/(1-eps)^3 +
    (2*‖haarRealPartToE‖)*(4*eps/(1-eps)^3)

/-- The original compact-exterior geometric bounded normal
corrections are now transported to one and the SAME physical
circle Hilbert space by the actual plumbing angular map.

The common logarithmic cut radius a is intended to satisfy
exp(a)=sqrt(|t|), stated as an explicit geometric premise in
the downstream balanced-seam normalization theorem. -/
noncomputable def twoCapSewnBoundedDtNCorrection
    (t : ℂ)
    (jplus : ComplexFibreLineFrameChartIndex Cplus σ
      (SheafOfModules.unit Cplus.X.ringCatSheaf))
    (jminus : ComplexFibreLineFrameChartIndex Cminus σ
      (SheafOfModules.unit Cminus.X.ringCatSheaf))
    (a bplus bminus : ℝ)
    (hap : a < bplus) (ham : a < bminus)
    (hAjplus : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart Cplus σ hplus
        (SheafOfModules.unit Cplus.X.ringCatSheaf) jplus).target)
    (hBjplus : Metric.closedBall (0 : ℂ) (Real.exp bplus) ⊆
      (complexFibreLineFrameChart Cplus σ hplus
        (SheafOfModules.unit Cplus.X.ringCatSheaf) jplus).target)
    (hAjminus : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart Cminus σ hminus
        (SheafOfModules.unit Cminus.X.ringCatSheaf) jminus).target)
    (hBjminus : Metric.closedBall (0 : ℂ) (Real.exp bminus) ⊆
      (complexFibreLineFrameChart Cminus σ hminus
        (SheafOfModules.unit Cminus.X.ringCatSheaf) jminus).target) :
    HC →L[ℂ] HC :=
  complexFibreActualExteriorBoundedFourierDefectComplex
      Cplus σ hplus Pplus Aplus jplus
        a bplus hap hAjplus hBjplus +
  sewingSandwich (t.arg : Angle)
    (complexFibreActualExteriorBoundedFourierDefectComplex
      Cminus σ hminus Pminus Aminus jminus
        a bminus ham hAjminus hBjminus)

/-- The TWO independently original compact-surface harmonic
corrections on the balanced sewn boundary have the precise
operator formula

  (A_plus-T_plus) + S_t (A_minus-T_minus) S_t.

Here each T is the original geometry-composed Fourier
transfer V(U^-)^{-1} E_R^{-1}, each A is the extra-decay
annular term, and S_t is the original measurable angular
coordinate reversal. No Fourier diagonalization of either
geometric continuation operator is used. -/
theorem twoCapSewnBoundedDtNCorrection_eq_rankOne
    (t : ℂ)
    (jplus : ComplexFibreLineFrameChartIndex Cplus σ
      (SheafOfModules.unit Cplus.X.ringCatSheaf))
    (jminus : ComplexFibreLineFrameChartIndex Cminus σ
      (SheafOfModules.unit Cminus.X.ringCatSheaf))
    (a bplus bminus : ℝ)
    (hap : a < bplus) (ham : a < bminus)
    (hAjplus : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart Cplus σ hplus
        (SheafOfModules.unit Cplus.X.ringCatSheaf) jplus).target)
    (hBjplus : Metric.closedBall (0 : ℂ) (Real.exp bplus) ⊆
      (complexFibreLineFrameChart Cplus σ hplus
        (SheafOfModules.unit Cplus.X.ringCatSheaf) jplus).target)
    (hAjminus : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart Cminus σ hminus
        (SheafOfModules.unit Cminus.X.ringCatSheaf) jminus).target)
    (hBjminus : Metric.closedBall (0 : ℂ) (Real.exp bminus) ⊆
      (complexFibreLineFrameChart Cminus σ hminus
        (SheafOfModules.unit Cminus.X.ringCatSheaf) jminus).target) :
    twoCapSewnBoundedDtNCorrection
      Cplus Cminus σ hplus hminus Pplus Aplus Pminus Aminus
      t jplus jminus a bplus bminus
      hap ham hAjplus hBjplus hAjminus hBjminus =
    (signedHaarAnnulusDiagonalTotal (Real.exp (a-bplus)) -
      complexFibreGeometricSignedHaarTransferOperator
        Cplus σ hplus Pplus Aplus jplus a bplus
        hap.le hBjplus (Real.exp (a-bplus))) +
      sewingSandwich (t.arg : Angle)
        (signedHaarAnnulusDiagonalTotal (Real.exp (a-bminus)) -
         complexFibreGeometricSignedHaarTransferOperator
           Cminus σ hminus Pminus Aminus jminus a bminus
           ham.le hBjminus (Real.exp (a-bminus))) := by
  unfold twoCapSewnBoundedDtNCorrection
  rw [complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
      Cplus σ hplus Pplus Aplus jplus a bplus hap hAjplus hBjplus]
  rw [complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
      Cminus σ hminus Pminus Aminus jminus a bminus ham hAjminus hBjminus]

/-- Both original compact exterior caps' concrete rank-one
nuclear mass bounds survive the true Hilbert sewing isometry.
This proves a quantitative O(eps_plus+eps_minus) estimate for
the COMPLETE TWO-CAP BOUNDED NORMAL CORRECTION. -/
theorem twoCapSewnBoundedDtNCorrection_norm_le
    (t : ℂ)
    (jplus : ComplexFibreLineFrameChartIndex Cplus σ
      (SheafOfModules.unit Cplus.X.ringCatSheaf))
    (jminus : ComplexFibreLineFrameChartIndex Cminus σ
      (SheafOfModules.unit Cminus.X.ringCatSheaf))
    (a bplus bminus : ℝ)
    (hap : a < bplus) (ham : a < bminus)
    (hAjplus : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart Cplus σ hplus
        (SheafOfModules.unit Cplus.X.ringCatSheaf) jplus).target)
    (hBjplus : Metric.closedBall (0 : ℂ) (Real.exp bplus) ⊆
      (complexFibreLineFrameChart Cplus σ hplus
        (SheafOfModules.unit Cplus.X.ringCatSheaf) jplus).target)
    (hAjminus : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart Cminus σ hminus
        (SheafOfModules.unit Cminus.X.ringCatSheaf) jminus).target)
    (hBjminus : Metric.closedBall (0 : ℂ) (Real.exp bminus) ⊆
      (complexFibreLineFrameChart Cminus σ hminus
        (SheafOfModules.unit Cminus.X.ringCatSheaf) jminus).target) :
    ‖twoCapSewnBoundedDtNCorrection
      Cplus Cminus σ hplus hminus Pplus Aplus Pminus Aminus
        t jplus jminus a bplus bminus
        hap ham hAjplus hBjplus hAjminus hBjminus‖ ≤
    twoCapOneSideMassBound (Real.exp (a-bplus)) +
      twoCapOneSideMassBound (Real.exp (a-bminus)) := by
  let Qp := complexFibreActualExteriorBoundedFourierDefectComplex
      Cplus σ hplus Pplus Aplus jplus
      a bplus hap hAjplus hBjplus
  let Qm := complexFibreActualExteriorBoundedFourierDefectComplex
      Cminus σ hminus Pminus Aminus jminus
      a bminus ham hAjminus hBjminus
  have hp := complexFibreActualExteriorBoundedFourierDefectComplex_rankOne_opNorm_le
      Cplus σ hplus Pplus Aplus jplus a bplus hap hAjplus hBjplus
  have hm := complexFibreActualExteriorBoundedFourierDefectComplex_rankOne_opNorm_le
      Cminus σ hminus Pminus Aminus jminus a bminus ham hAjminus hBjminus
  have hs : ‖sewingSandwich (t.arg : Angle) Qm‖ ≤ ‖Qm‖ :=
    sewingSandwich_norm_le (t.arg : Angle) Qm
  calc
    ‖twoCapSewnBoundedDtNCorrection
      Cplus Cminus σ hplus hminus Pplus Aplus Pminus Aminus
        t jplus jminus a bplus bminus
        hap ham hAjplus hBjplus hAjminus hBjminus‖ =
        ‖Qp + sewingSandwich (t.arg : Angle) Qm‖ := rfl
    _ ≤ ‖Qp‖ + ‖sewingSandwich (t.arg : Angle) Qm‖ :=
      norm_add_le _ _
    _ ≤ ‖Qp‖ + ‖Qm‖ :=
      add_le_add_left hs _
    _ ≤ twoCapOneSideMassBound (Real.exp (a-bplus)) +
        twoCapOneSideMassBound (Real.exp (a-bminus)) :=
      add_le_add hp hm

end ArithCoh.Archimedean
end
