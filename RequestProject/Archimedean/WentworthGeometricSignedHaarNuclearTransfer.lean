module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationComplexHaar
public import RequestProject.Archimedean.WentworthForwardSignedHaarComposedNuclear

set_option autoImplicit false

/-!
# Full signed-Haar nuclear transfer with ORIGINAL geometric right factor

The full signed Fourier transfer of W08 Proposition 3.5 has terms
  V_n(epsilon) ∘ E_R(epsilon)^(-1).
The existing operator-valued summability used an arbitrary bounded
complex-linear right factor. Here that factor is the ORIGINAL
compact-surface harmonic outer restriction, canonically extended
from its true real-Haar boundary space to complete complex Haar L².

Its UNIFORM norm K = 2 * ‖real Haar projection‖ is independent of
radii and epsilon. This produces actual composed geometric
signed-Fourier rank-two blocks and a sum of rank-one coefficient
masses O(epsilon), not merely an abstract factor estimate.

Crucial remaining gate: identify the full original geometric
jump remainder with this constructed series through the true
exterior normal and the physical collar formula. Even an
absolutely summable operator series is not, by itself, a
proved zeta determinant formula on the original surfaces.

Source-only candidate; no Lean/lake compilation or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle
open WentworthForward

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance signedNuclearGeometryTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Literal n-th TWO-SIGNED Fourier rank-two block composed
with the canonically complexified original geometric outer
harmonic restriction, not an arbitrarily supplied right factor. -/
def complexFibreGeometricSignedHaarTransferTerm
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (n : ℕ) : HC →L[ℂ] HC :=
  signedHaarTransferComposed eps
    (complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj) n

/-- The whole actual geometric two-sign transfer is a norm-summable
operator series. Its source is the true complexified harmonic
continuation and the original rank-one Haar Fourier projectors. -/
theorem complexFibreGeometricSignedHaarTransfer_summable
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps) :=
  signedHaarTransferComposed_summable eps heps0 heps1
    (complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj)

/-- Actual geometric transfer's coefficient-mass bound with ONE
radius-independent constant. This is the correct two-sign
nuclear mass, not only an operator-norm bound of the sum. -/
theorem complexFibreGeometricSignedHaarTransfer_mass_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, ‖complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps n‖) ≤
      (2 * ‖haarRealPartToE‖) * (4 * eps / (1 - eps) ^ 3) := by
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  have hE : ‖Eop‖ ≤ 2 * ‖haarRealPartToE‖ :=
    complexFibreExteriorContinuationFullComplexHaar_opNorm_le
      C σ hSmooth P A j a b hab hBj
  have hFactor : 0 ≤ 4 * eps / (1 - eps) ^ 3 := by positivity
  calc
    (∑' n : ℕ, ‖complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps n‖) ≤
       ‖Eop‖ * (4 * eps / (1 - eps) ^ 3) :=
      signedHaarTransferComposed_total_norm_le eps heps0 heps1 Eop
    _ ≤ (2 * ‖haarRealPartToE‖) * (4 * eps / (1 - eps) ^ 3) :=
      mul_le_mul_of_nonneg_right hE hFactor

/-- Explicit uniform small-epsilon estimate, with the same
physical full-Haar original harmonic restriction in every term. -/
theorem complexFibreGeometricSignedHaarTransfer_linear_eps
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (hepsHalf : eps ≤ 1 / 2) :
    (∑' n : ℕ, ‖complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps n‖) ≤
      64 * ‖haarRealPartToE‖ * eps := by
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  have hK : 0 ≤ 2 * ‖haarRealPartToE‖ := by positivity
  have hE : ‖Eop‖ ≤ 2 * ‖haarRealPartToE‖ :=
    complexFibreExteriorContinuationFullComplexHaar_opNorm_le
      C σ hSmooth P A j a b hab hBj
  have h := signedHaarTransferComposed_linear_small_eps
    eps heps0 hepsHalf Eop
    (2 * ‖haarRealPartToE‖) hK hE
  have hMass :
      (∑' n : ℕ, ‖complexFibreGeometricSignedHaarTransferTerm
        C σ hSmooth P A j a b hab hBj eps n‖) ≤
      32 * (2 * ‖haarRealPartToE‖) * eps := by
    simpa only [complexFibreGeometricSignedHaarTransferTerm] using h
  calc
    _ ≤ 32 * (2 * ‖haarRealPartToE‖) * eps := hMass
    _ = 64 * ‖haarRealPartToE‖ * eps := by ring

end ArithCoh.Archimedean
end
