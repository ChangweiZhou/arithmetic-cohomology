module

public import RequestProject.Archimedean.WentworthCircleAbsDRealProjection
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNBoundedCanonical
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false

/-!
# Actual bounded GEOMETRIC DtN remainder takes values in REAL Haar L²

The original compact-surface exterior normal is real. The genuine
signed Fourier |D| preserves the closed real-valued Haar boundary
subspace, as proved by the separate Fourier projection/graph theorem.
Thus the original geometric smooth-core correction is real-valued.

The already constructed bounded geometric correction extends from a
DENSE original harmonic exterior domain, and the original real Haar
subspace is CLOSED. The extension therefore has range in that same
real subspace. This gives a genuine everywhere-defined bounded
REAL-Hilbert endomorphism, not an ambient-complex range surrogate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricRealCorrectionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricRealCorrectionAmbientInner :
    InnerProductSpace ℝ HC := InnerProductSpace.complexToReal
local instance geometricRealCorrectionInner :
    InnerProductSpace ℝ E := Submodule.innerProductSpace E
local instance geometricRealCorrectionComplete :
    CompleteSpace E := realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The TRUE original geometric Fourier correction maps its
ORIGINAL harmonic-exterior smooth domain to REAL-valued Haar L².
The two pieces have independent geometric/Fourier reality proofs. -/
theorem complexFibreActualExteriorDtNFourierDefect_core_real
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).domain) :
    complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j a hAj v ∈ E := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let d : absDDomain :=
    complexFibreActualExteriorRealDtNCoreToAbsD
      C σ hSmooth P A j a hAj v
  have hd : d.val ∈ E := (v : E).property
  have hAbs : absD d ∈ E := absD_mem_realBoundarySubspace d hd
  change (((T v : E) : HC) - absD d) ∈ E
  exact E.sub_mem (T v).property hAbs

/-- The ACTUAL bounded geometric Fourier correction has REAL-valued
range for every real Haar-L² input. Dense original harmonic traces
and closedness of the real boundary subspace eliminate any
possible complex-valued extension ambiguity. -/
theorem complexFibreActualExteriorBoundedFourierDefect_mem_real
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    complexFibreActualExteriorBoundedFourierDefect
      C σ hSmooth P A j a b hab hAj hBj x ∈ E := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let B := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  have hClosed : IsClosed {x : E | B x ∈ E} :=
    realBoundarySubspace_isClosed.preimage B.continuous
  have hCore (v : T.domain) : B (v : E) ∈ E := by
    rw [complexFibreActualExteriorBoundedFourierDefect_ofCore
      C σ hSmooth P A j a b hab hAj hBj v]
    exact complexFibreActualExteriorDtNFourierDefect_core_real
      C σ hSmooth P A j a hAj v
  exact (complexFibreActualExteriorRealDtNCore_denseInRealHaar
    C σ hSmooth P A j a hAj).induction hCore hClosed x

/-- The genuine bounded REAL geometric DtN Fourier correction,
with BOTH domain and codomain the actual closed real-valued
probability-Haar L² Hilbert space. -/
noncomputable def complexFibreActualExteriorBoundedFourierDefectReal
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    E →L[ℝ] E :=
  (complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj).codRestrict E
      (fun x => complexFibreActualExteriorBoundedFourierDefect_mem_real
        C σ hSmooth P A j a b hab hAj hBj x)

/-- Recover the ambient-valued original bounded extension exactly
after embedding the genuine real output. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_apply
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    ((complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj x : E) : HC) =
    complexFibreActualExteriorBoundedFourierDefect
      C σ hSmooth P A j a b hab hAj hBj x := rfl

/-- The original two-circle 2/(b-a) estimate is unchanged under
restriction to the REAL output Hilbert space. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    ‖complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj x‖ ≤
        (2 / (b - a)) * ‖x‖ := by
  change ‖complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj x‖ ≤
    (2 / (b - a)) * ‖x‖
  exact complexFibreActualExteriorBoundedFourierDefect_norm_le
    C σ hSmooth P A j a b hab hAj hBj x

/-- The bounded geometric correction is symmetric in the ACTUAL
real-Haar Hilbert inner product, not just after taking an unexplained
real part in the complex codomain. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_symmetric
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x y : E) :
    inner ℝ x
      (complexFibreActualExteriorBoundedFourierDefectReal
        C σ hSmooth P A j a b hab hAj hBj y) =
    inner ℝ y
      (complexFibreActualExteriorBoundedFourierDefectReal
        C σ hSmooth P A j a b hab hAj hBj x) := by
  change (inner ℂ ((x : E) : HC)
    (complexFibreActualExteriorBoundedFourierDefect
      C σ hSmooth P A j a b hab hAj hBj y)).re =
    (inner ℂ ((y : E) : HC)
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj x)).re
  exact complexFibreActualExteriorBoundedFourierDefect_real_symmetric
    C σ hSmooth P A j a b hab hAj hBj x y


/-- The real-valued geometric bounded correction retains the exact
2/(b-a) OPERATOR norm bound obtained by the original two-circle
Wronskian and two-sided Parseval argument. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_opNorm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj‖ ≤ 2 / (b - a) := by
  exact (complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj).opNorm_le_bound
      (div_nonneg (by norm_num) (sub_pos.mpr hab).le)
      (complexFibreActualExteriorBoundedFourierDefectReal_norm_le
        C σ hSmooth P A j a b hab hAj hBj)

/-- The true geometric real-Haar bounded correction is
SELF-ADJOINT as an everywhere-defined bounded REAL Hilbert operator.
This is not an essential-self-adjointness statement about the
UNBOUNDED original geometric DtN, which still needs its H¹ core. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_isSelfAdjoint
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    IsSelfAdjoint
      (complexFibreActualExteriorBoundedFourierDefectReal
        C σ hSmooth P A j a b hab hAj hBj) := by
  apply (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2
  intro x y
  calc
    inner ℝ
      (complexFibreActualExteriorBoundedFourierDefectReal
        C σ hSmooth P A j a b hab hAj hBj x) y =
      inner ℝ y
        (complexFibreActualExteriorBoundedFourierDefectReal
          C σ hSmooth P A j a b hab hAj hBj x) :=
      real_inner_comm _ _
    _ = inner ℝ x
        (complexFibreActualExteriorBoundedFourierDefectReal
          C σ hSmooth P A j a b hab hAj hBj y) :=
      (complexFibreActualExteriorBoundedFourierDefectReal_symmetric
        C σ hSmooth P A j a b hab hAj hBj x y).symm

/-- The auxiliary outer collar radius affects only the available
estimate, not the VALUE of the canonical real-valued bounded
geometric DtN Fourier correction. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_outerRadius_independent
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b₁ b₂ : ℝ) (hab₁ : a < b₁) (hab₂ : a < b₂)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₁j : Metric.closedBall (0 : ℂ) (Real.exp b₁) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₂j : Metric.closedBall (0 : ℂ) (Real.exp b₂) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b₁ hab₁ hAj hB₁j =
    complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b₂ hab₂ hAj hB₂j := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg
    (fun B : E →L[ℝ] HC => B x)
    (complexFibreActualExteriorBoundedFourierDefect_outerRadius_independent
      C σ hSmooth P A j a b₁ b₂ hab₁ hab₂ hAj hB₁j hB₂j)

end ArithCoh.Archimedean
end
