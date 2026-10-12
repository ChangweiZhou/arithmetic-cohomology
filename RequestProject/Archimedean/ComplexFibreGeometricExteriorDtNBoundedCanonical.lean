module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNBoundedFormSymmetry

set_option autoImplicit false

/-!
# Intrinsicness of the ACTUAL bounded geometric Fourier DtN remainder

The true original geometric boundary operator Λ_ext lives at one fixed
circle of log-radius a. Its comparison with the universal two-sided
|D| is an intrinsically determined original harmonic-exterior
operator on its dense real boundary domain.

The previously derived two-circle Wronskian/Parseval estimate
used an auxiliary larger circle b>a to obtain a uniform bound
and perform the Hilbert completion. A priori this gave one
continuous real-linear extension Q_{a,b} for each admissible b.

We now prove that these extensions are IDENTICAL for all admissible
outer radii b₁,b₂, by equality with the SAME actual original
geometric DtN Fourier defect on the SAME densely defined
harmonic-exterior core. This is a geometric canonicity theorem, not
an abstract selection of an arbitrary bounded perturbation.

It removes the auxiliary outer-radius dependency from the
constructed bounded operator's VALUE, while the norm estimates
retain their useful width-dependent constants.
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
local instance boundedGeometricRemainderCanonicalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Different admissible outer-circle cutoffs used to prove the
two-circle geometric norm bound lead to EXACTLY THE SAME bounded
operator on the full real probability-Haar boundary Hilbert space.

The common restriction is the genuine original geometric
Λ_ext - |D|, not a postulated Fourier perturbation. -/
theorem complexFibreActualExteriorBoundedFourierDefect_outerRadius_independent
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b₁ b₂ : ℝ) (hab₁ : a < b₁) (hab₂ : a < b₂)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₁j : Metric.closedBall (0 : ℂ) (Real.exp b₁) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₂j : Metric.closedBall (0 : ℂ) (Real.exp b₂) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefect
      C σ hSmooth P A j a b₁ hab₁ hAj hB₁j =
    complexFibreActualExteriorBoundedFourierDefect
      C σ hSmooth P A j a b₂ hab₂ hAj hB₂j := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let Q₁ := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b₁ hab₁ hAj hB₁j
  let Q₂ := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b₂ hab₂ hAj hB₂j
  have hDense : DenseRange (T.domain.subtype : T.domain →ₗ[ℝ] E) :=
    complexFibreActualExteriorRealDtNCore_denseInRealHaar
      C σ hSmooth P A j a hAj
  change Q₁ = Q₂
  apply ContinuousLinearMap.ext
  intro v
  apply DenseRange.induction_on hDense v
  · exact isClosed_eq Q₁.continuous Q₂.continuous
  · intro w
    change Q₁ (w : E) = Q₂ (w : E)
    change complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b₁ hab₁ hAj hB₁j (w : E) =
      complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b₂ hab₂ hAj hB₂j (w : E)
    rw [complexFibreActualExteriorBoundedFourierDefect_ofCore
       C σ hSmooth P A j a b₁ hab₁ hAj hB₁j w,
      complexFibreActualExteriorBoundedFourierDefect_ofCore
       C σ hSmooth P A j a b₂ hab₂ hAj hB₂j w]

end ArithCoh.Archimedean
end
