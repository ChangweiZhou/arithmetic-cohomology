module

public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointCompact
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOneMetric
public import RequestProject.Archimedean.Imported.EllipticPDE.CompactFiniteDimension

/-!
# Finite-dimensionality of actual weak harmonic degree-one cohomology

The already proved geometric Rellich theorem
`complexFibreIntegratedAdjointGraphInput_isCompactOperator`
makes the original global unbounded adjoint graph's input inclusion compact.

On the actual harmonic kernel, the graph norm and original integrated
form-L² norm coincide. The proved
`complexFibreIntegratedHarmonicOneIsometryOrthogonal`
identifies this harmonic graph kernel isometrically with the orthogonal
complement of the closed original dbar range.

Restrict the compact adjoint-graph inclusion to that kernel and codomain
orthogonal complement. It is precisely the existing harmonic isometry.
Composing with the bounded inverse gives the identity on the harmonic
kernel as a compact operator. The repository's accepted
`FiniteDimensional.of_isCompactOperator_id` then supplies finite
dimension, with no added hypothesis about the kernel or cohomology.

Consequences: the actual weak L² H¹ quotient is also finite-dimensional,
by the already proved linear isometry from the quotient to the kernel.

This neither asserts smooth/coherent GAGA nor constructs a geometric
Quillen metric. Focused compilation and logical-dependency audit are
required before treating this draft as an accepted theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicOneFinitePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Jstar" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H
local notation "B" => LinearMap.range
  (ContinuousLinearMap.toLinearMap
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H))
local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H

/-- Compactness of the actual original adjoint graph, restricted to the
harmonic kernel and its correct Hilbert orthogonal-complement codomain.
The resulting map is exactly the previously constructed harmonic isometry. -/
theorem complexFibreIntegratedHarmonicOneIsometry_isCompactOperator :
    IsCompactOperator
      (complexFibreIntegratedHarmonicOneIsometryOrthogonal
        C σ hSmooth L P A H).toContinuousLinearMap := by
  letI : NormedSpace ℂ G := Submodule.normedSpace _
  let J : Harm →L[ℂ] F := Jstar.comp Harm.subtypeL
  have hJ : IsCompactOperator J :=
    (complexFibreIntegratedAdjointGraphInput_isCompactOperator
      C σ hSmooth L P A H).comp_clm Harm.subtypeL
  have hmem : ∀ g : Harm, J g ∈ Bᗮ := by
    intro g
    exact complexFibreIntegratedHarmonicOne_input_mem_orthogonal
      C σ hSmooth L P A H g
  let e : Harm ≃ₗᵢ[ℂ] Bᗮ :=
    complexFibreIntegratedHarmonicOneIsometryOrthogonal
      C σ hSmooth L P A H
  have hcod : IsCompactOperator (J.codRestrict (Bᗮ) hmem) :=
    hJ.codRestrict hmem B.isClosed_orthogonal
  have heq : (J.codRestrict (Bᗮ) hmem) = e.toContinuousLinearMap := by
    ext g
    apply Subtype.ext
    rfl
  rw [heq] at hcod
  exact hcod

/-- The original harmonic degree-one graph kernel is finite-dimensional.
Unlike degree-zero compact resolvent, compactness of the *adjoint graph*
is sufficient: its restriction to the harmonic kernel is an isometry. -/
theorem complexFibreIntegratedHarmonicOne_finiteDimensional :
    FiniteDimensional ℂ Harm := by
  let e : Harm ≃ₗᵢ[ℂ] Bᗮ :=
    complexFibreIntegratedHarmonicOneIsometryOrthogonal
      C σ hSmooth L P A H
  have hcompact : IsCompactOperator e.toContinuousLinearMap :=
    complexFibreIntegratedHarmonicOneIsometry_isCompactOperator
      C σ hSmooth L P A H
  have hcompactId : IsCompactOperator (id : Harm → Harm) := by
    convert hcompact.clm_comp e.symm.toContinuousLinearMap using 1
    funext g
    exact (e.symm_apply_apply g).symm
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hcompactId

/-- The orthogonal complement of the *actual closed* dbar image is
finite-dimensional, using the same proven harmonic isometry. -/
theorem complexFibreIntegratedDbarRangeOrthogonal_finiteDimensional :
    FiniteDimensional ℂ (Bᗮ) := by
  letI : FiniteDimensional ℂ Harm :=
    complexFibreIntegratedHarmonicOne_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreIntegratedHarmonicOneIsometryOrthogonal
    C σ hSmooth L P A H).toLinearEquiv.finiteDimensional

/-- The literal weak L² H¹ quotient is finite-dimensional, not merely
abstractly represented by a finite-dimensional auxiliary space. -/
theorem complexFibreIntegratedWeakL2H1_finiteDimensional :
    FiniteDimensional ℂ (ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H) := by
  letI : FiniteDimensional ℂ Harm :=
    complexFibreIntegratedHarmonicOne_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreIntegratedWeakL2H1IsometryHarmonicOne
    C σ hSmooth L P A H).symm.toLinearEquiv.finiteDimensional

end ArithCoh.Archimedean
