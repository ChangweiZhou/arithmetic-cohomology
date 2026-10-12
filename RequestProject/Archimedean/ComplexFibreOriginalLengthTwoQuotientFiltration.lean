import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoExactFiltrationSquare
import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoBasis
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The actual point-insertion filtration has geometric quotient coordinates

The previous source produced the ORIGINAL short exact filtration
  A = ker(T_{z,w}) ≤ B = ker(E_z) ≤ Γ(W,O)
from the actual normalized length-two evaluation of the curve's
structure-sheaf sections.

Here all three corresponding quotients are identified by actual maps:
  Γ(W,O)/B                  → ℂ,  [s] ↦ s(z)
  B/(A inside B)            → ℂ,  [s] ↦ (s(w)-s(z))/(w-z)
  Γ(W,O)/A                  → ℂ², [s] ↦ (s(z),dslope(s,z,w)).
The middle quotient is the original conormal derivative at w=z.

The equality ker(second map) = A inside B is PROVED from the existing
original coordinate definitions, with no assumed quotient exactness,
Cartier generator, or arbitrary rank-one substitute.

This fixes the three actual degree-zero quotient carriers needed
to compare the two insertion orders. Their scalar determinant
comparison has already been derived in LengthTwoSwapCoherence.

Source-only: no Lean compilation, new branch, or workflow.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance actualInsertionQuotientSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The full original double-point quotient is canonically
isomorphic to the true normalized length-two evaluation carrier.
The source is an actual quotient of the original section ring. -/
noncomputable def complexFibreOriginalLengthTwoWholeQuotientEquiv :
    (ComplexFibreOpenSectionRing C σ W ⧸
      complexFibreOriginalLengthTwoKernel
        C σ hSmooth p W i a hW r z w hz) ≃ₗ[ℂ] ℂ × ℂ :=
  (complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz).quotKerEquivOfSurjective
      (complexFibreOriginalLengthTwoEvaluation_surjective_coordinate
        C σ hSmooth p W i a hW r z w hz hw)

/-- The first quotient is the ORIGINAL residue field evaluation
at z; surjectivity follows from the original constant sections. -/
noncomputable def complexFibreOriginalFirstInsertionQuotientEquiv :
    (ComplexFibreOpenSectionRing C σ W ⧸
      complexFibreOriginalFirstPointKernel
        C σ hSmooth p W i a hW r z) ≃ₗ[ℂ] ℂ := by
  let E := (complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z).toLinearMap
  have hE : Function.Surjective E := by
    intro c
    refine ⟨algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) c, ?_⟩
    exact (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z).commutes c
  exact E.quotKerEquivOfSurjective hE

/-- The true second-insertion map on the original ideal B has
kernel EXACTLY A restricted to B. This is the missing equality
linking the geometric first/second quotient to the generic
submodule-filtration rows. No kernel equality is assumed. -/
theorem complexFibreOriginalSecondInsertion_kernel_eq_inside :
    (complexFibreOriginalLengthTwoSecondInsertion
      C σ hSmooth p W i a hW r z w hz).ker =
      (complexFibreOriginalLengthTwoKernel
        C σ hSmooth p W i a hW r z w hz).comap
          (complexFibreOriginalFirstPointKernel
            C σ hSmooth p W i a hW r z).subtype := by
  let B := complexFibreOriginalFirstPointKernel
    C σ hSmooth p W i a hW r z
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  ext s
  have hfirst : (T (s : ComplexFibreOpenSectionRing C σ W)).1 = 0 := by
    have hs : complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z
        (s : ComplexFibreOpenSectionRing C σ W) = 0 := s.property
    simpa only [T, complexFibreOriginalLengthTwoEvaluation_apply] using hs
  change (T (s : ComplexFibreOpenSectionRing C σ W)).2 = 0 ↔
    T (s : ComplexFibreOpenSectionRing C σ W) = (0,0)
  constructor
  · intro hs
    exact Prod.ext hfirst hs
  · intro hs
    exact congrArg Prod.snd hs

/-- The ORIGINAL middle quotient B/A is exactly the second
insertion's ℂ-line, INCLUDING the diagonal conormal derivative.
Its quotient map comes from the ACTUAL smooth-curve section ring. -/
noncomputable def complexFibreOriginalSecondInsertionQuotientEquiv :
    let A := complexFibreOriginalLengthTwoKernel
      C σ hSmooth p W i a hW r z w hz
    let B := complexFibreOriginalFirstPointKernel
      C σ hSmooth p W i a hW r z
    (B ⧸ (A.comap B.subtype)) ≃ₗ[ℂ] ℂ := by
  let A := complexFibreOriginalLengthTwoKernel
    C σ hSmooth p W i a hW r z w hz
  let B := complexFibreOriginalFirstPointKernel
    C σ hSmooth p W i a hW r z
  let D := complexFibreOriginalLengthTwoSecondInsertion
    C σ hSmooth p W i a hW r z w hz
  have hker : D.ker = A.comap B.subtype :=
    complexFibreOriginalSecondInsertion_kernel_eq_inside
      C σ hSmooth p W i a hW r z w hz hw
  change (B ⧸ (A.comap B.subtype)) ≃ₗ[ℂ] ℂ
  rw [← hker]
  exact D.quotKerEquivOfSurjective
    (complexFibreOriginalLengthTwoSecondInsertion_surjective
      C σ hSmooth p W i a hW r z w hz hw)

end ArithCoh.Archimedean
