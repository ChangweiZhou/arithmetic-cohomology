import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoInsertionFiltration
import RequestProject.DRR.InsertionMaps.SubmoduleFiltration

/-!
# Actual two-insertion exact filtration squares on original affine sections

Apply the ALREADY CONSTRUCTED general SubmoduleFiltration.square producer
to the ORIGINAL complex-fibre affine structure-sheaf section ring:
   A = ker normalizedLengthTwo(z,w)
   B_z = ker original pointEvaluation(z)
   M = Γ(W,O).

The normalized two-point kernel has already been identified with the
genuine PRODUCT m_z*m_w, and the quotient B_z/A is the surjective
second-insertion linear map, specializing to the original conormal
derivative on the diagonal.

This source constructs the four ACTUAL short exact module rows
  0 → A → B_z → B_z/A → 0,
  0 → B_z → M → M/B_z → 0,
  0 → B_z/A → M/A → M/B_z → 0,
  0 → A → M → M/A → 0,
and proves the commuting filtration square using the existing
SubmoduleFiltration.square, without assuming any determinant
commutativity.

For the reverse order, the same original A is obtained from the
commutativity of the product of genuine original point ideals.
This is the precise local geometric degree-zero predecessor of the
TWO-TERM original arithmeticInsertion filtration comparison; it does
not yet construct the other cohomological degree, the global divisor
sheaf, or the theta/metric comparison.

Source-only. No Lean compilation, new branch or workflow.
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

local instance actualLengthTwoFiltrationAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The actual normalized doubled-point ideal inside the original
affine section module. -/
noncomputable def complexFibreOriginalLengthTwoKernel
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    Submodule ℂ (ComplexFibreOpenSectionRing C σ W) :=
  (complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz).ker

/-- The actual first point ideal in the same original section module. -/
noncomputable def complexFibreOriginalFirstPointKernel
    (z : ℂ) :
    Submodule ℂ (ComplexFibreOpenSectionRing C σ W) :=
  (complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z).toLinearMap.ker

/-- A section vanishing under the full original normalized length-two
evaluation necessarily belongs to the genuine first point ideal. -/
theorem complexFibreOriginalLengthTwoKernel_le_first
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    complexFibreOriginalLengthTwoKernel C σ hSmooth p W i a hW r z w hz ≤
      complexFibreOriginalFirstPointKernel C σ hSmooth p W i a hW r z := by
  intro s hs
  change complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz s = (0,0) at hs
  have h := congrArg Prod.fst hs
  rw [complexFibreOriginalLengthTwoEvaluation_apply] at h
  exact h

/-- The four ORIGINAL exact rows and their commutative geometric
filtration square, by reusing the proven general submodule theorem.
No diagram or determinant equality is supplied as a hypothesis. -/
noncomputable def complexFibreOriginalLengthTwoFiltrationSquare
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    let A := complexFibreOriginalLengthTwoKernel C σ hSmooth p W i a hW r z w hz
    let B := complexFibreOriginalFirstPointKernel C σ hSmooth p W i a hW r z
    let h := complexFibreOriginalLengthTwoKernel_le_first
      C σ hSmooth p W i a hW r z w hz
    FiltrationSquare
      (SubmoduleFiltration.smallRow A B h)
      (submoduleExactRow B)
      (SubmoduleFiltration.quotientRow A B h)
      (submoduleExactRow A) :=
  SubmoduleFiltration.square
    (complexFibreOriginalLengthTwoKernel C σ hSmooth p W i a hW r z w hz)
    (complexFibreOriginalFirstPointKernel C σ hSmooth p W i a hW r z)
    (complexFibreOriginalLengthTwoKernel_le_first
      C σ hSmooth p W i a hW r z w hz)

/-- Reversing the two original point insertions DOES NOT change the
underlying length-two quotient submodule. This includes a repeated
point, where both sides are the square of the same actual point ideal.
The equality is derived from the actual product-ideal kernel
theorems, not from a supplied 'commuting insertion' assumption. -/
theorem complexFibreOriginalLengthTwoKernel_swap
    (z w : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (tz tw : ComplexFibreOpenSectionRing C σ W)
    (htz : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {tz})
    (htw : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w).toRingHom =
        Ideal.span {tw}) :
    complexFibreOriginalLengthTwoKernel
        C σ hSmooth p W i a hW r z w hz =
      complexFibreOriginalLengthTwoKernel
        C σ hSmooth p W i a hW r w z hw := by
  ext s
  have hleft :=
    complexFibreOriginalLengthTwoEvaluation_zero_iff_product
      C σ hSmooth p W i a hW r z w hz hw tz s htz
  have hright :=
    complexFibreOriginalLengthTwoEvaluation_zero_iff_product
      C σ hSmooth p W i a hW r w z hw hz tw s htw
  change
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz s = (0,0) ↔
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r w z hw s = (0,0)
  rw [hleft, hright]
  exact (mul_comm
    (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r z).toRingHom)
    (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i a hW r w).toRingHom)).symm ▸ Iff.rfl

end ArithCoh.Archimedean
