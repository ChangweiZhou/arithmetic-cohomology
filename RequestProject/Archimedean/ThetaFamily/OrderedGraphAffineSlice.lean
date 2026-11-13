import RequestProject.Archimedean.ThetaFamily.OrderedGraphAffineChart

/-!
# The literal affine chart of the actual ordered parameter fibre

The map is the spectrum of `GraphSlice.graphSlice` for the actual parameter
evaluation constructed on the selected affine parameter open. Its first
projection is the identity. Its second projection is the original curve
structure morphism followed by the actual affine parameter point.

These two projection identities identify this affine map with the restriction
of `orderedFibreMap` on the original complex curve. No ideal/module comparison,
kernel preservation, flatness of the parameter point, or gluing is asserted.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean.OrderedFamily
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart

variable {K : Type} [Field K] [NumberField K]
    {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
    {n : ℕ} {i : Fin n}
    {b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left}
    (d : Data C σ n i b)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)

local notation "X" => complexFibre C σ
local notation "B" => CategoryTheory.Comma.left (orderedParameters C σ n)
local notation "f" => complexFibreMap C σ
local notation "β" => CategoryTheory.Comma.hom (orderedParameters C σ n)
local notation "U" => d.curveOpen
local notation "V" => d.parameterOpen
local notation "A" => Γ(X, U)
local notation "R" => Γ(B, V)

local instance sliceCurveSectionAlgebra : Algebra ℂ A := affineSectionAlgebra f U
local instance sliceParameterSectionAlgebra : Algebra ℂ R := affineSectionAlgebra β V

/-- The spectrum of the actual slice map `a ⊗ r ↦ a * b*(r)`.
The parameter evaluation and both scalar actions retain their scheme origins. -/
def sliceSpec : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (A ⊗[ℂ] R)) :=
  Spec.map (CommRingCat.ofHom
    (GraphSlice.graphSlice («A» := A) (parameterSectionAlgHom d hb)).toRingHom)

/-- The literal first tensor inclusion is a section of the slice quotient. -/
@[reassoc] theorem sliceSpec_first :
    sliceSpec d hb ≫ tensorCurveProjection d = 𝟙 _ := by
  rw [sliceSpec, tensorCurveProjection, ← Spec.map_comp]
  have h : CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] R).toRingHom ≫
      CommRingCat.ofHom
        (GraphSlice.graphSlice («A» := A) (parameterSectionAlgHom d hb)).toRingHom =
          𝟙 (CommRingCat.of A) := by
    ext a
    change a * algebraMap ℂ A (parameterSectionAlgHom d hb 1) = a
    rw [map_one, map_one, mul_one]
  rw [h, Spec.map_id]

/-- The second projection is exactly the actual parameter evaluation after
the original affine curve structure map. -/
@[reassoc] theorem sliceSpec_parameter :
    sliceSpec d hb ≫ tensorParameterProjection d =
      curveStructure d ≫
        Spec.map (CommRingCat.ofHom (parameterSectionAlgHom d hb).toRingHom) := by
  rw [sliceSpec, tensorParameterProjection, curveStructure,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  change (1 : A) * algebraMap ℂ A (parameterSectionAlgHom d hb r) =
    algebraMap ℂ A (parameterSectionAlgHom d hb r)
  exact one_mul _

/-- The actual tensor slice is the restriction of the genuine whole-curve
ordered fibre map. The equality is proved from the two literal projections. -/
theorem sliceSpec_toOrderedTotal :
    sliceSpec d hb ≫ tensorToOrderedTotal d =
      d.curveAffine.fromSpec ≫ orderedFibreMap C σ n b hb := by
  apply pullback.hom_ext
  · simp only [Category.assoc, tensorToOrderedTotal_first,
      sliceSpec_first_assoc, Category.id_comp, orderedFibreMap_first, Category.comp_id]
  · simp only [Category.assoc, tensorToOrderedTotal_projection,
      sliceSpec_parameter_assoc, parameterSpec_fromSpec, orderedFibreMap_projection]
    rw [curveStructure_fromSpec, Category.assoc]

end ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart
