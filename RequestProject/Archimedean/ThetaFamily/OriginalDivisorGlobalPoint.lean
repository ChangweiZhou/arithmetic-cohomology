import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalChart
import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdeal

/-!
# Genuine geometric fibres of the original divisor family

The product point is a morphism to the actual self-product of the original
complex fibre. The family fibre is the global sections of its actual sheaf
pullback. The affine tensor point is identified with this same product point
through the constructed open chart; no scalar fibre replaces it.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- A pair of original complex-valued points, in the original self-product. -/
def originalDivisorPairPoint (x q : ComplexRationalPoint C σ) :
    Spec (CommRingCat.of ℂ) ⟶ oneGraphTotal (complexFibreMap C σ) :=
  pullback.lift x.val q.val (x.property.trans q.property.symm)

@[simp] theorem originalDivisorPairPoint_first (x q : ComplexRationalPoint C σ) :
    originalDivisorPairPoint C σ x q ≫ oneGraphFirst (complexFibreMap C σ) = x.val := by
  simp only [originalDivisorPairPoint, oneGraphFirst, pullback.lift_fst]

@[simp] theorem originalDivisorPairPoint_projection (x q : ComplexRationalPoint C σ) :
    originalDivisorPairPoint C σ x q ≫ oneGraphProjection (complexFibreMap C σ) = q.val := by
  simp only [originalDivisorPairPoint, oneGraphProjection, pullback.lift_snd]

/-- The actual geometric fibre of the global diagonal-minus-fixed family. -/
abbrev originalDivisorFamilyFibre (p x q : ComplexRationalPoint C σ) : ModuleCat ℂ :=
  GeometricComplexPointFibre (originalDivisorGlobalFamily C σ p)
    (originalDivisorPairPoint C σ x q)

namespace ChosenChartProduct

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p
local instance globalPointSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen

/-- Both coordinates of the checked tensor point are the original global
chosen-chart points, on the very same genuine self-product. -/
theorem productPoint_toOneGraph (w : ℂ × ℂ) :
    productPoint C σ hSmooth p w ≫ tensorToOneGraph C σ hSmooth p =
      originalDivisorPairPoint C σ
        (originalChartPoint C σ hSmooth p w.1)
        (originalChartPoint C σ hSmooth p w.2) := by
  have hleft : productPoint C σ hSmooth p w ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A).toRingHom) =
      evaluationSpec C σ hSmooth p w.1 := by
    rw [productPoint, evaluationSpec, ← Spec.map_comp]
    congr 1
    ext s
    change evaluationTensor C σ hSmooth p w (s ⊗ₜ[ℂ] (1 : A)) =
      evaluation C σ hSmooth p w.1 s
    simp only [evaluationTensor_tmul, map_one, mul_one]
  have hright : productPoint C σ hSmooth p w ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A).toRingHom) =
      evaluationSpec C σ hSmooth p w.2 := by
    rw [productPoint, evaluationSpec, ← Spec.map_comp]
    congr 1
    ext s
    change evaluationTensor C σ hSmooth p w ((1 : A) ⊗ₜ[ℂ] s) =
      evaluation C σ hSmooth p w.2 s
    simp only [evaluationTensor_tmul, map_one, one_mul]
  apply pullback.hom_ext
  · change (productPoint C σ hSmooth p w ≫ tensorToOneGraph C σ hSmooth p) ≫
        oneGraphFirst (complexFibreMap C σ) = _
    have he : tensorToOneGraph C σ hSmooth p ≫
        oneGraphFirst (complexFibreMap C σ) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A).toRingHom) ≫
            (d).isAffineOpen.fromSpec := by
      rw [tensorToOneGraph_first, ← Category.assoc]
      exact congrArg (fun k : tensorScheme C σ hSmooth p ⟶ affineScheme C σ hSmooth p =>
        k ≫ (d).isAffineOpen.fromSpec) (pullbackSpecIso_inv_fst ℂ A A)
    rw [Category.assoc, he, ← Category.assoc, hleft,
      originalDivisorPairPoint_first, evaluationSpec_fromSpec]
    rfl
  · change (productPoint C σ hSmooth p w ≫ tensorToOneGraph C σ hSmooth p) ≫
        oneGraphProjection (complexFibreMap C σ) = _
    rw [Category.assoc, tensorToOneGraph_projection, ← Category.assoc,
      tensorProjection, hright, originalDivisorPairPoint_projection,
      evaluationSpec_fromSpec]
    rfl

end ChosenChartProduct
end ArithCoh.Archimedean.ThetaFamily
