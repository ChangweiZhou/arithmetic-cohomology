module

public import RequestProject.Archimedean.OriginalCurveSectionGeneration
public import RequestProject.Archimedean.AlgebraicFibres
public import RequestProject.Archimedean.AffineSchemePoint
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The actual tensor-product charts on the complex fibre

The inverse image of an original curve chart is constructed as the actual
base change of that chart. Its spectrum presentation is obtained from the
cartesian square of the iterated complex fibre, restriction to the curve
chart, and the spectrum/tensor-product pullback isomorphism. Both projections
are recorded explicitly.

The two arithmetic scalar actions are fixed by the given embedding and the
actual structure morphism of the curve. This is a scheme-theoretic statement;
it adds no smoothness, dimension, analytic compactness, or Dolbeault assertion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Geom
open TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual arithmetic action on `ℂ`, restricted along the supplied embedding. -/
def complexFibreChartComplexAlgebra : Algebra (𝓞 K) ℂ :=
  (σ.comp (algebraMap (𝓞 K) K)).toAlgebra

/-- The arithmetic action on the original chart ring, from the actual curve map. -/
def complexFibreCurveChartAlgebra (i : Fin (C.dimension + 1)) :
    Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
  (C.curveChartScalar i).toAlgebra

/-- The actual inverse image of the original curve chart on the complex fibre. -/
def complexFibreCurveChartOpen (i : Fin (C.dimension + 1)) :
    (complexFibre C σ).Opens :=
  complexFibreι C σ ⁻¹ᵁ C.curveStandardOpen i

/-- This is the same open as the inverse image under the composite projective map. -/
theorem complexFibreCurveChartOpen_eq_projective_preimage (i : Fin (C.dimension + 1)) :
    complexFibreCurveChartOpen C σ i =
      (complexFibreι C σ ≫ C.embedding) ⁻¹ᵁ
        Projective.standardOpen (𝓞 K) C.dimension i := rfl

/-- The chart tensor product, with both actual arithmetic scalar maps explicit. -/
abbrev complexFibreCurveChartTensor (i : Fin (C.dimension + 1)) : Type :=
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    complexFibreCurveChartAlgebra C i
  ℂ ⊗[𝓞 K] Γ(C.X, C.curveStandardOpen i)

/-- The given iterated fibre is cartesian over the original arithmetic curve. -/
theorem complexFibre_isPullback :
    IsPullback (complexFibreι C σ) (complexFibreMap C σ)
      C.f (complexArithmeticBaseMap K σ) :=
  IsPullback.of_iso_pullback ⟨complexFibre_arithmetic_condition C σ⟩
    (complexFibreDirectIso C σ)
    (complexFibreDirectIso_hom_fst C σ)
    (complexFibreDirectIso_hom_snd C σ)

/-- The spectrum of the actual chart scalar map is its actual arithmetic morphism. -/
theorem curveChartScalar_spec (i : Fin (C.dimension + 1)) :
    Spec.map (CommRingCat.ofHom (C.curveChartScalar i)) =
      (C.curveStandardOpen_isAffine i).fromSpec ≫ C.f := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫
    C.f.appLE ⊤ (C.curveStandardOpen i) (by simp)) = _
  rw [Spec.map_comp]
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    (IsAffineOpen.SpecMap_appLE_fromSpec C.f
      (isAffineOpen_top (Spec (CommRingCat.of (𝓞 K))))
      (C.curveStandardOpen_isAffine i) (by simp))

/-- Restricting the actual arithmetic cartesian square gives the actual chart square. -/
theorem complexFibreCurveChart_isPullback (i : Fin (C.dimension + 1)) :
    IsPullback (complexFibreι C σ ∣_ C.curveStandardOpen i)
      ((complexFibreCurveChartOpen C σ i).ι ≫ complexFibreMap C σ)
      ((C.curveStandardOpen i).ι ≫ C.f) (complexArithmeticBaseMap K σ) :=
  (isPullback_morphismRestrict (complexFibreι C σ) (C.curveStandardOpen i)).paste_vert
    (complexFibre_isPullback C σ)

/-- The same cartesian square after the actual original chart is identified with its spectrum.
The complex base is the first factor, fixing the tensor-product convention. -/
theorem complexFibreCurveChart_tensor_isPullback (i : Fin (C.dimension + 1)) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
      complexFibreCurveChartAlgebra C i
    IsPullback
      ((complexFibreCurveChartOpen C σ i).ι ≫ complexFibreMap C σ)
      ((complexFibreι C σ ∣_ C.curveStandardOpen i) ≫
        (C.curveStandardOpen_isAffine i).isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) ℂ)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (𝓞 K) Γ(C.X, C.curveStandardOpen i)))) := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    complexFibreCurveChartAlgebra C i
  refine (complexFibreCurveChart_isPullback C σ i).flip.of_iso
    (Iso.refl _) (Iso.refl _) (C.curveStandardOpen_isAffine i).isoSpec (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp
  · simp
  · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
      complexArithmeticBaseMap_eq_spec K σ
  · change ((C.curveStandardOpen i).ι ≫ C.f) ≫ 𝟙 _ =
      (C.curveStandardOpen_isAffine i).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (C.curveChartScalar i))
    rw [curveChartScalar_spec]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
      Category.comp_id]

/-- The spectrum presentation of the actual complex chart, constructed from its pullback.
No chart isomorphism is supplied as an input. -/
def complexFibreCurveChartTensorIso (i : Fin (C.dimension + 1)) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
      complexFibreCurveChartAlgebra C i
    (complexFibreCurveChartOpen C σ i).toScheme ≅
      Spec (CommRingCat.of (complexFibreCurveChartTensor C σ i)) := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    complexFibreCurveChartAlgebra C i
  exact (complexFibreCurveChart_tensor_isPullback C σ i).isoPullback ≪≫
    pullbackSpecIso (𝓞 K) ℂ Γ(C.X, C.curveStandardOpen i)

/-- The tensor's left inclusion gives exactly the chart's actual complex structure map. -/
@[reassoc] theorem complexFibreCurveChartTensorIso_hom_left
    (i : Fin (C.dimension + 1)) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
      complexFibreCurveChartAlgebra C i
    (complexFibreCurveChartTensorIso C σ i).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom :
            ℂ →+* complexFibreCurveChartTensor C σ i)) =
      (complexFibreCurveChartOpen C σ i).ι ≫ complexFibreMap C σ := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    complexFibreCurveChartAlgebra C i
  simp only [complexFibreCurveChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

/-- The tensor's right inclusion gives exactly the restricted original-chart projection. -/
@[reassoc] theorem complexFibreCurveChartTensorIso_hom_right
    (i : Fin (C.dimension + 1)) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
      complexFibreCurveChartAlgebra C i
    (complexFibreCurveChartTensorIso C σ i).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom :
            Γ(C.X, C.curveStandardOpen i) →+* complexFibreCurveChartTensor C σ i)) =
      (complexFibreι C σ ∣_ C.curveStandardOpen i) ≫
        (C.curveStandardOpen_isAffine i).isoSpec.hom := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    complexFibreCurveChartAlgebra C i
  change (complexFibreCurveChartTensorIso C σ i).hom ≫
      Spec.map (CommRingCat.ofHom
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          Γ(C.X, C.curveStandardOpen i) →ₐ[𝓞 K]
            complexFibreCurveChartTensor C σ i))) = _
  simp only [complexFibreCurveChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

/-- The actual complex chart is affine because of the constructed spectrum isomorphism. -/
theorem complexFibreCurveChart_isAffineOpen (i : Fin (C.dimension + 1)) :
    IsAffineOpen (complexFibreCurveChartOpen C σ i) := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    complexFibreCurveChartAlgebra C i
  exact IsAffine.of_isIso (complexFibreCurveChartTensorIso C σ i).hom

end ArithCoh.Archimedean
