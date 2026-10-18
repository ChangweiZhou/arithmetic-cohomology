import RequestProject.Archimedean.ComplexFibreChartIdealBaseChange
import RequestProject.Archimedean.ComplexProjectiveAmbientSections
import RequestProject.Archimedean.ComplexFibreChartSections
import RequestProject.Archimedean.AffineSectionPullback

/-!
# The normalized tensor ideal is the actual complex-embedding chart ideal

The quotient square is proved on the two tensor factors using the original
geometric projection square. Its kernel equivalence therefore uses the
actual embedding map; no quotient square or presentation is an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective
open TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreActualChartIdeal

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance arithmeticCurveAlgebra : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
  complexFibreCurveChartAlgebra C i

local instance actualAmbientAlgebra :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
local instance actualCurveAlgebra :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

/-- The actual section quotient of the complex projective embedding. -/
def actualQuotient :
    Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →ₐ[ℂ]
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionPullbackAlgHom (complexFibreMap C σ)
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexFibreProjectiveEmbedding C σ) (complexFibreProjectiveEmbedding_base C σ)
    (complexProjectiveAmbientChartOpen C σ i) (complexFibreCurveChartOpen C σ i)
    (complexProjectiveAmbientChart_curve_preimage C σ i).ge

/-- Right tensor generators commute by the original projective-embedding square. -/
theorem quotient_includeRight (s : ComplexFibreChartIdealBaseChange.Ambient C i) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
    actualQuotient C σ i
        (complexProjectiveAmbientChartSectionAlgEquiv C σ i ((1 : ℂ) ⊗ₜ[𝓞 K] s)) =
      complexFibreCurveChartSectionAlgEquiv C σ i
        ((1 : ℂ) ⊗ₜ[𝓞 K] (C.embedding.app (standardOpen (𝓞 K) C.dimension i)).hom s) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
  rw [complexProjectiveAmbientChartSectionAlgEquiv_apply,
    complexProjectiveAmbientChartSectionRingEquiv_includeRight,
    complexFibreCurveChartSectionAlgEquiv_apply,
    complexFibreCurveChartSectionRingEquiv_includeRight]
  change ((complexProjectiveAmbientProjection C σ).app (standardOpen (𝓞 K) C.dimension i) ≫
    (complexFibreProjectiveEmbedding C σ).appLE
      (complexProjectiveAmbientChartOpen C σ i) (complexFibreCurveChartOpen C σ i)
      (complexProjectiveAmbientChart_curve_preimage C σ i).ge).hom s = _
  dsimp only [complexProjectiveAmbientChartOpen]
  rw [← Scheme.Hom.comp_appLE]
  simp only [complexFibreProjectiveEmbedding_projection]
  change ((complexFibreι C σ ≫ C.embedding).appLE
    (standardOpen (𝓞 K) C.dimension i)
    ((complexFibreι C σ ≫ C.embedding) ⁻¹ᵁ standardOpen (𝓞 K) C.dimension i)
    le_rfl).hom s = _
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.comp_app]
  rfl

/-- The actual quotient square, before passing to kernels. -/
theorem quotient_square :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
    (actualQuotient C σ i).comp
        (complexProjectiveAmbientChartSectionAlgEquiv C σ i).toAlgHom =
      (complexFibreCurveChartSectionAlgEquiv C σ i).toAlgHom.comp
        (ComplexFibreChartIdealBaseChange.quotient C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
  apply AlgHom.coe_ringHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro c
    change actualQuotient C σ i
        (complexProjectiveAmbientChartSectionAlgEquiv C σ i
          (algebraMap ℂ (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i) c)) =
      complexFibreCurveChartSectionAlgEquiv C σ i
        (ComplexFibreChartIdealBaseChange.quotient C σ i
          (algebraMap ℂ (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i) c))
    rw [AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
  · apply RingHom.ext
    intro s
    change actualQuotient C σ i
        (complexProjectiveAmbientChartSectionAlgEquiv C σ i ((1 : ℂ) ⊗ₜ[𝓞 K] s)) =
      complexFibreCurveChartSectionAlgEquiv C σ i
        ((1 : ℂ) ⊗ₜ[𝓞 K] (C.embedding.app (standardOpen (𝓞 K) C.dimension i)).hom s)
    exact quotient_includeRight C σ i s

/-- The actual complex embedding's chart ideal. -/
abbrev actualIdeal := RingHom.ker (actualQuotient C σ i)

/-- The kernel map is induced by the actual ambient chart equivalence. -/
def kernelEquiv :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
    haveI := RingHomInvPair.of_ringEquiv (complexProjectiveAmbientChartSectionRingEquiv C σ i)
    haveI := RingHomInvPair.symm
      ((complexProjectiveAmbientChartSectionRingEquiv C σ i) :
      (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i) →+*
        Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
      ((complexProjectiveAmbientChartSectionRingEquiv C σ i).symm :
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →+*
        (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i))
    ComplexFibreChartIdealBaseChange.tensorIdeal C σ i ≃ₛₗ[
      ((complexProjectiveAmbientChartSectionRingEquiv C σ i) :
      (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i) →+*
        Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))]
        actualIdeal C σ i := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
  haveI := RingHomInvPair.of_ringEquiv (complexProjectiveAmbientChartSectionRingEquiv C σ i)
  haveI := RingHomInvPair.symm
    ((complexProjectiveAmbientChartSectionRingEquiv C σ i) :
      (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i) →+*
        Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
    ((complexProjectiveAmbientChartSectionRingEquiv C σ i).symm :
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →+*
        (ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i))
  let a := complexProjectiveAmbientChartSectionRingEquiv C σ i
  let b := complexFibreCurveChartSectionRingEquiv C σ i
  have square (x) : actualQuotient C σ i (a x) =
      b (ComplexFibreChartIdealBaseChange.quotient C σ i x) :=
    AlgHom.congr_fun (quotient_square C σ i) x
  exact
    { toFun := fun x => ⟨a x.1, by
        change actualQuotient C σ i (a x.1) = 0
        rw [square, x.property, map_zero]⟩
      invFun := fun y => ⟨a.symm y.1, by
        change ComplexFibreChartIdealBaseChange.quotient C σ i (a.symm y.1) = 0
        apply b.injective
        rw [← square, a.apply_symm_apply, map_zero]
        exact y.property⟩
      left_inv := by
        intro x
        exact Subtype.ext (a.symm_apply_apply x.1)
      right_inv := by
        intro y
        exact Subtype.ext (a.apply_symm_apply y.1)
      map_add' := by
        intro x y
        exact Subtype.ext (a.map_add x.1 y.1)
      map_smul' := by
        intro r x
        exact Subtype.ext (a.map_mul r x.1) }

/-- No scalar is inserted by the kernel comparison. -/
theorem kernelEquiv_inclusion :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
    ∀ x : ComplexFibreChartIdealBaseChange.tensorIdeal C σ i,
      (kernelEquiv C σ i x).1 = complexProjectiveAmbientChartSectionRingEquiv C σ i x.1 := by
  intros
  rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The full comparison sends each original ideal generator to its literal
pullback by the original complex ambient projection. -/
theorem original_generator (z : ComplexFibreChartIdealBaseChange.originalIdeal C i) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
    (kernelEquiv C σ i (ComplexFibreChartIdealBaseChange.idealEquiv C σ i
      (((1 : ℂ) ⊗ₜ[𝓞 K] (1 : ComplexFibreChartIdealBaseChange.Ambient C i)) ⊗ₜ z))).1 =
      (complexProjectiveAmbientProjection C σ).app (standardOpen (𝓞 K) C.dimension i) z.1 := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra (standardOpen (𝓞 K) C.dimension i)
  rw [kernelEquiv_inclusion, ComplexFibreChartIdealBaseChange.idealEquiv_tmul, one_mul]
  exact complexProjectiveAmbientChartSectionRingEquiv_includeRight C σ i z.1

end ArithCoh.Archimedean.ComplexFibreActualChartIdeal
