import RequestProject.Archimedean.ComplexProjectiveAmbientProjections
import RequestProject.Archimedean.AffineOpenSpecSections

/-! The actual ambient tensor chart identifies sections with their original
geometric scalar action and their literal projective pullbacks. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

/-- Global sections of the actual chart isomorphism, followed by the canonical
identification of the restricted scheme's global sections with sections on the
open. No algebra action is transported through this equivalence. -/
def complexProjectiveAmbientChartSectionRingEquiv :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) ≃+*
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  exact ((Scheme.ΓSpecIso (CommRingCat.of
      (ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)))).symm ≪≫
    Scheme.Γ.mapIso (complexProjectiveAmbientChartTensorIso C σ i).op ≪≫
    (complexProjectiveAmbientChartOpen C σ i).topIso).commRingCatIsoToRingEquiv

/-- The equivalence is literally pullback along the constructed chart
isomorphism, applied to the canonical section of the affine spectrum. -/
theorem complexProjectiveAmbientChartSectionRingEquiv_apply :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    ∀ t : ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i),
      complexProjectiveAmbientChartSectionRingEquiv C σ i t =
        ((Scheme.ΓSpecIso (CommRingCat.of
          (ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)))).inv ≫
          (complexProjectiveAmbientChartTensorIso C σ i).hom.appTop ≫
          (complexProjectiveAmbientChartOpen C σ i).topIso.hom).hom t := by
  intros
  rfl

/-- The left inclusion agrees with the already defined geometric complex
scalar map on the actual open. -/
theorem complexProjectiveAmbientChartSectionRingEquiv_includeLeft (c : ℂ) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    complexProjectiveAmbientChartSectionRingEquiv C σ i
        (c ⊗ₜ[𝓞 K] (1 : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i))) =
      affineSectionScalarMap (pullback.snd (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
        (complexProjectiveAmbientChartOpen C σ i) c := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  have h := originalGammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := 𝓞 K) (A := ℂ) (B := Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i))))
    (complexProjectiveAmbientChartTensorIso C σ i).hom
  rw [complexProjectiveAmbientChartTensorIso_hom_left, Scheme.Hom.comp_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (complexProjectiveAmbientChartOpen C σ i).topIso.hom).hom c) h
  simpa only [Category.assoc, originalOpen_ι_appTop_topIso,
    complexProjectiveAmbientChartSectionRingEquiv_apply, affineSectionScalarMap,
    Scheme.Hom.appLE, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply] using h'

/-- The right inclusion agrees with the actual section pullback from the
original projective chart. -/
theorem complexProjectiveAmbientChartSectionRingEquiv_includeRight
    (b : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    complexProjectiveAmbientChartSectionRingEquiv C σ i ((1 : ℂ) ⊗ₜ[𝓞 K] b) =
      (complexProjectiveAmbientProjection C σ).app (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) b := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  have h := originalGammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := ℂ) (B := Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i))).toRingHom)
    (complexProjectiveAmbientChartTensorIso C σ i).hom
  rw [complexProjectiveAmbientChartTensorIso_hom_right, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (complexProjectiveAmbientChartOpen C σ i).topIso.hom).hom b) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc,
    complexProjectiveAmbientChartOpen, originalRestrict_appTop_topIso,
    complexProjectiveAmbientChartSectionRingEquiv_apply,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    Algebra.TensorProduct.includeRight_apply] using h'

/-- The same actual section-ring equivalence respects the existing
`affineSectionAlgebra` induced by the ambient scheme's structure morphism. -/
def complexProjectiveAmbientChartSectionAlgEquiv :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) := affineSectionAlgebra (pullback.snd (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
      (complexProjectiveAmbientChartOpen C σ i)
    ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) ≃ₐ[ℂ]
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) := affineSectionAlgebra (pullback.snd (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexProjectiveAmbientChartOpen C σ i)
  refine { complexProjectiveAmbientChartSectionRingEquiv C σ i with commutes' := ?_ }
  intro c
  exact complexProjectiveAmbientChartSectionRingEquiv_includeLeft C σ i c

/-- The algebra equivalence has exactly the underlying section-ring map. -/
theorem complexProjectiveAmbientChartSectionAlgEquiv_apply :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) := affineSectionAlgebra (pullback.snd (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
      (complexProjectiveAmbientChartOpen C σ i)
    ∀ t : ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i),
      complexProjectiveAmbientChartSectionAlgEquiv C σ i t =
        complexProjectiveAmbientChartSectionRingEquiv C σ i t := by
  intros
  rfl


end ArithCoh.Archimedean
