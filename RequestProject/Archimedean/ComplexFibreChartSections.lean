module

public import RequestProject.Archimedean.ComplexFibreChartTensor
public import RequestProject.Archimedean.AffineSchemePoint

/-!
# Actual sections and coordinates on the complex curve charts

The tensor-product chart isomorphism induces its section-ring equivalence by
the genuine global-section functor. The left tensor inclusion gives exactly
the existing scalar action induced by `complexFibreMap`; the right inclusion
gives exactly pullback by `complexFibreι`. The actual pulled-back projective
coordinate ratios therefore generate the section algebra over these scalars.

This is an algebraic base-change and generation theorem. It imposes no new
smoothness or dimension hypothesis and asserts no analytic compactness,
manifold structure, Dolbeault construction, or determinant regularization.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean

private theorem gammaSpec_inv_pullback {R S : CommRingCat} {X : Scheme}
    (f : R ⟶ S) (g : X ⟶ Spec S) :
    f ≫ (Scheme.ΓSpecIso S).inv ≫ g.appTop =
      (Scheme.ΓSpecIso R).inv ≫ (g ≫ Spec.map f).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun h => h ≫ g.appTop) (Scheme.ΓSpecIso_inv_naturality f)

private theorem open_ι_appTop_topIso {X : Scheme} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

private theorem restrict_appTop_topIso {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens) :
    U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
  have h := congrArg Scheme.Hom.appTop (Scheme.Opens.toSpecΓ_naturality f U)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Opens.toSpecΓ_appTop, Scheme.Opens.toSpecΓ_appTop] at h
  have h' := congrArg (fun g =>
    (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ g ≫ (f ⁻¹ᵁ U).topIso.hom) h
  simpa only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

/-- Global sections of the actual chart isomorphism, followed by the canonical
identification of the restricted scheme's global sections with sections on the
open. No algebra action is transported through this equivalence. -/
def complexFibreCurveChartSectionRingEquiv :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    complexFibreCurveChartTensor C σ i ≃+*
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := complexFibreCurveChartAlgebra C i
  exact ((Scheme.ΓSpecIso (CommRingCat.of
      (complexFibreCurveChartTensor C σ i))).symm ≪≫
    Scheme.Γ.mapIso (complexFibreCurveChartTensorIso C σ i).op ≪≫
    (complexFibreCurveChartOpen C σ i).topIso).commRingCatIsoToRingEquiv

/-- The equivalence is literally pullback along the constructed chart
isomorphism, applied to the canonical section of the affine spectrum. -/
theorem complexFibreCurveChartSectionRingEquiv_apply :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    ∀ t : complexFibreCurveChartTensor C σ i,
      complexFibreCurveChartSectionRingEquiv C σ i t =
        ((Scheme.ΓSpecIso (CommRingCat.of
          (complexFibreCurveChartTensor C σ i))).inv ≫
          (complexFibreCurveChartTensorIso C σ i).hom.appTop ≫
          (complexFibreCurveChartOpen C σ i).topIso.hom).hom t := by
  intros
  rfl

/-- The left inclusion agrees with the already defined geometric complex
scalar map on the actual open. -/
theorem complexFibreCurveChartSectionRingEquiv_includeLeft (c : ℂ) :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    complexFibreCurveChartSectionRingEquiv C σ i
        (c ⊗ₜ[𝓞 K] (1 : Γ(C.X, C.curveStandardOpen i))) =
      affineSectionScalarMap (complexFibreMap C σ)
        (complexFibreCurveChartOpen C σ i) c := by
  letI := complexFibreChartComplexAlgebra σ
  letI := complexFibreCurveChartAlgebra C i
  have h := gammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := 𝓞 K) (A := ℂ) (B := Γ(C.X, C.curveStandardOpen i))))
    (complexFibreCurveChartTensorIso C σ i).hom
  rw [complexFibreCurveChartTensorIso_hom_left, Scheme.Hom.comp_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (complexFibreCurveChartOpen C σ i).topIso.hom).hom c) h
  simpa only [Category.assoc, open_ι_appTop_topIso,
    complexFibreCurveChartSectionRingEquiv_apply, affineSectionScalarMap,
    Scheme.Hom.appLE, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply] using h'

/-- The right inclusion agrees with the actual section pullback from the
original arithmetic curve chart. -/
theorem complexFibreCurveChartSectionRingEquiv_includeRight
    (b : Γ(C.X, C.curveStandardOpen i)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    complexFibreCurveChartSectionRingEquiv C σ i ((1 : ℂ) ⊗ₜ[𝓞 K] b) =
      (complexFibreι C σ).app (C.curveStandardOpen i) b := by
  letI := complexFibreChartComplexAlgebra σ
  letI := complexFibreCurveChartAlgebra C i
  have h := gammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := ℂ) (B := Γ(C.X, C.curveStandardOpen i))).toRingHom)
    (complexFibreCurveChartTensorIso C σ i).hom
  rw [complexFibreCurveChartTensorIso_hom_right, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (complexFibreCurveChartOpen C σ i).topIso.hom).hom b) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc,
    complexFibreCurveChartOpen, restrict_appTop_topIso,
    complexFibreCurveChartSectionRingEquiv_apply,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    Algebra.TensorProduct.includeRight_apply] using h'

/-- The same actual section-ring equivalence respects the existing
`affineSectionAlgebra` induced by the complex fibre's structure morphism. -/
def complexFibreCurveChartSectionAlgEquiv :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    letI := affineSectionAlgebra (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)
    complexFibreCurveChartTensor C σ i ≃ₐ[ℂ]
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := complexFibreCurveChartAlgebra C i
  letI := affineSectionAlgebra (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i)
  refine { complexFibreCurveChartSectionRingEquiv C σ i with commutes' := ?_ }
  intro c
  exact complexFibreCurveChartSectionRingEquiv_includeLeft C σ i c

/-- The algebra equivalence has exactly the underlying section-ring map. -/
theorem complexFibreCurveChartSectionAlgEquiv_apply :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    letI := affineSectionAlgebra (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)
    ∀ t : complexFibreCurveChartTensor C σ i,
      complexFibreCurveChartSectionAlgEquiv C σ i t =
        complexFibreCurveChartSectionRingEquiv C σ i t := by
  intros
  rfl

/-- The complex ratio section is the genuine pullback of the accepted
coordinate section on the original arithmetic curve. -/
def complexFibreCurveCoordinateSection (j : Fin (C.dimension + 1)) :
    Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  (complexFibreι C σ).app (C.curveStandardOpen i) (C.curveCoordinateSection i j)

/-- Successive pullback of the ratio is the direct pullback of `X_j / X_i`
along the composite to the ambient projective scheme. -/
theorem complexFibreCurveCoordinateSection_eq_composite
    (j : Fin (C.dimension + 1)) :
    complexFibreCurveCoordinateSection C σ i j =
      (complexFibreι C σ ≫ C.embedding).app
        (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
        (ArithCoh.Projective.coordinateSection (𝓞 K) C.dimension i j) := by
  rw [Scheme.Hom.comp_app]
  rfl

/-- The tensor generator maps to the actual complex coordinate ratio. -/
theorem complexFibreCurveChartSectionAlgEquiv_one_tmul_coordinate
    (j : Fin (C.dimension + 1)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := complexFibreCurveChartAlgebra C i
    letI := affineSectionAlgebra (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)
    complexFibreCurveChartSectionAlgEquiv C σ i
        ((1 : ℂ) ⊗ₜ[𝓞 K] C.curveCoordinateSection i j) =
      complexFibreCurveCoordinateSection C σ i j := by
  letI := complexFibreChartComplexAlgebra σ
  letI := complexFibreCurveChartAlgebra C i
  letI := affineSectionAlgebra (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i)
  exact complexFibreCurveChartSectionRingEquiv_includeRight C σ i _

/-- The finite family of actual pulled-back projective ratios generates the
actual section algebra over its independently fixed geometric complex scalars. -/
theorem complexFibreCurveCoordinateSection_adjoin_top :
    letI := affineSectionAlgebra (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)
    Algebra.adjoin ℂ (Set.range (complexFibreCurveCoordinateSection C σ i)) = ⊤ := by
  letI := complexFibreChartComplexAlgebra σ
  letI := complexFibreCurveChartAlgebra C i
  letI := affineSectionAlgebra (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i)
  let e := complexFibreCurveChartSectionAlgEquiv C σ i
  have ht : Algebra.adjoin ℂ
      (((1 : ℂ) ⊗ₜ[𝓞 K] ·) '' Set.range (C.curveCoordinateSection i)) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top
      (Set.range (C.curveCoordinateSection i)) (C.curveCoordinateSection_adjoin_top i)
  have himage : e.toAlgHom ''
      (((1 : ℂ) ⊗ₜ[𝓞 K] ·) '' Set.range (C.curveCoordinateSection i)) =
      Set.range (complexFibreCurveCoordinateSection C σ i) := by
    ext s
    constructor
    · rintro ⟨t, ⟨b, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, (complexFibreCurveChartSectionAlgEquiv_one_tmul_coordinate C σ i j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(1 : ℂ) ⊗ₜ[𝓞 K] C.curveCoordinateSection i j,
        ⟨C.curveCoordinateSection i j, ⟨j, rfl⟩, rfl⟩,
        complexFibreCurveChartSectionAlgEquiv_one_tmul_coordinate C σ i j⟩
  rw [← himage, Algebra.adjoin_image, ht, Algebra.map_top]
  exact (AlgHom.range_eq_top e.toAlgHom).mpr e.surjective

end ArithCoh.Archimedean
