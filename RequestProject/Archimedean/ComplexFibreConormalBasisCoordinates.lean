import RequestProject.Archimedean.ComplexFibreNormalDeterminantFrame
import RequestProject.RelativeCanonical.AffineFreeFrameCoordinates

/-! Literal affine section coordinates of the basis extracted through the
actual polynomial-conormal receiver. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean.ComplexFibreExtendedConormal

namespace ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
variable [IsOpenImmersion (Spec.map f)]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)

/-- The extracted basis representation is the actual inverse module map. -/
theorem conormalBasis_repr_apply
    (x : extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f)
    (r : Fin C.codimension) :
    (conormalBasis C σ i f k a h).repr x r =
      (conormalBasisIso C σ i f k a h).inv x r := rfl

/-- The actual receiver cancels from the sheaf expression for each
extracted basis coordinate. -/
theorem conormalBasisIso_coordinate (r : Fin C.codimension) :
    (refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f).inv ≫
      (refinedConormalFrame C σ T
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
      freeSheafProjection (Spec T).ringCatSheaf C.codimension r =
    (tilde.functor T).map
      ((conormalBasisIso C σ i f k a h).inv ≫
        ModuleCat.ofHom (Finsupp.lapply r : (Fin C.codimension →₀ T) →ₗ[T] T)) ≫
      (tildeSelf (R := T)).hom := by
  have he : (tilde.functor T).map (conormalBasisIso C σ i f k a h).inv =
      (refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f).inv ≫
        (refinedConormalFrame C σ T
          (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
        (tildeFinsupp (R := T) (Fin C.codimension)).inv := by
    simp only [conormalBasisIso, CategoryTheory.Functor.preimageIso_inv,
      CategoryTheory.Functor.map_preimage, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [CategoryTheory.Functor.map_comp, he]
  simp only [Category.assoc]
  rw [← tildeFinsupp_projection]
  simp only [Iso.inv_hom_id_assoc]

/-- Each module coefficient equals the corresponding actual free-sheaf
coordinate of its canonical tilde section. -/
theorem conormalBasis_coordinate_toOpen
    (x : extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f)
    (r : Fin C.codimension) :
    ((refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f).inv ≫
      (refinedConormalFrame C σ T
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
      freeSheafProjection (Spec T).ringCatSheaf C.codimension r).app ⊤
      (tilde.toOpen (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f) ⊤ x) =
    (Scheme.ΓSpecIso T).inv ((conormalBasis C σ i f k a h).repr x r) := by
  rw [conormalBasisIso_coordinate]
  let q := (conormalBasisIso C σ i f k a h).inv ≫
    ModuleCat.ofHom (Finsupp.lapply r : (Fin C.codimension →₀ T) →ₗ[T] T)
  have hq := congrArg (fun z => z x) (tilde.toOpen_map_app q ⊤)
  change ((tilde.functor T).map q).app ⊤
      (tilde.toOpen (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f) ⊤ x) =
    (tilde.toOpen (ModuleCat.of T T) ⊤) (q x) at hq
  rw [tilde_toOpen_self_top] at hq
  exact hq

/-- An actual global conormal section determines one element of the actual
extended polynomial-conormal module, independently of every original frame. -/
def conormalSectionElement
    (z : Γ((complexLine C.toProjectiveFlatRelativeCurve σ
      (immersionConormalSheaf C.embedding)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f), ⊤)) :
    extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f :=
  (tilde.isoTop (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f)).inv
    ((refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f).hom.app ⊤ z)

/-- The basis coordinates of this common module element are exactly the
actual refined free-frame coordinates of the same sheaf section. -/
theorem conormalSectionElement_coordinate
    (z : Γ((complexLine C.toProjectiveFlatRelativeCurve σ
      (immersionConormalSheaf C.embedding)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f), ⊤))
    (r : Fin C.codimension) :
    (conormalBasis C σ i f k a h).repr (conormalSectionElement C σ i f z) r =
      (Scheme.ΓSpecIso T).hom
        (((refinedConormalFrame C σ T
          (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
          freeSheafProjection (Spec T).ringCatSheaf C.codimension r).app ⊤ z) := by
  have hx :
      tilde.toOpen (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f) ⊤
        (conormalSectionElement C σ i f z) =
      (refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f).hom.app ⊤ z :=
    (tilde.isoTop (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f)).inv_hom_id_apply _
  have hc := conormalBasis_coordinate_toOpen C σ i f k a h
    (conormalSectionElement C σ i f z) r
  rw [hx] at hc
  have hcancel := congrArg
    (fun q => q.app ⊤ z)
    (refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f).hom_inv_id
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hcancel
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hc ⊢
  rw [hcancel] at hc
  have hv := congrArg (fun q => (Scheme.ΓSpecIso T).hom q) hc
  simpa only [Iso.inv_hom_id_apply] using hv.symm

end ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
