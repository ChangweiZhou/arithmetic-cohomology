import RequestProject.Archimedean.ComplexFibreExtendedConormal
import RequestProject.Archimedean.RefinedOriginalConormalFrames
import RequestProject.Archimedean.NormalDeterminantFrameChange

/-!
# The original normal determinant on an actual refined complex chart

The conormal basis is extracted from the original arithmetic equation frame
through the constructed actual conormal comparison and fully faithful tilde.
The normal determinant map uses the original inverse-determinant cocycle
frame and the dual exterior coordinate of precisely this transported basis.
The only additional inputs are geometric chart maps and their factorization;
no basis, module comparison, or determinant compatibility is supplied.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal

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

/-- The actual arithmetic equation frame, carried to the actual polynomial
conormal module. Full faithfulness extracts its unique module map. -/
def conormalBasisIso :
    ModuleCat.of T (Fin C.codimension →₀ T) ≅
      extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f :=
  (tilde.functor T).preimageIso
    (tildeFinsupp (R := T) (Fin C.codimension) ≪≫
      (refinedConormalFrame C σ T
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).symm ≪≫
      refinedConormalIso C.toProjectiveFlatRelativeCurve σ i f)

/-- The ordered basis is the transported original equation basis, not a
choice of an unrelated basis of the target module. -/
def conormalBasis :
    Module.Basis (Fin C.codimension) T
      (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f) :=
  (Finsupp.basisSingleOne (R := T)).map (conormalBasisIso C σ i f k a h).toLinearEquiv

/-- The actual normal factor comparison, normalized by the same original
frame used in the determinant cocycle. -/
def normalFactorIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (arithmeticNormalDeterminant C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) ≅
      tilde (ModuleCat.of T
        (Module.Dual T
          (⋀[T]^C.codimension
            (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f)))) :=
  refinedNormalFrame C σ T
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h ≪≫
    (tildeSelf (R := T)).symm ≪≫
    (tilde.functor T).mapIso
      ((dualDeterminantFrame (conormalBasis C σ i f k a h)).symm.toModuleIso)

/-- The comparison preserves the original normal coordinate exactly. -/
theorem normalFactorIso_coordinate :
    (refinedNormalFrame C σ T
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).inv ≫
      (normalFactorIso C σ i f k a h).hom ≫
        (tilde.functor T).map
          (dualDeterminantFrame (conormalBasis C σ i f k a h)).toModuleIso.hom =
      (tildeSelf (R := T)).inv := by
  simp only [normalFactorIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp]
  have he : (dualDeterminantFrame (conormalBasis C σ i f k a h)).symm.toModuleIso.hom ≫
      (dualDeterminantFrame (conormalBasis C σ i f k a h)).toModuleIso.hom = 𝟙 _ := by
    exact (dualDeterminantFrame (conormalBasis C σ i f k a h)).toModuleIso.inv_hom_id
  rw [he]
  simp only [CategoryTheory.Functor.map_id, Iso.symm_hom]
  exact CategoryTheory.Category.comp_id _

/-- Its normalized dual generator evaluates to one on the actual transported
ordered equation wedge. -/
theorem normalFactor_generator_evaluation :
    ((dualDeterminantFrame (conormalBasis C σ i f k a h)).symm 1)
      (exteriorPower.ιMulti T C.codimension (conormalBasis C σ i f k a h)) = 1 :=
  NormalDeterminantFrameChange.dualDeterminantFrame_symm_one_apply_ιMulti _

end ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
