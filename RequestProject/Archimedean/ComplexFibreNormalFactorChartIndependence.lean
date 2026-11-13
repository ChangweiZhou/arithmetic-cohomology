import RequestProject.Archimedean.ComplexFibreConormalBasisTransition
import RequestProject.Archimedean.RefinedNormalFrameTransition
import RequestProject.RelativeCanonical.OriginalChartIntersectionLift
import RequestProject.RelativeCanonical.OriginalLineFrameHomExt
import RequestProject.RelativeCanonical.AffineScalarCoordinateNaturality

/-!
# Independence of the actual local normal factor from the original chart

The overlap map is constructed from the two actual original chart
factorizations. The original normal cocycle and the determinant of the
actual transported conormal basis change are proved to give the same
literal scalar. The resulting isomorphism equality has no supplied
basis, matrix, freeness, or determinant-compatibility premise.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Geom ArithCoh.RelativeCanonical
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

/-- The local normal comparison followed by its actual dual-basis
coordinate is precisely the already defined original normal coordinate. -/
theorem normalFactorIso_hom_dual_coordinate :
    (normalFactorIso C σ i f k a h).hom ≫
      (tilde.functor T).map
        (dualDeterminantFrame (conormalBasis C σ i f k a h)).toModuleIso.hom =
    (refinedNormalFrame C σ T
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
        (tildeSelf (R := T)).inv := by
  have he := congrArg
    (fun q => (refinedNormalFrame C σ T
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫ q)
    (normalFactorIso_coordinate C σ i f k a h)
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using he

variable (l : C.regularImmersion.ι)
variable (aₗ : Spec T ⟶ (conormalCover C l).toScheme)
variable (hₗ : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = aₗ ≫ (conormalCover C l).ι)

/-- The actual local normal-factor comparison is independent of which
original regular-immersion chart contains the same refined complex chart.
Every comparison is constructed from the two geometric factorizations. -/
theorem normalFactorIso_chart_independent :
    normalFactorIso C σ i f k a h = normalFactorIso C σ i f l aₗ hₗ := by
  let j := refinedChartMap C.toProjectiveFlatRelativeCurve σ i f
  let α := j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ
  let W := conormalCover C k ⊓ conormalCover C l
  let b := originalChartIntersectionLift α a aₗ h hₗ
  have hb : α = b ≫ W.ι :=
    (originalChartIntersectionLift_fac α a aₗ h hₗ).symm
  let τ : Γ(C.X, W) ⟶ T := W.topIso.inv ≫ b.appTop ≫ (Scheme.ΓSpecIso T).hom
  let bk := conormalBasis C σ i f k a h
  let bl := conormalBasis C σ i f l aₗ hₗ
  let A := frameTransitionMatrix (conormalCover C) (conormalCoordinates C)
    l k W inf_le_right inf_le_left
  let g := normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)
  have hmatrix : bl.toMatrix bk = A.map τ.hom :=
    conormalBasis_toMatrix_of_overlapFactor C σ i f k l a aₗ h hₗ b hb
  have hdet : (bl.toMatrix bk).det = τ (g.transition k l) := by
    change (bl.toMatrix bk).det = τ.hom A.det
    rw [hmatrix, RingHom.map_det]
    rfl
  let q : ModuleCat.of T T ⟶ ModuleCat.of T T :=
    (dualDeterminantFrame bl).symm.toModuleIso.hom ≫
      (dualDeterminantFrame bk).toModuleIso.hom
  have hq (x : T) : q x = τ (g.transition k l) * x := by
    change dualDeterminantFrame bk ((dualDeterminantFrame bl).symm x) = _
    rw [NormalDeterminantFrameChange.dualDeterminantFrame_change_basis bk bl,
      LinearEquiv.apply_symm_apply, hdet]
  have hright :
      (normalFactorIso C σ i f l aₗ hₗ).hom ≫
        (tilde.functor T).map (dualDeterminantFrame bk).toModuleIso.hom =
      (refinedNormalFrame C σ T j l aₗ hₗ).hom ≫
        (tildeSelf (R := T)).inv ≫ (tilde.functor T).map q := by
    simp only [normalFactorIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
      q, CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  apply Iso.ext
  apply (cancel_mono ((tilde.functor T).map
    (dualDeterminantFrame bk).toModuleIso.hom)).mp
  rw [normalFactorIso_hom_dual_coordinate, hright]
  apply lineFrame_hom_ext_top (refinedNormalFrame C σ T j l aₗ hₗ)
  intro s
  change (refinedNormalFrame C σ T j k a h).hom.app ⊤ s =
    ((tilde.functor T).map q).app ⊤
      ((refinedNormalFrame C σ T j l aₗ hₗ).hom.app ⊤ s)
  apply (CategoryTheory.ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).hom).1
  rw [tilde_scalar_map_top_affine, hq]
  exact refinedNormalFrame_transition_affine C σ T j k l a aₗ h hₗ b hb s

end ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
