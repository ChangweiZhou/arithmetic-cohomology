module

public import RequestProject.SerreLambda.TwoTermGeometricHomotopy
public import RequestProject.SerreLambda.IntegralDualConeNaturalityCore
public import RequestProject.SerreLambda.IntegralDualNaturality

/-! Naturality of the literal shifted-dual two-term coordinates. Every
active component is computed from the original extendXIso and the actual
transpose; all other components have zero source. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {δ : C0 →ₗ[R] C1} (M N : FiniteProjectiveModel R δ) (f : TwoTermHom M.d N.d) (s : ℤ)

/-- The actual two-term model map extended in its original degrees. -/
def finiteModelCochainMap : finiteProjectiveModelComplex M ⟶ finiteProjectiveModelComplex N :=
  HomologicalComplex.extendMap (twoTermCochainMap f) ComplexShape.embeddingUpNat

theorem finiteModelCochainMap_input_coordinates :
    (finiteModelDualInputIso M s).inv ≫
      (finiteModelCochainMap M N f).f (s - (s - 1)) ≫
        (finiteModelDualInputIso N s).hom = ModuleCat.ofHom f.f1 := by
  change ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat
      (i := 1) (by change (1 : ℤ) = s - (s - 1); omega)).inv ≫
    (HomologicalComplex.extendMap (twoTermCochainMap f) ComplexShape.embeddingUpNat).f
      (s - (s - 1)) ≫
    ((twoTermCochain N.d).extendXIso ComplexShape.embeddingUpNat
      (i := 1) (by change (1 : ℤ) = s - (s - 1); omega)).hom = _
  rw [HomologicalComplex.extendMap_f _ _
    (show ComplexShape.embeddingUpNat.f 1 = s - (s - 1) by change (1 : ℤ) = _; omega)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem finiteModelCochainMap_output_coordinates :
    (finiteModelDualOutputIso M s).inv ≫
      (finiteModelCochainMap M N f).f (s - s) ≫
        (finiteModelDualOutputIso N s).hom = ModuleCat.ofHom f.f0 := by
  change ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat
      (i := 0) (by change (0 : ℤ) = s - s; omega)).inv ≫
    (HomologicalComplex.extendMap (twoTermCochainMap f) ComplexShape.embeddingUpNat).f (s - s) ≫
    ((twoTermCochain N.d).extendXIso ComplexShape.embeddingUpNat
      (i := 0) (by change (0 : ℤ) = s - s; omega)).hom = _
  rw [HomologicalComplex.extendMap_f _ _
    (show ComplexShape.embeddingUpNat.f 0 = s - s by change (0 : ℤ) = _; omega)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem finiteModelDualMap_source_coordinates :
    (finiteModelShiftedDualSourceIso N s).inv ≫
      (dualCxMap (N := s) (finiteModelCochainMap M N f)).f (s - 1) ≫
        (finiteModelShiftedDualSourceIso M s).hom = ModuleCat.ofHom f.f1.dualMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  change φ ((finiteModelDualInputIso N s).hom.hom
    (((finiteModelCochainMap M N f).f (s - (s - 1))).hom
      ((finiteModelDualInputIso M s).inv.hom x))) = φ (f.f1 x)
  have hx := congrArg (fun g => g.hom x) (finiteModelCochainMap_input_coordinates M N f s)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] using congrArg φ hx

theorem finiteModelDualMap_target_coordinates :
    (finiteModelShiftedDualTargetIso N s).inv ≫
      (dualCxMap (N := s) (finiteModelCochainMap M N f)).f s ≫
        (finiteModelShiftedDualTargetIso M s).hom = ModuleCat.ofHom f.f0.dualMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  change φ ((finiteModelDualOutputIso N s).hom.hom
    (((finiteModelCochainMap M N f).f (s - s)).hom
      ((finiteModelDualOutputIso M s).inv.hom x))) = φ (f.f0 x)
  have hx := congrArg (fun g => g.hom x) (finiteModelCochainMap_output_coordinates M N f s)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] using congrArg φ hx

theorem finiteModelReversedMap_source_coordinates :
    (finiteModelOrdinaryReversedSourceIso N s).inv ≫
      (HomologicalComplex.extendMap (twoTermCochainMap (dualHom f))
        (ComplexShape.embeddingUpIntGE (s - 1))).f (s - 1) ≫
      (finiteModelOrdinaryReversedSourceIso M s).hom = ModuleCat.ofHom f.f1.dualMap := by
  rw [HomologicalComplex.extendMap_f _ _
    (show (ComplexShape.embeddingUpIntGE (s - 1)).f 0 = s - 1 by simp)]
  simp only [finiteModelOrdinaryReversedSourceIso, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem finiteModelReversedMap_target_coordinates :
    (finiteModelOrdinaryReversedTargetIso N s).inv ≫
      (HomologicalComplex.extendMap (twoTermCochainMap (dualHom f))
        (ComplexShape.embeddingUpIntGE (s - 1))).f s ≫
      (finiteModelOrdinaryReversedTargetIso M s).hom = ModuleCat.ofHom f.f0.dualMap := by
  rw [HomologicalComplex.extendMap_f _ _
    (show (ComplexShape.embeddingUpIntGE (s - 1)).f 1 = s by change s - 1 + (1 : ℤ) = s; omega)]
  simp only [finiteModelOrdinaryReversedTargetIso, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem finiteModelShiftedDualTwoTermIso_hom_source :
    (finiteModelShiftedDualTwoTermIso M s).hom.f (s - 1) =
      (finiteModelShiftedDualSourceIso M s).hom ≫
        (finiteModelOrdinaryReversedSourceIso M s).inv := by
  simp only [finiteModelShiftedDualTwoTermIso, twoTermComplexIsoOfCoordinates,
    HomologicalComplex.Hom.isoOfComponents_hom_f, twoTermCoordinateIso, dif_pos,
    Iso.trans_hom, Iso.symm_hom]

theorem finiteModelShiftedDualTwoTermIso_hom_target :
    (finiteModelShiftedDualTwoTermIso M s).hom.f s =
      (finiteModelShiftedDualTargetIso M s).hom ≫
        (finiteModelOrdinaryReversedTargetIso M s).inv := by
  simp only [finiteModelShiftedDualTwoTermIso, twoTermComplexIsoOfCoordinates,
    HomologicalComplex.Hom.isoOfComponents_hom_f, twoTermCoordinateIso,
    dif_neg (show s ≠ s - 1 by omega), dif_pos, Iso.trans_hom, Iso.symm_hom]

/-- Literal shifted-dual coordinates commute with every actual model map. -/
theorem finiteModelShiftedDualTwoTermIso_naturality :
    dualCxMap (N := s) (finiteModelCochainMap M N f) ≫
      (finiteModelShiftedDualTwoTermIso M s).hom =
    (finiteModelShiftedDualTwoTermIso N s).hom ≫
      HomologicalComplex.extendMap (twoTermCochainMap (dualHom f))
        (ComplexShape.embeddingUpIntGE (s - 1)) := by
  apply HomologicalComplex.hom_ext
  intro k
  by_cases h0 : k = s - 1
  · subst k
    apply (cancel_epi (finiteModelShiftedDualSourceIso N s).inv).1
    apply (cancel_mono (finiteModelOrdinaryReversedSourceIso M s).hom).1
    simp only [HomologicalComplex.comp_f, finiteModelShiftedDualTwoTermIso_hom_source,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (finiteModelDualMap_source_coordinates M N f s).trans
      (finiteModelReversedMap_source_coordinates M N f s).symm
  · by_cases h1 : k = s
    · subst k
      apply (cancel_epi (finiteModelShiftedDualTargetIso N s).inv).1
      apply (cancel_mono (finiteModelOrdinaryReversedTargetIso M s).hom).1
      simp only [HomologicalComplex.comp_f, finiteModelShiftedDualTwoTermIso_hom_target,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact (finiteModelDualMap_target_coordinates M N f s).trans
        (finiteModelReversedMap_target_coordinates M N f s).symm
    · exact (finiteModelOrdinaryDual_isZero N s k h0 h1).eq_of_src _ _

theorem finiteModelShiftedDualTwoTermIsoAt_naturality (c : ℤ) (hc : s - 1 = c) :
    dualCxMap (N := s) (finiteModelCochainMap M N f) ≫
      (finiteModelShiftedDualTwoTermIsoAt M s c hc).hom =
    (finiteModelShiftedDualTwoTermIsoAt N s c hc).hom ≫
      HomologicalComplex.extendMap (twoTermCochainMap (dualHom f))
        (ComplexShape.embeddingUpIntGE c) := by
  subst c
  exact finiteModelShiftedDualTwoTermIso_naturality M N f s

end ArithCoh.SerreLambda

