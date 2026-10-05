module

public import RequestProject.SerreLambda.FiniteModelShiftedDualNaturality

/-! Literal degree-zero and degree-one extraction of an actual shifted-dual
finite trace. The original extension and dual coordinate isomorphisms are
retained, and the map into the shifted dual is arbitrary. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex
open ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {Q0 Q1 : Type} [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {δ : C0 →ₗ[R] C1} {dQ : Q0 →ₗ[R] Q1}
  (M : FiniteProjectiveModel R δ)

private theorem p1FiniteTraceExtraction_sourceIso :
    (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom.f 0 ≫
      ((twoTermCochain (DRR.dualD M.d)).extendXIso
        (ComplexShape.embeddingUpIntGE 0) (i := 0) rfl).hom =
      (finiteModelShiftedDualSourceIso M 1).hom := by
  change (finiteModelShiftedDualTwoTermIso M 1).hom.f (1 - 1) ≫
    (finiteModelOrdinaryReversedSourceIso M 1).hom = _
  rw [finiteModelShiftedDualTwoTermIso_hom_source M 1]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem p1FiniteTraceExtraction_targetIso :
    (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom.f 1 ≫
      ((twoTermCochain (DRR.dualD M.d)).extendXIso
        (ComplexShape.embeddingUpIntGE 0) (i := 1) rfl).hom =
      (finiteModelShiftedDualTargetIso M 1).hom := by
  change (finiteModelShiftedDualTwoTermIso M 1).hom.f 1 ≫
    (finiteModelOrdinaryReversedTargetIso M 1).hom = _
  rw [finiteModelShiftedDualTwoTermIso_hom_target M 1]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The extracted degree-zero functional is the original degree-zero trace
applied to the original degree-one model coordinate, with coefficient +1. -/
theorem p1FiniteTraceExtraction_zero
    (f : (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE 0) ⟶
      dualCx (finiteProjectiveModelComplex M) 1)
    (y : Q0) (x : M.P1) :
    ((twoTermHomOfCochainMap (twoTermMapOfExtension 0
      (f ≫ (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom))).f0 y :
        Module.Dual R M.P1) x =
    ((f.f 0).hom
      (((twoTermCochain dQ).extendXIso
        (ComplexShape.embeddingUpIntGE 0) (i := 0) rfl).inv.hom y))
      ((finiteModelDualInputIso M 1).inv.hom x) := by
  exact congrArg
    (fun g : (dualCx (finiteProjectiveModelComplex M) 1).X 0 ⟶
        ModuleCat.of R (Module.Dual R M.P1) =>
      (g.hom ((f.f 0).hom
        (((twoTermCochain dQ).extendXIso
          (ComplexShape.embeddingUpIntGE 0) (i := 0) rfl).inv.hom y))) x)
    (p1FiniteTraceExtraction_sourceIso M)

/-- Degree one reads the original degree-zero model coordinate through the
same accepted shifted-dual comparison, without adding a scalar or sign. -/
theorem p1FiniteTraceExtraction_one
    (f : (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE 0) ⟶
      dualCx (finiteProjectiveModelComplex M) 1)
    (y : Q1) (x : M.P0) :
    ((twoTermHomOfCochainMap (twoTermMapOfExtension 0
      (f ≫ (finiteModelShiftedDualTwoTermIsoAt M 1 0 (by decide)).hom))).f1 y :
        Module.Dual R M.P0) x =
    ((f.f 1).hom
      (((twoTermCochain dQ).extendXIso
        (ComplexShape.embeddingUpIntGE 0) (i := 1) rfl).inv.hom y))
      ((finiteModelDualOutputIso M 1).inv.hom x) := by
  exact congrArg
    (fun g : (dualCx (finiteProjectiveModelComplex M) 1).X 1 ⟶
        ModuleCat.of R (Module.Dual R M.P0) =>
      (g.hom ((f.f 1).hom
        (((twoTermCochain dQ).extendXIso
          (ComplexShape.embeddingUpIntGE 0) (i := 1) rfl).inv.hom y))) x)
    (p1FiniteTraceExtraction_targetIso M)

end ArithCoh.SerreLambda
