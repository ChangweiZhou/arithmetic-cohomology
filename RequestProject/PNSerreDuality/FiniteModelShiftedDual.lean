module

public import RequestProject.PNSerreDuality.FiniteProjectiveModelComplexCore
public import RequestProject.PNSerreDuality.GradedComplex
public import RequestProject.DRR.ReversedDualCore

/-! The actual shifted full dual of a finite model has its two terms in degrees
s-1 and s. Under the canonical term coordinates its differential is the
existing negative transpose `DRR.dualD`. -/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex ArithCoh.SerreLambda

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ) (s : ℤ)

def finiteModelDualInputIso :
    (finiteProjectiveModelComplex M).X (s - (s - 1)) ≅ ModuleCat.of R M.P1 :=
  (twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat
    (i := 1) (by change (1 : ℤ) = s - (s - 1); omega)

def finiteModelDualOutputIso :
    (finiteProjectiveModelComplex M).X (s - s) ≅ ModuleCat.of R M.P0 :=
  (twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat
    (i := 0) (by change (0 : ℤ) = s - s; omega)

def finiteModelShiftedDualSourceIso :
    (dualCx (finiteProjectiveModelComplex M) s).X (s - 1) ≅
      ModuleCat.of R (Module.Dual R M.P1) :=
  (finiteModelDualInputIso M s).toLinearEquiv.dualMap.symm.toModuleIso

def finiteModelShiftedDualTargetIso :
    (dualCx (finiteProjectiveModelComplex M) s).X s ≅
      ModuleCat.of R (Module.Dual R M.P0) :=
  (finiteModelDualOutputIso M s).toLinearEquiv.dualMap.symm.toModuleIso

lemma finiteModelOriginalDifferential_coordinates :
    (finiteModelDualOutputIso M s).inv ≫
      (finiteProjectiveModelComplex M).d (s - s) (s - (s - 1)) ≫
        (finiteModelDualInputIso M s).hom = ModuleCat.ofHom M.d := by
  change ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat
      (i := 0) (by change (0 : ℤ) = s - s; omega)).inv ≫
    ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat).d (s - s) (s - (s - 1)) ≫
      ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat
        (i := 1) (by change (1 : ℤ) = s - (s - 1); omega)).hom = _
  rw [HomologicalComplex.extend_d_eq (twoTermCochain M.d) ComplexShape.embeddingUpNat
    (i := 0) (j := 1) (by change (0 : ℤ) = s - s; omega)
    (by change (1 : ℤ) = s - (s - 1); omega)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    twoTermCochain_d_zero]

/-- The actual differential in degrees s-1 → s is precisely negative transpose,
including the integral sign, before any determinant-class calculation. -/
theorem finiteModelShiftedDual_d_eq_dualD :
    (finiteModelShiftedDualSourceIso M s).inv ≫
      (dualCx (finiteProjectiveModelComplex M) s).d (s - 1) s ≫
        (finiteModelShiftedDualTargetIso M s).hom = ModuleCat.ofHom (DRR.dualD M.d) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  change ((s - (s - 1)).negOnePow : ℤ) •
    φ ((finiteModelDualInputIso M s).hom.hom
      (((finiteProjectiveModelComplex M).d (s - s) (s - (s - 1))).hom
        ((finiteModelDualOutputIso M s).inv.hom x))) = -(φ (M.d x))
  have hx := congrArg (fun g => g.hom x) (finiteModelOriginalDifferential_coordinates M s)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hx
  rw [hx, show s - (s - 1) = 1 by omega]
  simp

end ArithCoh.PNSerre

