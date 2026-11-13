module

public import RequestProject.SerreLambda.SerreEvaluationHomologyComparison
public import RequestProject.PNCohomology.PNMain

/-! The one-way evaluation comparison preserves the canonical homology
class of each actual outgoing-kernel section. This is the precise link from
the proved affine Ext square to the original sheaf homology square. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ArithCoh.SerreLambda
variable {A D : Type*} [Category* A] [Abelian A] [Category* D] [Abelian D]
  (E : A ⥤ D) [E.Additive] [PreservesFiniteLimits E]
  (K : CochainComplex A ℕ) (q : ℕ)
  {Z : A} (i : Z ⟶ K.X q) (hi : i ≫ K.d q (q + 1) = 0)

/-- The canonical original class map of a supplied actual closed morphism. -/
def serreCochainCycleProjection : Z ⟶ K.homology q :=
  K.liftCycles i (q + 1) (CochainComplex.next ℕ q) hi ≫ K.homologyπ q

/-- The actual evaluated closed morphism defines its canonical affine class. -/
def serreEvaluatedCochainCycleProjection :
    E.obj Z ⟶ ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology q :=
  serreCochainCycleProjection ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) q
    (E.map i) (by
      change E.map i ≫ E.map (K.d q (q + 1)) = 0
      rw [← E.map_comp, hi, E.map_zero])

/-- Evaluation of the original class and the original evaluated class agree
under the one-way comparison, with no cokernel-preservation assumption. -/
theorem serreEvaluationHomologyComparison_cycle :
    serreEvaluatedCochainCycleProjection E K q i hi ≫
      serreEvaluationHomologyComparison E (K.sc q) =
        E.map (serreCochainCycleProjection K q i hi) := by
  let J := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let cy := K.liftCycles i (q + 1) (CochainComplex.next ℕ q) hi
  let cyE := J.liftCycles (E.map i) (q + 1) (CochainComplex.next ℕ q)
    (by change E.map i ≫ E.map (K.d q (q + 1)) = 0
        rw [← E.map_comp, hi, E.map_zero])
  have hc : cyE ≫ (serreEvaluationCyclesIso E (K.sc q)).hom = E.map cy := by
    apply (cancel_mono (E.map (K.iCycles q))).1
    calc
      (cyE ≫ (serreEvaluationCyclesIso E (K.sc q)).hom) ≫ E.map (K.iCycles q) =
          cyE ≫ J.iCycles q := by
        rw [Category.assoc]
        exact congrArg (fun v => cyE ≫ v)
          (serreEvaluationCyclesIso_hom_i E (K.sc q))
      _ = E.map i := HomologicalComplex.liftCycles_i J (E.map i)
        (q + 1) (CochainComplex.next ℕ q) _
      _ = E.map cy ≫ E.map (K.iCycles q) := by
        rw [← E.map_comp]
        exact (E.congr_map (HomologicalComplex.liftCycles_i K i
          (q + 1) (CochainComplex.next ℕ q) hi)).symm

  change (cyE ≫ J.homologyπ q) ≫ serreEvaluationHomologyComparison E (K.sc q) =
    E.map (cy ≫ K.homologyπ q)
  calc
    (cyE ≫ J.homologyπ q) ≫ serreEvaluationHomologyComparison E (K.sc q) =
        cyE ≫ (serreEvaluationCyclesIso E (K.sc q)).hom ≫ E.map (K.homologyπ q) := by
      rw [Category.assoc]
      exact congrArg (fun v => cyE ≫ v)
        (serreEvaluationHomologyComparison_projection E (K.sc q))
    _ = E.map cy ≫ E.map (K.homologyπ q) := by rw [← Category.assoc, hc]
    _ = E.map (cy ≫ K.homologyπ q) := (E.map_comp _ _).symm

end ArithCoh.SerreLambda
