module

public import RequestProject.SerreLambda.S3BSerreAffineHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The one-way homology comparison needed to pass the actual affine Ext
square to the original homology sheaves. Only preservation of kernels is
used. No assertion that arbitrary section evaluation preserves cokernels or
homology is made. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace ArithCoh.SerreLambda
variable {A D : Type*} [Category* A] [Abelian A] [Category* D] [Abelian D]
  (E : A ⥤ D) [E.Additive] [PreservesFiniteLimits E]
  (S : ShortComplex A)

/-- The actual kernel comparison between evaluated cycles and the
sections of the original cycle object. -/
def serreEvaluationCyclesIso : (S.map E).cycles ≅ E.obj S.cycles :=
  (S.map E).cyclesIsKernel.conePointUniqueUpToIso
    (KernelFork.mapIsLimit (KernelFork.ofι S.iCycles S.iCycles_g) S.cyclesIsKernel E)

@[reassoc]
theorem serreEvaluationCyclesIso_hom_i :
    (serreEvaluationCyclesIso E S).hom ≫ E.map S.iCycles = (S.map E).iCycles :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

@[reassoc]
theorem serreEvaluationCyclesIso_toCycles :
    (S.map E).toCycles ≫ (serreEvaluationCyclesIso E S).hom = E.map S.toCycles := by
  apply (cancel_mono (E.map S.iCycles)).1
  rw [Category.assoc, serreEvaluationCyclesIso_hom_i, ShortComplex.toCycles_i,
    ← E.map_comp, ShortComplex.toCycles_i]
  rfl

/-- Actual homology of the evaluated complex maps canonically to evaluated
homology, by descending the original projection through the actual cokernel. -/
def serreEvaluationHomologyComparison : (S.map E).homology ⟶ E.obj S.homology :=
  (S.map E).descHomology
    ((serreEvaluationCyclesIso E S).hom ≫ E.map S.homologyπ) (by
      rw [← Category.assoc, serreEvaluationCyclesIso_toCycles,
        ← E.map_comp, ShortComplex.toCycles_comp_homologyπ, E.map_zero])

@[reassoc]
theorem serreEvaluationHomologyComparison_projection :
    (S.map E).homologyπ ≫ serreEvaluationHomologyComparison E S =
      (serreEvaluationCyclesIso E S).hom ≫ E.map S.homologyπ :=
  ShortComplex.π_descHomology _ _ _

variable {S} {T : ShortComplex A} (φ : S ⟶ T)

/-- The original kernel comparison is natural for the actual chain map. -/
@[reassoc]
theorem serreEvaluationCyclesIso_naturality :
    ShortComplex.cyclesMap (E.mapShortComplex.map φ) ≫ (serreEvaluationCyclesIso E T).hom =
      (serreEvaluationCyclesIso E S).hom ≫ E.map (ShortComplex.cyclesMap φ) := by
  apply (cancel_mono (E.map T.iCycles)).1
  simp only [Category.assoc, serreEvaluationCyclesIso_hom_i, ShortComplex.cyclesMap_i]
  rw [← E.map_comp, ShortComplex.cyclesMap_i, E.map_comp,
    ← Category.assoc, serreEvaluationCyclesIso_hom_i]
  exact ShortComplex.cyclesMap_i (E.mapShortComplex.map φ)

/-- Naturality of the one-way comparison transfers equality of the actual
affine Hom-row classes to equality of sections of the original sheaf homology. -/
theorem serreEvaluationHomologyComparison_naturality :
    ShortComplex.homologyMap (E.mapShortComplex.map φ) ≫ serreEvaluationHomologyComparison E T =
      serreEvaluationHomologyComparison E S ≫ E.map (ShortComplex.homologyMap φ) := by
  apply (cancel_epi (S.map E).homologyπ).1
  rw [← Category.assoc, ShortComplex.homologyπ_naturality, Category.assoc]
  change ShortComplex.cyclesMap (E.mapShortComplex.map φ) ≫
      (T.map E).homologyπ ≫ serreEvaluationHomologyComparison E T =
    (S.map E).homologyπ ≫ serreEvaluationHomologyComparison E S ≫
      E.map (ShortComplex.homologyMap φ)
  rw [serreEvaluationHomologyComparison_projection E T,
    serreEvaluationHomologyComparison_projection_assoc E S,
    serreEvaluationCyclesIso_naturality_assoc E φ,
    ← E.map_comp, ← ShortComplex.homologyπ_naturality, E.map_comp]

end ArithCoh.SerreLambda
