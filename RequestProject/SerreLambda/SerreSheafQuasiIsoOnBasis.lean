module

public import RequestProject.SerreLambda.S3BSerreCechQuasiIso
public import RequestProject.SerreLambda.S3BDualSheafExactness

/-! The small sheaf-detection step needed for the actual common dual roof.
Evaluation need not preserve sheaf homology: the evaluated mapping cone is
exact on a genuine open basis, and its actual kernel lifts glue to sheaf
exactness. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

local instance (V : X.Opens) : Functor.Additive (C := X.Modules)
    (SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)) where
  map_add := rfl
local instance (V : X.Opens) :
    (SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- Actual basiswise quasi-isomorphisms detect the original sheaf chain map.
Only local section comparisons are inputs, never the desired geometric roof
or determinant square. -/
theorem serreSheafMap_quasiIso_of_evaluation_on_basis
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    {J J' : CochainComplex X.Modules ℤ} (f : J ⟶ J')
    (hf : ∀ V ∈ B, QuasiIso
      (((SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f)) : QuasiIso f := by
  apply (serreMappingCone_acyclic_iff_quasiIso f).1
  intro q
  apply moduleSheaf_exact_of_evaluation_exact_on_basis hB
  intro V hV
  change (((SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone f)).ExactAt q
  exact serreMappedCone_acyclic_of_quasiIso
    (SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)) f (hf V hV) q

end ArithCoh.SerreLambda
