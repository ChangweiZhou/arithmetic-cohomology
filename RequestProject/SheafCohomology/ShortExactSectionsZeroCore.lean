module

public import RequestProject.Curves.ModuleAbSheaf
public import RequestProject.SheafCohomology.CechCriterionCore

/-! Original affine injective-quotient and dimension-shift declarations on literal sheaf sections and cohomology groups.
Verification status is recorded by source-bound receipts under verification/.
Positive Cech comparison and finite-model determinant claims are outside this source cut. -/

@[expose] public section
noncomputable section
universe u v w

namespace ArithCoh.SheafCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Abelian Limits

variable {X : Scheme.{u}}
variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}

lemma sections_g_f {W : X.Opens} (x : S.X₁.val.obj (op W)) :
    S.g.val.app (op W) (S.f.val.app (op W) x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Sheaf.comp_val, S.zero]
  rfl

end ArithCoh.SheafCoh
