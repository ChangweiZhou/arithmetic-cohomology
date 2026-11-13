module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldActualAffineLineSections
public import Mathlib.AlgebraicGeometry.Properties


/-! A genuine nonzero section on a nonempty affine chart, derived from the
actual line-sheaf sections and their proved invertibility. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.Calculus

/-- No affine section is supplied as a premise. The actual section module of
an invertible sheaf is faithful, and the nonempty scheme has a nonzero ring. -/
theorem originalAffine_lineSheaf_exists_nonzero_section
    {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] [Nonempty X]
    (L : X.Modules) (hL : LocallyRankOne L) :
    ∃ s : Γ(L, ⊤), s ≠ 0 := by
  classical
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  haveI : Nontrivial Γ(X, ⊤) := inferInstance
  haveI : Module.Invertible Γ(X, ⊤) Γ(L, ⊤) :=
    originalAffine_lineSheafSections_invertible L hL
  by_contra h
  have hz : ∀ s : Γ(L, ⊤), s = 0 := by
    intro s
    by_contra hs
    exact h ⟨s, hs⟩
  have h01 : (0 : Γ(X, ⊤)) = 1 :=
    eq_of_smul_eq_smul fun s : Γ(L, ⊤) => by simp only [hz s, smul_zero]
  exact zero_ne_one h01

end ArithCoh.Faltings.Calculus
