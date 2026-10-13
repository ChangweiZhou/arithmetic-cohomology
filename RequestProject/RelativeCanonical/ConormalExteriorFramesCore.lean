module
public import RequestProject.RelativeCanonical.RankFrameTransitionsCore
public import RequestProject.RelativeCanonical.ExteriorFrameTransition

/-! The determinant cocycle is the actual change of top-exterior coordinates
on sections of the conormal sheaf, rather than a rank-only construction. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

def sectionFrameBasis (i : ι) (W : X.Opens) (h : W ≤ U i) :
    Module.Basis (Fin n) Γ(X,W) Γ(F,W) := Module.Basis.ofEquivFun ((A i).e W h)

theorem frameTransitionMatrix_eq_basisMatrix (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    frameTransitionMatrix U A i j W hi hj =
      (sectionFrameBasis U A i W hi).toMatrix (sectionFrameBasis U A j W hj) := by
  ext a b
  simp [frameTransitionMatrix_apply, Module.Basis.toMatrix_apply, sectionFrameBasis,
    Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply]

/-- The genuine exterior determinant transforms by the proved sheaf-frame cocycle. -/
theorem conormalExteriorFrame_transition (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (v : ⋀[Γ(X,W)]^n Γ(F,W)) :
    determinantFrame (sectionFrameBasis U A i W hi) v =
      (frameTransitionMatrix U A i j W hi hj).det *
        determinantFrame (sectionFrameBasis U A j W hj) v := by
  rw [frameTransitionMatrix_eq_basisMatrix]
  exact determinantFrame_change_basis _ _ v
end ArithCoh.RelativeCanonical
