module

public import RequestProject.DRR.Divisor.InsertionKernel
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.Algebra.Category.Grp.Limits

/-! The original sheaf-kernel inclusion is an isomorphism on sections wherever
the target has only its zero section. Evaluation preserves the actual kernel;
no replacement kernel or supplied local isomorphism is used. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ArithCoh.Archimedean.ComplexPointInsertion.KernelSections

universe u

theorem kernel_inclusion_app_isIso {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (U : X.Opens) [Subsingleton Γ(N, U)] :
    IsIso ((kernel.ι f).app U) := by
  let G : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ (evaluation X.Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)
  letI : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesLimit (parallelPair f 0) (Scheme.Modules.toPresheaf X) := inferInstance
  letI : HasLimitsOfShape WalkingParallelPair AddCommGrpCat.{u} := inferInstance
  letI : PreservesLimitsOfShape WalkingParallelPair
      ((evaluation X.Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)) :=
    evaluation_preservesLimitsOfShape (op U)
  letI : PreservesLimit (parallelPair f 0) G := by
    dsimp only [G]
    infer_instance
  have hz : G.map f = 0 := by
    change f.app U = 0
    ext x
    exact Subsingleton.elim _ _
  change IsIso (G.map (kernel.ι f))
  exact KernelFork.IsLimit.isIso_ι _ (isLimitOfHasKernelOfPreservesLimit G f) hz

end ArithCoh.Archimedean.ComplexPointInsertion.KernelSections
