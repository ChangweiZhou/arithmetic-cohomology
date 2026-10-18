module

public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteKernelComparison
public import RequestProject.DRR.Divisor.OriginalDoubleKernelExchange
public import RequestProject.SerreLambda.IntegralModelDeterminant

/-!
# Compare E/F and F/E ACTUAL finite towers relative to original double kernel

There are now true finite-projective original S6 towers:
  M_EF(kernel) -> T_EF(ambient N), and
  M_FE(kernel) -> T_FE(ambient N),
with finite injections augmented to the ORIGINAL two-stage
Cartier sheaf inclusion maps. The two kernel models themselves
were compared over the genuine original double-twist sheaf swap,
not identified by an arbitrary scalar.

The existing `projectiveModel_comparison` produces a true
two-term map between the TWO independently constructed finite
ambient models T_EF and T_FE. It has an original augmentation
homotopy over the unchanged ambient Cech complex of N.

Combining:
  - staged finite source augmentations in BOTH orders;
  - the lifted projective source-model map over
    `doubleTwistDownCommutes`;
  - the ORIGINAL proved `originalDoubleKernelS6Cech_exchange`;
  - the original ambient `projectiveModel_comparison_spec`,

we prove the fundamental KERNEL-SQUARE compatibility as an
ACTUAL integral chain homotopy:

  cmp(T_EF,T_FE) ∘ (M_EF -> T_EF)
       ≃
  (M_FE -> T_FE) ∘ cmp(M_EF,M_FE).

We do NOT force strict equality between chosen integral model
maps: a HOMOTOPY is the mathematically correct invariant for
the chosen independent projective resolutions, and the existing
S4/S6 determinant functor is known to be homotopy invariant.

This is the first nontrivial finite-projective TWO-ORDER
strictification boundary. The full graded 3x3 determinant
permutation and identification with both published
`arithmeticTwoStageInsertion` maps remain open, not inferred
from the kernel-square alone.

Lean source candidate; NO compilation / transitive axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Comparison of the TWO genuine staged finite-projective
models of the same original S6 ambient complex of N. -/
def originalTwoOrderAmbientFiniteComparison
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C F E N hN).d :=
  projectiveModel_comparison
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTwoStageAmbientFiniteModel C F E N hN)

/-- The two-order finite ambient comparison is a true quasi-iso,
including integral torsion in the original H1 of N. -/
theorem originalTwoOrderAmbientFiniteComparison_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso (originalTwoOrderAmbientFiniteComparison C E F N hN) :=
  projectiveModel_comparison_isQuasiIso
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTwoStageAmbientFiniteModel C F E N hN)

/-- A REAL 2-term integral homotopy of the two finite Cartier-order
kernel injection routes, over the ACTUAL lift of the original
double-kernel sheaf swap. None of the constituent original
middle/kernel H1 cohomology is assumed zero. -/
theorem originalTwoOrderFiniteKernelSquareHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Nonempty (TwoTermHomotopy
      ((originalTwoOrderAmbientFiniteComparison C E F N hN).comp
        (originalTwoStageFiniteCompositeInjection C E F N hN))
      ((originalTwoStageFiniteCompositeInjection C F E N hN).comp
        (originalTwoOrderKernelFiniteComparison C E F N hN))) := by
  let KEF := originalTwoStageKernelFiniteModel C E F N hN
  let KFE := originalTwoStageKernelFiniteModel C F E N hN
  let TEF := originalTwoStageAmbientFiniteModel C E F N hN
  let TFE := originalTwoStageAmbientFiniteModel C F E N hN
  let i := originalTwoStageFiniteCompositeInjection C E F N hN
  let j := originalTwoStageFiniteCompositeInjection C F E N hN
  let u := originalTwoOrderAmbientFiniteComparison C E F N hN
  let v := originalTwoOrderKernelFiniteComparison C E F N hN
  let ξ := originalTwoOrderKernelS6Map C E F N hN
  let fEF := originalOrderedCechInjection C E F N
  let fFE := originalOrderedCechInjection C F E N
  have hEF := originalTwoStageFiniteCompositeAugmentation C E F N hN
  have hFE := originalTwoStageFiniteCompositeAugmentation C F E N hN
  have hSwap := originalDoubleKernelS6Cech_exchange C E F N hN
  have H1 : TwoTermHomotopy (TFE.toC.comp (u.comp i))
      (fEF.comp KEF.toC) := by
    have H := (projectiveModel_comparison_spec TEF TFE).some.compRight i
    change TwoTermHomotopy ((TFE.toC.comp u).comp i)
      (TEF.toC.comp i) at H
    rw [hEF] at H
    exact H
  have H2 : TwoTermHomotopy (TFE.toC.comp (j.comp v))
      (fEF.comp KEF.toC) := by
    have H := (originalTwoOrderKernelFiniteComparison_homotopy
      C E F N hN).compLeft fFE
    have ha : TFE.toC.comp (j.comp v) =
        fFE.comp (KFE.toC.comp v) := by
      calc
        _ = (TFE.toC.comp j).comp v := rfl
        _ = (fFE.comp KFE.toC).comp v := by rw [hFE]
        _ = fFE.comp (KFE.toC.comp v) := rfl
    have hb : fFE.comp (ξ.comp KEF.toC) = fEF.comp KEF.toC := by
      calc
        _ = (fFE.comp ξ).comp KEF.toC := rfl
        _ = fEF.comp KEF.toC := by
          rw [hSwap]
          rfl
    change TwoTermHomotopy
      (fFE.comp (KFE.toC.comp v))
      (fFE.comp (ξ.comp KEF.toC)) at H
    rw [ha, ← hb]
    exact H
  exact homotopy_of_comp_homotopy TFE.quasiIso
    (u.comp i) (j.comp v) (H1.trans H2.symm)

/-- The genuine determinant-line comparison between the TWO staged
finite projective original S6 models of N, normalized by the
project's existing cone/graded S4-S6 transport, not a new scalar. -/
def originalTwoOrderAmbientFiniteDeterminant
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    LambdaLine
      (integralDeterminantData (𝓞 K) K
        (originalTwoStageAmbientFiniteModel C E F N hN).P0).lattice
      (integralDeterminantData (𝓞 K) K
        (originalTwoStageAmbientFiniteModel C E F N hN).P1).lattice
    ≃ₗ[𝓞 K]
    LambdaLine
      (integralDeterminantData (𝓞 K) K
        (originalTwoStageAmbientFiniteModel C F E N hN).P0).lattice
      (integralDeterminantData (𝓞 K) K
        (originalTwoStageAmbientFiniteModel C F E N hN).P1).lattice :=
  modelDeterminantComparison
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTwoStageAmbientFiniteModel C F E N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P1)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C F E N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C F E N hN).P1)

end ArithCoh.DRR.Divisor
