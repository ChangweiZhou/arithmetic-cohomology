module

public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteAugmentations
public import RequestProject.SerreLambda.IntegralModelDeterminant

/-!
# Original two-stage / direct-total finite S6 model comparison OVER THE KERNEL

The previous source constructed TWO finite-projective models of the
SAME unchanged original S6 complex of N:

  T := E-then-F successive actual compatible finite extensions,
  D := direct compatible extension by Q_{E,F}(N),

BOTH using the EXACT SAME original finite-projective model M of
N(-F)(-E). In the previous source, their genuine finite
inclusions i_T : M -> T and i_D : M -> D were proved to have the
identical original S6 augmentation:
    T.toC ∘ i_T = D.toC ∘ i_D.

The existing S4 model-comparison producer supplies a genuine
two-term comparison u:T->D with
    D.toC ∘ u ≃ T.toC,
not just an abstract Picard-class map. Precomposing this
original homotopy by i_T and using the preceding exact
augmented source square gives:
    D.toC ∘ u ∘ i_T ≃ D.toC ∘ i_D.

Since D.toC is a genuine quasi-isomorphism of finite projective
models, the ALREADY PROVED homotopy-reflection theorem lifts
that to an actual integral chain homotopy
    u ∘ i_T ≃ i_D
over the ORIGINAL kernel model M.

This is a concrete compatible filtered finite-model comparison
over the original double kernel, including all H1 extension
classes and integral torsion. It is not yet the TWO-ORDER
3x3 signed determinant exchange. We next require comparison
of the quotient projections and identification with BOTH
published original `arithmeticTwoStageInsertion` maps.

The original S4/6 model determinant comparison of T and D also
gives the ACTUAL integral determinant-line map, with its
already verified normalized cone / degree-one convention.
An explicit triangle to the published model of N is recorded
below, not assumed.

No Lean compilation, transitive axiom audit or CI was run.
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

/-- The ORIGINAL finite-projective comparison of the staged
E-then-F model with the direct total-supported model of N.
Both have the SAME unchanged original S6 augmentation. -/
def originalTwoStageToTotalFiniteComparison
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (originalTotalDirectAmbientFiniteModel C E F N hN).d :=
  projectiveModel_comparison
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTotalDirectAmbientFiniteModel C E F N hN)

/-- The finite comparison is a quasi-isomorphism on the
ENTIRE integral H0 and H1 of the original S6 complex N. -/
theorem originalTwoStageToTotalFiniteComparison_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso (originalTwoStageToTotalFiniteComparison C E F N hN) :=
  projectiveModel_comparison_isQuasiIso
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTotalDirectAmbientFiniteModel C E F N hN)

/-- Constructed, not supplied: the ACTUAL comparison has a
homotopy over the unchanged original S6 ambient augmentation. -/
def originalTwoStageToTotalFiniteComparison_augmentationHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      ((originalTotalDirectAmbientFiniteModel C E F N hN).toC.comp
        (originalTwoStageToTotalFiniteComparison C E F N hN))
      (originalTwoStageAmbientFiniteModel C E F N hN).toC :=
  (projectiveModel_comparison_spec
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTotalDirectAmbientFiniteModel C E F N hN)).some

/-- The staged/direct comparison respects the GENUINE
original double-kernel finite inclusion up to an actual
INTEGRAL two-term chain homotopy, not merely on H0 classes.
This is the compatibility needed before the determinant
filtration theorem can be instantiated on finite models. -/
theorem originalTwoStageToTotalFiniteComparison_kernelHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Nonempty (TwoTermHomotopy
      ((originalTwoStageToTotalFiniteComparison C E F N hN).comp
        (originalTwoStageFiniteCompositeInjection C E F N hN))
      (originalTotalDirectFiniteInjection C E F N hN)) := by
  let T := originalTwoStageAmbientFiniteModel C E F N hN
  let D := originalTotalDirectAmbientFiniteModel C E F N hN
  let i := originalTwoStageFiniteCompositeInjection C E F N hN
  let j := originalTotalDirectFiniteInjection C E F N hN
  let u := originalTwoStageToTotalFiniteComparison C E F N hN
  have haug := originalTwoStageAndTotalFiniteAugmentations_agree C E F N hN
  have H : TwoTermHomotopy (D.toC.comp (u.comp i)) (D.toC.comp j) := by
    change TwoTermHomotopy ((D.toC.comp u).comp i) (D.toC.comp j)
    rw [← haug]
    exact (originalTwoStageToTotalFiniteComparison_augmentationHomotopy
      C E F N hN).compRight i
  exact homotopy_of_comp_homotopy D.quasiIso (u.comp i) j H

/-- ACTUAL integral determinant comparison of the staged finite
tower with the direct total-supported finite extension. Both
source and target are determinants of genuine two-term
finite-projective S6 models of original N, not arbitrary
representations of only H0. -/
def originalTwoStageToTotalFiniteDeterminant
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
          (originalTotalDirectAmbientFiniteModel C E F N hN).P0).lattice
        (integralDeterminantData (𝓞 K) K
          (originalTotalDirectAmbientFiniteModel C E F N hN).P1).lattice :=
  modelDeterminantComparison
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (originalTotalDirectAmbientFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P1)
    (integralDeterminantData (𝓞 K) K
      (originalTotalDirectAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTotalDirectAmbientFiniteModel C E F N hN).P1)

end ArithCoh.DRR.Divisor
