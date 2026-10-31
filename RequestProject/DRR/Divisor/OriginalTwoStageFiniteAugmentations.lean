module

public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteTower
public import RequestProject.DRR.Divisor.DoubleInsertionCechNaturality

/-!
# The genuine two-stage finite insertion tower augments to the ORIGINAL S6 maps

The original finite-projective tower
  M_A -> M_B -> M_C
was constructed by successive uses of
`ExtensionModel.middleModel`, which embeds the actual connecting
classes in the off-diagonal blocks, NOT by artificially splitting
the cohomology of N, N(-F) or the original double kernel.

The existing `ExtensionModel.augmentation_injection` identifies
each finite injection with the exact ORIGINAL geometric insertion
map under its S6 augmentation.

We prove TWO literal commuting chain-map squares, then the
combined source diagram:
  (M_C.toC) ∘ (finite F-inclusion) ∘ (finite E-inclusion)
    = (original geometric N(-F)(-E)->N S6 inclusion) ∘ M_A.toC.

Independently, the direct finite extension of the SAME kernel model
by Q_EF(N) is augmented to the SAME original S6 inclusion.
Consequently the staged and direct finite injections agree after
the ACTUAL geometric augmentations, with their original
degree-one module and all possible kernel/middle H1 intact.

This is a concrete original finite-projective source-side
strictification and the next step toward a compatible 3-by-3
graded determinant exchange. It does NOT yet identify the two
independently chosen original `arithmeticTwoStageInsertion`
maps nor impose a false degreewise finite projective structure
on raw Čech terms.

No Lean compilation, CI or transitive axiom audit executed.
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

/-- ACTUAL first integral finite-projective insertion E on N(-F),
with a degreewise finite row and nonzero extension block. -/
def originalTwoStageFiniteFirstInjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageIntermediateFiniteModel C E F N hN).d := by
  have hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI := curveInsertionQuotientH0_projective C E
    (twistDown F.ι N) hNF
  exact ExtensionModel.finiteInjection
    (curveInsertionExact C E (twistDown F.ι N) hNF)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- ACTUAL second integral finite-projective insertion F on N,
with source precisely the first compatible finite model. -/
def originalTwoStageFiniteSecondInjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageIntermediateFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C E F N hN).d := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  exact ExtensionModel.finiteInjection
    (curveInsertionExact C F N hN)
    (originalTwoStageIntermediateFiniteModel C E F N hN)

/-- Entire ACTUAL original finite two-stage inclusion M_A -> M_C,
not a disconnected model-to-cohomology comparison. -/
def originalTwoStageFiniteCompositeInjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C E F N hN).d :=
  (originalTwoStageFiniteSecondInjection C E F N hN).comp
    (originalTwoStageFiniteFirstInjection C E F N hN)

/-- ACTUAL finite direct insertion from the SAME kernel model,
now along original N(-F)(-E)->N->Q_EF(N). -/
def originalTotalDirectFiniteInjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTotalDirectAmbientFiniteModel C E F N hN).d := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  exact ExtensionModel.finiteInjection
    (originalDoubleKernelTotalS6Exact C E F N hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- The FIRST original finite insertion augmentation is exactly
the original E-Cartier sheaf inclusion on unchanged S6. -/
theorem originalTwoStageFiniteFirstAugmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageIntermediateFiniteModel C E F N hN).toC.comp
      (originalTwoStageFiniteFirstInjection C E F N hN) =
    (ExtensionModel.ambientInjection
      (curveInsertionExact C E (twistDown F.ι N)
        (locallyRankOne_twistDown F.ι N F.cartier hN))).comp
      (originalTwoStageKernelFiniteModel C E F N hN).toC := by
  have hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI := curveInsertionQuotientH0_projective C E
    (twistDown F.ι N) hNF
  exact ExtensionModel.augmentation_injection
    (curveInsertionExact C E (twistDown F.ι N) hNF)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- The SECOND finite insertion augmentation is exactly the
original F-Cartier inclusion on the same original S6 model. -/
theorem originalTwoStageFiniteSecondAugmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageAmbientFiniteModel C E F N hN).toC.comp
      (originalTwoStageFiniteSecondInjection C E F N hN) =
    (ExtensionModel.ambientInjection
      (curveInsertionExact C F N hN)).comp
      (originalTwoStageIntermediateFiniteModel C E F N hN).toC := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  exact ExtensionModel.augmentation_injection
    (curveInsertionExact C F N hN)
    (originalTwoStageIntermediateFiniteModel C E F N hN)

/-- The combined two-stage finite-projective injection augments to
the ORIGINAL composite Cartier kernel map on actual S6 in BOTH degrees.
This retains the source kernel's full integral H1/torsion. -/
theorem originalTwoStageFiniteCompositeAugmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageAmbientFiniteModel C E F N hN).toC.comp
      (originalTwoStageFiniteCompositeInjection C E F N hN) =
    (originalOrderedCechInjection C E F N).comp
      (originalTwoStageKernelFiniteModel C E F N hN).toC := by
  let A := originalTwoStageKernelFiniteModel C E F N hN
  let B := originalTwoStageIntermediateFiniteModel C E F N hN
  let D := originalTwoStageAmbientFiniteModel C E F N hN
  let i := originalTwoStageFiniteFirstInjection C E F N hN
  let j := originalTwoStageFiniteSecondInjection C E F N hN
  have hE := originalTwoStageFiniteFirstAugmentation C E F N hN
  have hF := originalTwoStageFiniteSecondAugmentation C E F N hN
  change D.toC.comp (j.comp i) =
    (originalOrderedCechInjection C E F N).comp A.toC
  calc
    D.toC.comp (j.comp i) = (D.toC.comp j).comp i := rfl
    _ = ((ExtensionModel.ambientInjection
          (curveInsertionExact C F N hN)).comp B.toC).comp i := by
          rw [hF]
    _ = (ExtensionModel.ambientInjection
          (curveInsertionExact C F N hN)).comp (B.toC.comp i) := rfl
    _ = (ExtensionModel.ambientInjection
          (curveInsertionExact C F N hN)).comp
            ((ExtensionModel.ambientInjection
              (curveInsertionExact C E (twistDown F.ι N)
                (locallyRankOne_twistDown F.ι N F.cartier hN))).comp A.toC) := by
          rw [hE]
    _ = ((ExtensionModel.ambientInjection
          (curveInsertionExact C F N hN)).comp
          (ExtensionModel.ambientInjection
            (curveInsertionExact C E (twistDown F.ι N)
              (locallyRankOne_twistDown F.ι N F.cartier hN)))).comp A.toC := rfl
    _ = (originalOrderedCechInjection C E F N).comp A.toC := by
          rw [originalOrderedCechInjection_eq_twoStage C E F N hN]

/-- Direct total-quotient extension augments to EXACTLY the
original double-Cartier kernel inclusion. This is the same
geometric source as the staged tower, not a generic projective
row chosen up to Picard class. -/
theorem originalTotalDirectFiniteAugmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTotalDirectAmbientFiniteModel C E F N hN).toC.comp
      (originalTotalDirectFiniteInjection C E F N hN) =
    (originalOrderedCechInjection C E F N).comp
      (originalTwoStageKernelFiniteModel C E F N hN).toC := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  rw [← originalDoubleKernelTotalS6Exact_injection C E F N hN]
  exact ExtensionModel.augmentation_injection
    (originalDoubleKernelTotalS6Exact C E F N hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- The staged E/F finite projective tower and the direct
total-supported finite projective extension have IDENTICAL
augmented original kernel inclusion maps, including degree one.
This is the concrete original S6 source-side strictification. -/
theorem originalTwoStageAndTotalFiniteAugmentations_agree
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageAmbientFiniteModel C E F N hN).toC.comp
      (originalTwoStageFiniteCompositeInjection C E F N hN) =
    (originalTotalDirectAmbientFiniteModel C E F N hN).toC.comp
      (originalTotalDirectFiniteInjection C E F N hN) := by
  rw [originalTwoStageFiniteCompositeAugmentation C E F N hN,
    originalTotalDirectFiniteAugmentation C E F N hN]

end ArithCoh.DRR.Divisor
