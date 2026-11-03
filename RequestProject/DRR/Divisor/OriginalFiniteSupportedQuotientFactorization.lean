module

public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteQuotientSquare
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCech
public import RequestProject.DRR.Divisor.CurveInsertionSequence

/-!
# R25: the genuine outer finite-flat quotient factors through the SAME total quotient

The R24 staged original E/F finite projective insertion model T has
its ORIGINAL second-stage finite quotient projection to the
genuine F-supported quotient H0(Q_F(N)). A separate direct original
double-kernel extension now supplies the finite projection
T -> H0(Q_{E,F}(N)) with a genuine original S6 augmentation
homotopy (OriginalFiniteTotalQuotientProjection).

The original geometric F-support restriction is known to factor
through the total quotient in the unchanged S6 complex:

  N -> Q_{E,F}(N) -> Q_F(N).

We construct the EXACT corresponding finite H0 map
H0(Q_{E,F}(N)) -> H0(Q_F(N)) as a chain map between the
original two concentrated S6 quotient models. The square
with the REAL original S6 quotient-to-ambient augmentations
commutes on BOTH degrees by the existing H0-map definition.

Combining the actual finite total quotient augmentation homotopy
with the original geometric F-restriction factorization and
`ExtensionModel.augmentation_projection` for the REAL second
F-insertion gives an integral two-term chain homotopy between
the TWO finite projections after quotient-to-ambient inclusion.

Since that inclusion is injective on H0 (a literal inclusion of
kernel sections, not a surjectivity hypothesis), the actual
H0 quotient-projection square commutes STRICTLY on the full
original integral kernel modules. No ambient N H1 is assumed zero.

This is the QUOTIENT FILTRATION arm missing from the R24
kernel-square proof. The corresponding opposite-order E arm,
the finite filtered 3x3 determinant maps and the remaining
graded/Koszul quotient-factor permutation still require work.
No Lean compilation or axiom audit was run.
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

/-- Actual original H0 of the geometric total-support-to-F
restriction, as a strict map of the two *concentrated*
S6 quotient complexes. The map is induced by the genuine
`originalDoubleQuotientCechToLast` morphism. -/
def originalTotalToLastConcentratedH0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    TwoTermHom
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C (restrictQuot F.ι N))) where
  f0 := (originalDoubleQuotientCechToLast C E F N).H0map
  f1 := 0
  comm := by
    ext x
    rfl

/-- Both concentrated H0 complexes embed in the ORIGINAL S6
complexes. The total-to-F quotient map commutes STRICTLY
with those inclusions, rather than only up to cohomology. -/
theorem originalTotalToLastConcentratedH0_augmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    (ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C (restrictQuot F.ι N))).comp
        (originalTotalToLastConcentratedH0 C E F N) =
      (originalDoubleQuotientCechToLast C E F N).comp
        (ExtensionModel.quotientToAmbient
          (dC := commonCechTruncation C
            (originalDoubleSupportedQuotient C E F N))) := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

/-- The original second-stage finite F-support quotient projection
from the ACTUAL E-then-F finite insertion tower, with the
true extension block in its source. -/
def originalTwoStageFiniteOuterQuotientProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C (restrictQuot F.ι N))) := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  exact ExtensionModel.finiteProjection
    (curveInsertionExact C F N hN)
    (originalTwoStageIntermediateFiniteModel C E F N hN)

/-- The true finite F-support quotient projection augments to
the ORIGINAL F-divisor restriction on the S6 ambient complex.
No independent cohomology-map normalization. -/
theorem originalTwoStageFiniteOuterQuotientProjection_augmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C (restrictQuot F.ι N))).comp
        (originalTwoStageFiniteOuterQuotientProjection C E F N hN) =
      (ExtensionModel.ambientProjection
        (curveInsertionExact C F N hN)).comp
        (originalTwoStageAmbientFiniteModel C E F N hN).toC := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  exact ExtensionModel.augmentation_projection
    (curveInsertionExact C F N hN)
    (originalTwoStageIntermediateFiniteModel C E F N hN)

/-- ACTUAL finite quotient filtration coherence, after the
genuine original F-supported quotient-to-ambient inclusion.
The stagewise projection and the total-then-F projection
are homotopic, with NO H1(N) vanishing or arbitrary
Čech finite-projectivity hypothesis. -/
theorem originalTwoStageFiniteOuterViaTotal_augmentationHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      ((ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C (restrictQuot F.ι N))).comp
        ((originalTotalToLastConcentratedH0 C E F N).comp
          (originalFiniteTotalQuotientProjection C E F N hN
            (originalTwoStageAmbientFiniteModel C E F N hN))))
      ((ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C (restrictQuot F.ι N))).comp
        (originalTwoStageFiniteOuterQuotientProjection C E F N hN)) := by
  let T := originalTwoStageAmbientFiniteModel C E F N hN
  let a := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C (restrictQuot F.ι N))
  let b := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))
  let g := originalDoubleQuotientCechToLast C E F N
  let p := originalDoubleQuotientCechProjection C E F N
  let q := originalFiniteTotalQuotientProjection C E F N hN T
  let last := originalTotalToLastConcentratedH0 C E F N
  let outer := originalTwoStageFiniteOuterQuotientProjection C E F N hN
  have hlast := originalTotalToLastConcentratedH0_augmentation C E F N
  have hgeom := originalDoubleQuotientCechToLast_factorization C E F N hN
  have houter :=
    originalTwoStageFiniteOuterQuotientProjection_augmentation C E F N hN
  have H := (originalFiniteTotalQuotientProjection_augmentationHomotopy
    C E F N hN T).compLeft g
  change TwoTermHomotopy (g.comp (b.comp q))
      (g.comp (p.comp T.toC)) at H
  have hleft : a.comp (last.comp q) = g.comp (b.comp q) := by
    calc
      _ = (a.comp last).comp q := rfl
      _ = (g.comp b).comp q := by rw [hlast]
      _ = g.comp (b.comp q) := rfl
  have hright : g.comp (p.comp T.toC) = a.comp outer := by
    calc
      _ = (g.comp p).comp T.toC := rfl
      _ = (ExtensionModel.ambientProjection
            (curveInsertionExact C F N hN)).comp T.toC := by rw [hgeom]
      _ = a.comp outer := houter.symm
  rw [← hleft, hright] at H
  exact H

/-- The SAME original total-versus-outer F-support quotient
factorization now commutes STRICTLY on integral finite-model
H0, by injectivity of the original concentrated quotient
H0 inclusion. This is stronger than equality of rank or
agreement only after base change to K. -/
theorem originalTwoStageFiniteOuterViaTotal_H0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTotalToLastConcentratedH0 C E F N).H0map ∘ₗ
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C E F N hN)).H0map =
    (originalTwoStageFiniteOuterQuotientProjection C E F N hN).H0map := by
  let a := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C (restrictQuot F.ι N))
  have hinj : Function.Injective a.H0map := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val hxy
  have H := H0map_eq_of_homotopy
    (originalTwoStageFiniteOuterViaTotal_augmentationHomotopy
      C E F N hN)
  rw [TwoTermHom.H0map_comp, TwoTermHom.H0map_comp,
    TwoTermHom.H0map_comp] at H
  apply LinearMap.ext
  intro x
  apply hinj
  exact LinearMap.congr_fun H x

end ArithCoh.DRR.Divisor
