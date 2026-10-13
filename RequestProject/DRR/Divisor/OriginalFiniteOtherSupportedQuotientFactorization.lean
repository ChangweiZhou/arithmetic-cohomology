module

public import RequestProject.DRR.Divisor.OriginalFiniteSupportedQuotientFactorization

/-!
# R25: the opposite original finite E-support quotient also factors via Q_EF

The E-then-F tower's original F-supported outer quotient was shown to
factor, on actual integral finite-model H0, through the SAME original
total supported quotient Q_{E,F}(N).

For the opposite F-then-E tower, the final original supported quotient
is Q_E(N), not Q_F(N). Round 20 ALREADY constructed the map

  Q_{E,F}(N) -> Q_E(N)

using the original geometric cokernel-swap and the original E-divisor
restriction; its unchanged S6 cochain map is
`originalDoubleQuotientCechToFirst`, with the original ambient
factorization established as a named theorem.

We now transport THAT actual map to the genuine concentrated H0
finite quotient models and prove its original S6 augmentation square
in BOTH degrees. The finite F-then-E tower gets its original final
E-supported quotient projection from exactly the existing
`ExtensionModel.finiteProjection`.

The resulting two finite quotient projections into Q_E(N)
agree UP TO AN INTEGRAL CHAIN HOMOTOPY after original
quotient-to-ambient inclusion, and agree STRICTLY on actual
finite-model H0 because that inclusion is injective.

Together with `OriginalTwoOrderFiniteQuotientSquare`, both
original finite insertion orders now have concrete
SOURCE-KERNEL and OUTER-QUOTIENT comparison homotopies
with a COMMON original total quotient H0, retaining full
nonacyclic ambient H1 in their source finite models.

This still does NOT produce the full graded integral determinant
permutation: its quotient-factor exchange and comparison to
published two-stage maps require an actual compatible
finite-projective FILTERED determinant square. No Lean compilation,
axiom printing or CI was performed.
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

/-- Actual ORIGINAL total Q_EF -> E-support H0 map,
as a chain map of the genuine concentrated quotient
complexes, not a new cohomological comparison scalar. -/
def originalTotalToFirstConcentratedH0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C (restrictQuot E.ι N))) where
  f0 := (originalDoubleQuotientCechToFirst C E F N hN).H0map
  f1 := 0
  comm := by
    ext x
    rfl

/-- The opposite original total-to-E supported restriction
commutes STRICTLY with the actual quotient-cycle-to-S6
maps. This is the same original geometric supported sheaf
quotient, not a second independent total quotient model. -/
theorem originalTotalToFirstConcentratedH0_augmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C (restrictQuot E.ι N))).comp
      (originalTotalToFirstConcentratedH0 C E F N hN) =
    (originalDoubleQuotientCechToFirst C E F N hN).comp
      (ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

/-- The F-then-E genuine staged finite projective tower
has the original final E-supported quotient projection. -/
def originalOtherTwoStageFiniteOuterQuotientProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  originalTwoStageFiniteOuterQuotientProjection C F E N hN

/-- The OPPOSITE original finite tower's E-supported
projection factors through the SAME literal Q_EF
total-supported quotient after the exact original
S6 quotient inclusions, up to an integral chain homotopy. -/
theorem originalOtherTwoStageFiniteOuterViaTotal_augmentationHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      ((ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C (restrictQuot E.ι N))).comp
        ((originalTotalToFirstConcentratedH0 C E F N hN).comp
          (originalFiniteTotalQuotientProjection C E F N hN
            (originalTwoStageAmbientFiniteModel C F E N hN))))
      ((ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C (restrictQuot E.ι N))).comp
        (originalOtherTwoStageFiniteOuterQuotientProjection C E F N hN)) := by
  let T := originalTwoStageAmbientFiniteModel C F E N hN
  let a := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C (restrictQuot E.ι N))
  let b := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))
  let g := originalDoubleQuotientCechToFirst C E F N hN
  let p := originalDoubleQuotientCechProjection C E F N
  let q := originalFiniteTotalQuotientProjection C E F N hN T
  let first := originalTotalToFirstConcentratedH0 C E F N hN
  let outer := originalOtherTwoStageFiniteOuterQuotientProjection C E F N hN
  have hfirst := originalTotalToFirstConcentratedH0_augmentation C E F N hN
  have hgeom := originalDoubleQuotientCechToFirst_factorization C E F N hN
  have houter :=
    originalTwoStageFiniteOuterQuotientProjection_augmentation C F E N hN
  have H := (originalFiniteTotalQuotientProjection_augmentationHomotopy
    C E F N hN T).compLeft g
  change TwoTermHomotopy (g.comp (b.comp q))
    (g.comp (p.comp T.toC)) at H
  have hleft : a.comp (first.comp q) = g.comp (b.comp q) := by
    calc
      _ = (a.comp first).comp q := rfl
      _ = (g.comp b).comp q := by rw [hfirst]
      _ = g.comp (b.comp q) := rfl
  have hright : g.comp (p.comp T.toC) = a.comp outer := by
    calc
      _ = (g.comp p).comp T.toC := rfl
      _ = (ExtensionModel.ambientProjection
            (curveInsertionExact C E N hN)).comp T.toC := by rw [hgeom]
      _ = a.comp outer := houter.symm
  rw [← hleft, hright] at H
  exact H

/-- The original F-then-E quotient filtration square
COMMUTES STRICTLY ON ACTUAL INTEGRAL H0:
the last E-supported quotient of the finite tower is
the original H0 image of the SAME total Q_EF quotient. -/
theorem originalOtherTwoStageFiniteOuterViaTotal_H0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTotalToFirstConcentratedH0 C E F N hN).H0map ∘ₗ
      (originalFiniteTotalQuotientProjection C E F N hN
        (originalTwoStageAmbientFiniteModel C F E N hN)).H0map =
      (originalOtherTwoStageFiniteOuterQuotientProjection
        C E F N hN).H0map := by
  let a := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C (restrictQuot E.ι N))
  have hinj : Function.Injective a.H0map := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val hxy
  have H := H0map_eq_of_homotopy
    (originalOtherTwoStageFiniteOuterViaTotal_augmentationHomotopy
      C E F N hN)
  rw [TwoTermHom.H0map_comp, TwoTermHom.H0map_comp,
    TwoTermHom.H0map_comp] at H
  apply LinearMap.ext
  intro x
  apply hinj
  exact LinearMap.congr_fun H x

end ArithCoh.DRR.Divisor
