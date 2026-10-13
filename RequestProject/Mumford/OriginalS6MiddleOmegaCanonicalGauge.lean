module

public import RequestProject.Mumford.OriginalS6MiddleGaugeNativePullback
public import RequestProject.Mumford.OriginalS6CartierSheafRefinementFactor
public import RequestProject.Mumford.OriginalS6HeightOneMultiplicationNaturality

/-!
# G1.9 — SAME-COVER original Cartier omega canonical atlas arrow = TRUE gauge

The outstanding G1.9 middle a→swap(a) comparison is not
just multiplication on a chart or an identity of Picard classes.
The original Cartier norm work builds a REAL B-linear gauge
`originalOmegaS6FrameChange` from the two true frames A,B,
while the original S6 atlas-change map comes from
`originalOmegaRestrictedChartIso` and its intrinsic sheaf
comparison.

The previously authored module
`OriginalS6MiddleGaugeNativePullback` proves that the
NATIVE original `pullbackChartIso` intertwines the genuine
original curve gauge with its actual pulled-back gauge on E.
This file specializes that precise sheaf square to the
original Cartier immersion E.ι of the actual arithmetic curve
and compares with the ORIGINAL originalOmegaAtlasSheafChange.

Conclusions, at source level:
 (1) The real pulled-back omega sheaf frame-gauge morphism
     is EXACTLY the canonical original Cartier
     `originalOmegaAtlasSheafChange(swap(a),a).hom`.
 (2) Applying real Γ(E,top) and original O_K restriction of
     scalars makes the actual B-linear
     `originalOmegaS6FrameChange` literally identical to
     the original `originalOmegaAtlasSectionChange`.
 (3) By native linear base change, the equality also holds
     on the SAME real local finite flat divisor algebra B_v,
     as `originalOmegaHeightOneFrameChange` =
     `originalOmegaHeightOneAtlasChange(swap(a),a,v)`.

This is the MIDDLE omega arrow, including its ACTUAL
direction swap(a)→a. The 3-arrow factorization
a→mixed→swap(mixed)→b uses its INVERSE, so the orientation
must not be silently reversed. The squared omega² middle
arrow still needs the separate sheafified tensor-square
gauge naturality, not just the squared cocycle equation.

No generic Mumford section, norm-line equivalence or
unproved determinant comparison is a hypothesis.
Uncompiled source candidates; NO Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- EXACT original Cartier SHEAF middle arrow:
the intrinsic omega atlas comparison from the original B
frame to the original A frame is the already constructed
genuine pulled-back geometric frame-gauge map, with the
actual coefficient f^# u_i. -/
theorem originalOmegaMiddleGauge_eq_atlasSheaf :
    originalPulledFrameGaugeSheafHom E.ι a.U a.A a.B =
      (originalOmegaAtlasSheafChange C E
        (swapOriginalOmegaFrames C a) a).hom := by
  let gA := lineFrameCocycle a.U a.A
  let gB := lineFrameCocycle a.U a.B
  let ψA := pullbackChartIso E.ι gA a.cover
  let ψB := pullbackChartIso E.ι gB a.cover
  let rhoX := originalFrameChartGaugeSheafHom a.U a.A a.B
  let rhoE := originalPulledFrameGaugeSheafHom E.ι a.U a.A a.B
  have hGeom :
      (originalCurveOmegaChangeIso C
        (swapOriginalOmegaFrames C a) a).hom = rhoX := by
    exact (originalFrameChartGaugeSheafHom_eq_intrinsic
      a.U a.A a.B a.cover).symm
  have hNative :
      ψB.hom ≫ rhoE =
        (Scheme.Modules.pullback E.ι).map rhoX ≫ ψA.hom :=
    originalPullbackChartIso_frameGauge_natural E.ι
      a.U a.A a.B a.cover
  have hOriginal :=
    originalOmegaAtlasSheafChange_eq_pulledbackCurve C E
      (swapOriginalOmegaFrames C a) a
  calc
    rhoE = ψB.inv ≫ (ψB.hom ≫ rhoE) := by
      simp [Category.assoc]
    _ = ψB.inv ≫
          ((Scheme.Modules.pullback E.ι).map rhoX ≫ ψA.hom) := by
      rw [hNative]
    _ = (originalOmegaAtlasSheafChange C E
        (swapOriginalOmegaFrames C a) a).hom := by
      rw [hOriginal]
      rw [hGeom]
      rfl

/-- The ORIGINAL Cartier B-linear same-cover omega
frame-change used by the NATIVE finite norm comparison
is EXACTLY the canonical S6 atlas-section equivalence.
The statement identifies maps, not their rank/class. -/
theorem originalOmegaMiddleFrameChange_eq_atlasSections :
    originalOmegaS6FrameChange C E a =
      originalOmegaAtlasSectionChange C E
        (swapOriginalOmegaFrames C a) a := by
  apply LinearEquiv.ext
  intro s
  have h := congrArg
    (fun φ : chartModule (originalDivisorOpens C E
        (swapOriginalOmegaFrames C a))
        (originalOmegaCocycle C E
          (swapOriginalOmegaFrames C a)) ⟶
      chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a) =>
          φ.app ⊤ s)
    (originalOmegaMiddleGauge_eq_atlasSheaf C E a)
  change
    originalOmegaS6FrameChange C E a s =
      originalOmegaAtlasSectionChange C E
        (swapOriginalOmegaFrames C a) a s
  exact h

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The actual original omega B_v-frame change equals the SAME
canonical original S6 Cartier atlas-change map after genuine
scalar extension to the original height-one finite algebra. -/
theorem originalOmegaHeightOneMiddleFrameChange_eq_atlas :
    originalOmegaHeightOneFrameChange C E a v =
    originalOmegaHeightOneAtlasChange C E
      (swapOriginalOmegaFrames C a) a v := by
  unfold originalOmegaHeightOneFrameChange
    originalOmegaHeightOneAtlasChange
  rw [originalOmegaMiddleFrameChange_eq_atlasSections C E a]

end ArithCoh.Mumford.OriginalS6Divisor
