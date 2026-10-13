module

public import RequestProject.Mumford.OriginalS6ChartGaugeNativePullback
public import RequestProject.Mumford.OriginalS6MiddleGaugeSquaredTensorSheaf
public import RequestProject.Mumford.OriginalS6CurveOmegaSquaredTensorRefinement
public import RequestProject.Mumford.OriginalS6HeightOneMultiplicationNaturality
public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges

/-!
# G1.9 — original Cartier SAME-COVER omega² middle gauge = canonical S6 atlas arrow

The original Mumford/S6 omega² atlas is NOT an independent line.
It is defined by the SAME original omega sheaf and its true
sheafified tensor square:
  originalOmegaSquaredRestrictedChartIso(C,E,a)
    := E^*(sheafTensorIso(lineFrameIso(a)^-1 twice);
             chartTensorIso(g_a*g_a)) ;
        pullbackChartIso(E.ι,g_a*g_a).

The previous two native modules prove:
* on the original curve, the true squared frame gauge u_i²
  is exactly the intrinsic sheafTensor/chartTensor comparison
  between the B and A frame presentations;
* on the original Cartier divisor E, the native
  `pullbackChartIso` is natural for EVERY genuine chart gauge,
  in particular the ORIGINAL omega squared gauge u_i².

We now combine these REAL sheaf equalities to prove that the
original Cartier omega² canonical atlas-change sheaf map
swap(a)→a is EXACTLY the same pulled-back u_i² gauge map.
This preserves the true tensor-square source and original
S6 orientation, not merely a product cocycle or Picard class.

A second theorem evaluates the resulting sheaf map on ACTUAL
Cartier global sections and compares with the existing
`originalOmegaSquaredS6FrameChange`. Their coefficients
are equal because
  E.ι^#(u_i²) = (E.ι^#u_i)²,
and both maps are defined on the SAME compatible sections.
The actual B_v-localized source maps therefore agree as well.

The original Cartier omega middle gauge was independently
compared in `OriginalS6MiddleOmegaCanonicalGauge`.
Once the two middle arrows are available, the existing
H5 middle and H9 outer TRUE positive norm naturality
squares can be composed in the original a→mixed→swap(mixed)→b
direction. Fixed original S6 reference lattice descent is
a separate subsequent G1.9/G1.10 obligation.

SOURCE-ONLY CANDIDATE; NO Lean/Lake/CI or axiom audit.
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

/-- The same TRUE original omega gauge squared on the fixed
original curve cover a.U, never an independent omega² unit. -/
private noncomputable def originalSquaredMiddleGauge (i : a.ι) :
    Γ(C.X, a.U i) :=
  (frameGauge a.U a.A a.B i)^2

/-- The ORIGINAL omega² Cartier middle gauge sheaf is exactly
the canonical original squared S6 sheaf atlas change,
with the true sheafTensorIso and chartTensorIso included. -/
theorem originalOmegaSquaredMiddleGauge_eq_atlasSheaf :
    pulledOriginalChartGaugeSheafHom E.ι
      (productChartCocycle
        (lineFrameCocycle a.U a.B)
        (lineFrameCocycle a.U a.B))
      (productChartCocycle
        (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.A))
      (originalSquaredMiddleGauge C E a)
      (frameGauge_square_cocycle a.U a.A a.B) =
    (originalOmegaSquaredAtlasSheafChange C E
      (swapOriginalOmegaFrames C a) a).hom := by
  let gB := productChartCocycle
    (lineFrameCocycle a.U a.B) (lineFrameCocycle a.U a.B)
  let gA := productChartCocycle
    (lineFrameCocycle a.U a.A) (lineFrameCocycle a.U a.A)
  let ψB := pullbackChartIso E.ι gB a.cover
  let ψA := pullbackChartIso E.ι gA a.cover
  let qB := originalCurveOmegaSquaredChartIso C
    (swapOriginalOmegaFrames C a)
  let qA := originalCurveOmegaSquaredChartIso C a
  let gaugeX := originalFrameSquareGaugeSheafHom a.U a.A a.B
  let gaugeE := pulledOriginalChartGaugeSheafHom E.ι
    gB gA (originalSquaredMiddleGauge C E a)
    (frameGauge_square_cocycle a.U a.A a.B)
  have hCurve :
      qB.inv ≫ qA.hom = gaugeX := by
    have h := originalFrameSquareGauge_eq_intrinsic
      a.U a.A a.B a.cover
    change qB.hom ≫ gaugeX = qA.hom at h
    calc
      qB.inv ≫ qA.hom = qB.inv ≫ (qB.hom ≫ gaugeX) := by
        rw [h]
      _ = gaugeX := by simp [Category.assoc]
  have hNative :
      ψB.hom ≫ gaugeE =
      (Scheme.Modules.pullback E.ι).map gaugeX ≫ ψA.hom :=
    pullbackChartIso_gauge_natural E.ι gB gA
      (originalSquaredMiddleGauge C E a)
      (frameGauge_square_cocycle a.U a.A a.B) a.cover
  have hOriginal :
      (originalOmegaSquaredAtlasSheafChange C E
        (swapOriginalOmegaFrames C a) a).hom =
      ψB.inv ≫ ((Scheme.Modules.pullback E.ι).map
        (qB.inv ≫ qA.hom) ≫ ψA.hom) := by
    unfold originalOmegaSquaredAtlasSheafChange
      originalOmegaSquaredRestrictedChartIso
    simp [Category.assoc, Functor.map_comp]
  calc
    gaugeE = ψB.inv ≫ (ψB.hom ≫ gaugeE) := by
      simp [Category.assoc]
    _ = ψB.inv ≫
        ((Scheme.Modules.pullback E.ι).map gaugeX ≫ ψA.hom) := by
      rw [hNative]
    _ = (originalOmegaSquaredAtlasSheafChange C E
          (swapOriginalOmegaFrames C a) a).hom := by
      rw [hOriginal, hCurve]

/-- The original pulled-back u² frame gauge, evaluated on
the REAL E-chart global compatible sections, is LITERALLY
the previously constructed true squared gauge equivalence.
The equality uses map_pow on the actual original scheme
structure sheaf map, not a determinant coordinate. -/
theorem originalOmegaSquaredMiddlePulledGauge_global
    (s : RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E
          (swapOriginalOmegaFrames C a))
        (originalOmegaSquaredCocycle C E
          (swapOriginalOmegaFrames C a)), ⊤)) :
    (pulledOriginalChartGaugeSheafHom E.ι
      (productChartCocycle (lineFrameCocycle a.U a.B)
        (lineFrameCocycle a.U a.B))
      (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.A))
      (originalSquaredMiddleGauge C E a)
      (frameGauge_square_cocycle a.U a.A a.B)).app ⊤ s =
        originalOmegaSquaredS6FrameChange C E a s := by
  apply ChartSec.ext'
  intro i
  change
    resO inf_le_right
      (E.ι.app (a.U i) ((frameGauge a.U a.A a.B i)^2)) *
        s.1 i =
    resO inf_le_right
      ((pullbackFrameGauge E.ι a.U a.A a.B i)^2) *
        s.1 i
  rw [map_pow]
  rfl

/-- **Original S6 middle omega² B-linear arrow identification.**
The norm's ACTUAL original squared frame-change equivalence
is the SAME map as the canonical intrinsic squared sheaf
atlas-change, preserving the exact original coefficient u². -/
theorem originalOmegaSquaredMiddleFrameChange_eq_atlasSections :
    originalOmegaSquaredS6FrameChange C E a =
      originalOmegaSquaredAtlasSectionChange C E
        (swapOriginalOmegaFrames C a) a := by
  apply LinearEquiv.ext
  intro s
  have h := congrArg
    (fun φ : chartModule (originalDivisorOpens C E
        (swapOriginalOmegaFrames C a))
        (originalOmegaSquaredCocycle C E
          (swapOriginalOmegaFrames C a)) ⟶
      chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a) =>
          φ.app ⊤ s)
    (originalOmegaSquaredMiddleGauge_eq_atlasSheaf C E a)
  change
    (pulledOriginalChartGaugeSheafHom E.ι
      (productChartCocycle (lineFrameCocycle a.U a.B)
        (lineFrameCocycle a.U a.B))
      (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.A))
      (originalSquaredMiddleGauge C E a)
      (frameGauge_square_cocycle a.U a.A a.B)).app ⊤ s =
    originalOmegaSquaredAtlasSectionChange C E
      (swapOriginalOmegaFrames C a) a s at h
  exact (originalOmegaSquaredMiddlePulledGauge_global C E a s).symm.trans h

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The ACTUAL original B_v-square frame change agrees
with the SAME canonical S6 squared atlas change under
true scalar base change, with the positive determinant
dual-map orientation unchanged. -/
theorem originalOmegaSquaredHeightOneMiddleFrameChange_eq_atlas :
    originalOmegaSquaredHeightOneFrameChange C E a v =
    originalOmegaSquaredHeightOneAtlasChange C E
      (swapOriginalOmegaFrames C a) a v := by
  unfold originalOmegaSquaredHeightOneFrameChange
    originalOmegaSquaredHeightOneAtlasChange
  rw [originalOmegaSquaredMiddleFrameChange_eq_atlasSections C E a]

end ArithCoh.Mumford.OriginalS6Divisor
