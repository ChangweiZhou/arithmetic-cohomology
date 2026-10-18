module

public import RequestProject.Mumford.OriginalS6MiddleGaugeSheafMap
public import RequestProject.Mumford.OriginalS6MiddleGaugeNativePullback

/-!
# G1.9 — NATIVE chart pullback naturality under ANY actual gauge sheaf map

The original omega² middle arrow has the squared chart cocycle
and forced coefficients u_i². The earlier pullback/gauge
naturality proof was specialized to genuine omega frames
A_i,B_i. This module generalizes the actual calculation
to ANY original chart cocycles g,h and genuine gauge u,
so the SAME native `pullbackChartIso` lemma can be applied
to the original squared-gauge morphism.

Given an actual original chart cover U and gauge u_i
satisfying the literal transition equation
    h_ij * u_j|overlap = u_i|overlap * g_ij,
we construct the REAL pulled-back gauge f^#u_i by applying
the genuine scheme structure-sheaf maps f.app(U_i).
The original `app_resO` and map_mul prove its true
cocycle, without a supplied comparison line.

The resulting square is proved as an equality of ACTUAL
sheaf maps by checking the native `chartUnitFrame` at
every original cover element. Both pushforward adjoints
take the i-th original frame to
    f^#u_i · (pulled-back h-chart frame).
The genuine pullback/pushforward adjunction transports
this exact frame equality to

  pullbackChartIso(g) ; gauge_Y(f^#u)
        = f^*(gauge_X(u)) ; pullbackChartIso(h).

This generic theorem is NOT a formality derived from
cohomological determinant ideals; it is the missing native
geometric chart-sheaf naturality. It can be used directly
for g=omega_B², h=omega_A², u=frameGauge(A,B)²
on the actual original Cartier divisor E.

No Lean/Lake/CI/axiom audit. SOURCE CANDIDATE ONLY.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {ι : Type} {U : ι → X.Opens}
  (g h : ChartCocycle U)
  (u : ∀ i, Γ(X, U i))
  (hu : ∀ i j,
    h.transition i j * resO inf_le_right (u j) =
    resO inf_le_left (u i) * g.transition i j)

/-- True original structure-sheaf pullback of the
SAME gauge coefficients, with no chosen normalization. -/
noncomputable def pulledOriginalChartGauge (i : ι) :
    Γ(Y, f ⁻¹ᵁ U i) :=
  f.app (U i) (u i)

/-- Applying the original f.app to the actual gauge cocycle
gives the EXACT pulled-back gauge relation on Y. -/
theorem pulledOriginalChartGauge_cocycle (i j : ι) :
    (pullbackCocycle f h).transition i j *
      resO inf_le_right (pulledOriginalChartGauge f g h u hu j) =
    resO inf_le_left (pulledOriginalChartGauge f g h u hu i) *
      (pullbackCocycle f g).transition i j := by
  have hs := congrArg (f.app (U i ⊓ U j)) (hu i j)
  simpa only [pulledOriginalChartGauge,
    pullbackCocycle_transition, map_mul, app_resO] using hs

/-- Real ORIGINAL pulled-back gauge as a map between
the two genuine chart module SHEAVES on Y. -/
noncomputable def pulledOriginalChartGaugeSheafHom :
    chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g) ⟶
    chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f h) :=
  chartGaugeSheafHom (pullbackCocycle f g) (pullbackCocycle f h)
    (pulledOriginalChartGauge f g h u hu)
    (pulledOriginalChartGauge_cocycle f g h u hu)

/-- ACTUAL original pushforward-adjunction square from
the native `chartUnitFrame` values. Nothing here is
an equality only of global Cartier H0 modules. -/
theorem pullbackChartAdj_gauge_natural
    (hU : (⨆ i, U i) = ⊤) :
    pullbackChartAdj f g hU ≫
      (Scheme.Modules.pushforward f).map
        (pulledOriginalChartGaugeSheafHom f g h u hu) =
    (chartGaugeSheafHom g h u hu) ≫
      pullbackChartAdj f h hU := by
  let rhoX := chartGaugeSheafHom g h u hu
  let rhoY := pulledOriginalChartGaugeSheafHom f g h u hu
  apply chartModule_hom_ext g hU
  intro i
  have hg :
      (pullbackChartAdj f g hU).app (U i)
        (chartUnitFrame g i) =
      chartUnitFrame (pullbackCocycle f g) i :=
    chartMap_app_chartUnitFrame U g
      ((Scheme.Modules.pushforward f).obj
        (chartModule (fun j => f ⁻¹ᵁ U j)
          (pullbackCocycle f g)))
      hU (fun j => chartUnitFrame (pullbackCocycle f g) j)
      (pushforwardFrame_compat f g) i
  have hh :
      (pullbackChartAdj f h hU).app (U i)
        (chartUnitFrame h i) =
      chartUnitFrame (pullbackCocycle f h) i :=
    chartMap_app_chartUnitFrame U h
      ((Scheme.Modules.pushforward f).obj
        (chartModule (fun j => f ⁻¹ᵁ U j)
          (pullbackCocycle f h)))
      hU (fun j => chartUnitFrame (pullbackCocycle f h) j)
      (pushforwardFrame_compat f h) i
  have hx :
      rhoX.app (U i) (chartUnitFrame g i) =
        u i • chartUnitFrame h i :=
    chartGaugeSheafHom_chartUnitFrame g h u hu i
  have hy :
      rhoY.app (f ⁻¹ᵁ U i)
        (chartUnitFrame (pullbackCocycle f g) i) =
        pulledOriginalChartGauge f g h u hu i •
          chartUnitFrame (pullbackCocycle f h) i :=
    chartGaugeSheafHom_chartUnitFrame
      (pullbackCocycle f g) (pullbackCocycle f h)
      (pulledOriginalChartGauge f g h u hu)
      (pulledOriginalChartGauge_cocycle f g h u hu) i
  change
    rhoY.app (f ⁻¹ᵁ U i)
      ((pullbackChartAdj f g hU).app (U i)
        (chartUnitFrame g i)) =
    (pullbackChartAdj f h hU).app (U i)
      (rhoX.app (U i) (chartUnitFrame g i))
  rw [hg, hx, hy, Scheme.Modules.Hom.app_smul, hh]
  rfl

/-- Full SAME-COVER naturality of the ACTUAL NATIVE
pullbackChartIso under a genuine original gauge, obtained
from original adjunction frame data and no abstract
geometric line-class comparison. -/
theorem pullbackChartIso_gauge_natural
    (hU : (⨆ i, U i) = ⊤) :
    (pullbackChartIso f g hU).hom ≫
      pulledOriginalChartGaugeSheafHom f g h u hu =
    (Scheme.Modules.pullback f).map
      (chartGaugeSheafHom g h u hu) ≫
      (pullbackChartIso f h hU).hom := by
  let J := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (J.homEquiv _ _).injective
  change (J.homEquiv _ _)
      (pullbackChartHom f g hU ≫
        pulledOriginalChartGaugeSheafHom f g h u hu) =
    (J.homEquiv _ _)
      ((Scheme.Modules.pullback f).map
        (chartGaugeSheafHom g h u hu) ≫
          pullbackChartHom f h hU)
  rw [J.homEquiv_naturality_right,
      J.homEquiv_naturality_left]
  exact pullbackChartAdj_gauge_natural
    f g h u hu hU

end ArithCoh.Mumford.OriginalS6Divisor
