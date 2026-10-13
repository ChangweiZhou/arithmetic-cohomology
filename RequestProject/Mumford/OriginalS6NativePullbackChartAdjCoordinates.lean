module

public import RequestProject.Mumford.OriginalS6ChartPullbackRefinementNaturality
public import RequestProject.DRR.Divisor.PullbackChart
public import RequestProject.TwistGeneration.ChartMapGluing

/-!
# G1.9 — the NATIVE pullbackChartAdj is the ACTUAL f^# chart-coordinate map

The preceding source modules proved that the REAL original
scheme structure-sheaf homomorphism
  (f^#s)_i := f.app(W ∩ U_i)(s_i)
preserves the original chart cocycle and commutes with REAL
chart refinements on all opens W.

But the canonical original Cartier sheaf atlas comparison
passes through `pullbackChartIso`, constructed in the
PRE-EXISTING project by the genuine module-sheaf pullback
adjunction. We must therefore prove this actual adjunction
map has exactly those same chart coordinates, rather than
postulate an abstract naturality square.

This file proves the concrete equation

  (pullbackChartAdj f g hU).app W s =
     chartPullbackCoordinates f U g W s

for EVERY genuine chart section s and EVERY open W.

Proof mechanism, all native and checkable:
* `pullbackChartAdj` is constructed as `chartMap`
  with the ACTUAL pulled-back `chartUnitFrame`;
* `chartMapSection_restrict` computes its restriction
  on the i-th old chart as the i-th input coefficient
  acting on the restriction of that frame;
* the target's exact `chartSections_chartUnitFrame`
  normalizes the frame coordinate to one;
* the structure-sheaf pushforward action is literally
  `f.app(W∩U_i)`, hence the resulting i-th target
  coordinate is `f.app(W∩U_i)(s_i)`, with coefficient one.

This is the genuine adjunction attachment needed by
the G1.9 original Cartier norm branch. It involves no
Picard class or arbitrary norm comparison.

Once the theorem is applied on both sides of the
`chartPullbackCoordinates_refinement` identity, it gives
an actual diagram for the original `pullbackChartAdj`;
via the native pullback-pushforward adjunction this
transposes to the remaining `pullbackChartIso`
naturality square. The transposition and original
Cartier application still have to be checked separately.

Source-only candidate; no Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {ι : Type} (U : ι → X.Opens) (g : ChartCocycle U)
  (hU : (⨆ i, U i) = ⊤)

/-- The existing NATIVE `pullbackChartAdj` and the independently
constructed REAL `f^#` chart-coordinate tuple agree at
EVERY original chart index.

The proof uses exactly the original pulled-back chart frame,
not an arbitrary unit basis of a generic coefficient module. -/
theorem pullbackChartAdj_coordinate
    (W : X.Opens) (s : ChartSec U g W) (i : ι) :
    ((pullbackChartAdj f g hU).app W s).1 i =
      f.app (W ⊓ U i) (s.1 i) := by
  let Q := chartModule (fun j => f ⁻¹ᵁ U j) (pullbackCocycle f g)
  let P := (Scheme.Modules.pushforward f).obj Q
  let t : ∀ j, Γ(P, U j) :=
    fun j => chartUnitFrame (pullbackCocycle f g) j
  have h := chartMapSection_restrict U g P hU t
    (pushforwardFrame_compat f g) W s i
  change
    chartRes (f.preimage_mono (inf_le_left : W ⊓ U i ≤ W))
      ((pullbackChartAdj f g hU).app W s) =
    (f.app (W ⊓ U i) (s.1 i)) •
      chartRes (f.preimage_mono (inf_le_right : W ⊓ U i ≤ U i))
        (chartUnitFrame (pullbackCocycle f g) i) at h
  have hc := congrArg
    (chartSections (pullbackCocycle f g) i
      (f.preimage_mono (inf_le_right : W ⊓ U i ≤ U i))) h
  rw [map_smul,
    chartSections_chartUnitFrame (pullbackCocycle f g) i] at hc
  simp only [chartSections_apply, chartRes_apply,
    resO_resO, resO_refl, smul_eq_mul, mul_one] at hc
  exact hc

/-- The genuine original module-sheaf pullback adjunct is
EXACTLY the independently derived coordinatewise f^# map
on all opens W, as an equality of ACTUAL chart sections.

This is the missing geometric attachment of f.app to the
native original pullback adjunction. -/
theorem pullbackChartAdj_eq_chartPullbackCoordinates
    (W : X.Opens) (s : ChartSec U g W) :
    (pullbackChartAdj f g hU).app W s =
      chartPullbackCoordinates f U g W s := by
  apply ChartSec.ext'
  intro i
  exact pullbackChartAdj_coordinate f U g hU W s i

end ArithCoh.Mumford.OriginalS6Divisor
