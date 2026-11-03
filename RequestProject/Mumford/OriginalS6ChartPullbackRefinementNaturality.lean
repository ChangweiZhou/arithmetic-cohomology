module

public import RequestProject.Mumford.OriginalS6ChartRefinementCocycle
public import RequestProject.Mumford.OriginalS6ChartRefinementSheafMap
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# G1.9 — f^# on genuine chart coordinates commutes with REAL refinement

The remaining original Cartier comparison involves the
`pullbackChartIso E.ι`, which is built from the actual
pullback adjunction and original chart frames. Before
identifying that sheafification map, we can prove its
underlying coordinate naturality WITHOUT a theorem premise.

Given ANY scheme morphism f:Y→X, genuine compatible chart
section s over an original open W, and the actual native
cocycle g, define its pulled-back tuple of coordinates by
the REAL structure-sheaf ring homomorphisms

    (f^# s)_i = f.app (W∩U_i) (s_i).

Its compatibility with the ACTUAL pulled-back chart
cocycle is proved from the original overlap equation,
the existing `DRR.Divisor.app_resO` and preservation
of multiplication by f.app.

For a true original cover refinement V_j≤U_(τj),
the central theorem derives the exact equality of
ACTUAL pulled-back compatible chart sections:

    refinement_Y(f^# s) = f^#(refinement_X(s)).

The equality is checked on EVERY j-th coordinate by
the ORIGINAL structure-sheaf naturality
`app_resO`. It holds on every original open W, before
any sheafification, determinant ideal, or Picard class.

This supplies the precise geometric COMPATIBILITY needed
for the `pullbackChartIso` naturality square. The final
sheaf-level endpoint must identify the native adjoint's
frame image `pullbackChartAdj` with this already-proved
coordinate f^# operation; then the square follows by
the genuine `chartModule_hom_ext` theorem, and the H7
outer multiplication squares can be attached to the
canonical original Cartier atlas changes.

No supplied norm-line map, Mumford isomorphism, or
scalar comparator. Uncompiled source candidate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

section ActualPulledBackCoordinates

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {ι : Type} (U : ι → X.Opens) (g : ChartCocycle U)

/-- The actual ORIGINAL structure-sheaf pullback of every
compatible chart-coordinate tuple, not an artificially
chosen isomorphism of chart line bundles. -/
noncomputable def chartPullbackCoordinates (W : X.Opens)
    (s : ChartSec U g W) :
    ChartSec (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f g)
      (f ⁻¹ᵁ W) :=
  ⟨fun i => f.app (W ⊓ U i) (s.1 i), by
    intro i j
    have hc := congrArg (f.app (W ⊓ (U i ⊓ U j)))
      (s.compat i j)
    simpa only [map_mul, app_resO, resO_resO,
      pullbackCocycle_transition] using hc⟩

/-- Every pulled-back section's i-th chart coordinate is
LITERALLY the scheme morphism's original ring map on that
component; no coordinate scalar or new section is supplied. -/
@[simp] theorem chartPullbackCoordinates_apply
    (W : X.Opens) (s : ChartSec U g W) (i : ι) :
    (chartPullbackCoordinates f U g W s).1 i =
      f.app (W ⊓ U i) (s.1 i) :=
  rfl

end ActualPulledBackCoordinates

section NaturalUnderRefinement

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))
  (g : ChartCocycle U) (g' : ChartCocycle V)
  (h : ChartCocycleRefines U V τ hτ g g')

/-- **G1.9 original scheme-level coordinate square.**
Pulling a genuine compatible original chart section s back
along f and THEN refining the cover equals refining on X
and THEN pulling back the resulting section.

No `pullbackChartIso`, frame gauge, norm map, or
Picard class equality is assumed. The proof is precisely
the native `app_resO` for original structure-sheaf maps. -/
theorem chartPullbackCoordinates_refinement
    (W : X.Opens) (s : ChartSec U g W) :
    chartRefinementAt
        (fun i => f ⁻¹ᵁ U i) (fun j => f ⁻¹ᵁ V j)
        τ (fun j => f.preimage_mono (hτ j))
        (pullbackCocycle f g) (pullbackCocycle f g')
        (pullbackCocycle_refines_original f U V τ hτ g g' h)
        (f ⁻¹ᵁ W) (chartPullbackCoordinates f U g W s) =
      chartPullbackCoordinates f V g' W
        (chartRefinementAt U V τ hτ g g' h W s) := by
  apply ChartSec.ext'
  intro j
  change
    resO (f.preimage_mono
      (inf_le_inf le_rfl (hτ j)))
      (f.app (W ⊓ U (τ j)) (s.1 (τ j))) =
    f.app (W ⊓ V j)
      (resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j)))
  exact (app_resO f (inf_le_inf le_rfl (hτ j))
    (s.1 (τ j))).symm

end NaturalUnderRefinement

end ArithCoh.Mumford.OriginalS6Divisor
