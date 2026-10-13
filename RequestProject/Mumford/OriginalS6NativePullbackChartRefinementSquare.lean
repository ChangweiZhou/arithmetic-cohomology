module

public import RequestProject.Mumford.OriginalS6NativePullbackChartAdjCoordinates
public import RequestProject.Mumford.OriginalS6ChartRefinementSheafMap
public import RequestProject.Mumford.OriginalS6ChartRefinementCocycle
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# G1.9 — NATIVE pullbackChartIso is natural for GENUINE cover refinements

The original Mumford S6 Cartier atlas comparison uses exactly the
native `DRR.Divisor.pullbackChartIso`, derived from the original
scheme-module pullback/pushforward adjunction. It is not enough to
prove multiplication on chart coordinates without identifying
this specific original sheaf map.

The preceding files constructed BOTH real data:
* `chartRefinementSheafHom`, the actual module-sheaf
  morphism whose components are literal structural restrictions
  of original compatible chart sections;
* `pullbackChartAdj_eq_chartPullbackCoordinates`, proving
  the native pullback adjoint sends each original section
  to the tuple whose i-th coefficient is f.app(s_i), not
  an abstract line-map substitute;
* `chartPullbackCoordinates_refinement`, proving
  refinement and f.app commute on every actual section
  by the native `app_resO`.

Here we use those exact inputs and derive the WHOLE
sheaf diagram, first under the original adjunction,

    Adj(U) ; f_*rho_Y = rho_X ; Adj(V),

then transpose it with the actual
`Scheme.Modules.pullbackPushforwardAdjunction` to obtain

    pullbackChartIso(U).hom ; rho_Y
       = f^*(rho_X) ; pullbackChartIso(V).hom.

This is equality of ACTUAL module-sheaf maps, not only global
H0 maps, a Picard class identity, or a condition on arbitrary
norm-line comparisons. It is valid for every scheme morphism f
and every actual refinement of chart cocycles, and therefore
applies to the original finite-flat Cartier immersion E.ι
and the original omega/omega² two-atlas restrictions.

This source-level theorem is the mathematical sheafification
naturality input isolated in the preceding H8/H8B ledgers.
The next step is to instantiate it for the original Cartier
omega and omega² atlases, identify their original intrinsic
B_v atlas arrows, and consume the H6 positive norm naturality
and original S6 δ-reference-line comparisons. Actual global
norm gluing and Mumford-13 remain open.

SOURCE ONLY: no Lean/Lake compilation, Actions, or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))
  (g : ChartCocycle U) (g' : ChartCocycle V)
  (h : ChartCocycleRefines U V τ hτ g g')
  (hU : (⨆ i, U i) = ⊤)
  (hV : (⨆ j, V j) = ⊤)

/-- **Actual pushforward adjoint naturality.** The original
adjunction-defined pullback chart comparison is natural with
respect to the real chart-section restriction sheaf morphism.
This equation is proved on every original section W by the
specific `pullbackChartAdj_eq_chartPullbackCoordinates`
and original ring-map `app_resO` identity. -/
theorem pullbackChartAdj_refinement_natural :
    (pullbackChartAdj f g hU) ≫
      (Scheme.Modules.pushforward f).map
        (chartRefinementSheafHom
          (fun i => f ⁻¹ᵁ U i) (fun j => f ⁻¹ᵁ V j)
          τ (fun j => f.preimage_mono (hτ j))
          (pullbackCocycle f g) (pullbackCocycle f g')
          (pullbackCocycle_refines_original f U V τ hτ g g' h)) =
      (chartRefinementSheafHom U V τ hτ g g' h) ≫
        (pullbackChartAdj f g' hV) := by
  ext W s
  change
    chartRefinementAt
      (fun i => f ⁻¹ᵁ U i) (fun j => f ⁻¹ᵁ V j)
      τ (fun j => f.preimage_mono (hτ j))
      (pullbackCocycle f g) (pullbackCocycle f g')
      (pullbackCocycle_refines_original f U V τ hτ g g' h)
      (f ⁻¹ᵁ W) ((pullbackChartAdj f g hU).app W s) =
    (pullbackChartAdj f g' hV).app W
      (chartRefinementAt U V τ hτ g g' h W s)
  rw [pullbackChartAdj_eq_chartPullbackCoordinates f U g hU W s,
    pullbackChartAdj_eq_chartPullbackCoordinates f V g' hV W
      (chartRefinementAt U V τ hτ g g' h W s)]
  exact chartPullbackCoordinates_refinement f U V τ hτ g g' h W s

/-- **G1.9 genuine sheaf-level original pullback square.**
The actual `pullbackChartIso` used by the original
Cartier/S6 determinant module is NATURAL under the actual
chart-refinement morphism, with NO abstract comparison map
or Picard class assumption.

The proof applies the pinned Mathlib adjunction
`homEquiv_naturality_left/right` to the preceding REAL
adjoint equality, retaining both genuine module-sheaf maps. -/
theorem pullbackChartIso_refinement_natural :
    (pullbackChartIso f g hU).hom ≫
      (chartRefinementSheafHom
        (fun i => f ⁻¹ᵁ U i) (fun j => f ⁻¹ᵁ V j)
        τ (fun j => f.preimage_mono (hτ j))
        (pullbackCocycle f g) (pullbackCocycle f g')
        (pullbackCocycle_refines_original f U V τ hτ g g' h)) =
      (Scheme.Modules.pullback f).map
        (chartRefinementSheafHom U V τ hτ g g' h) ≫
          (pullbackChartIso f g' hV).hom := by
  let J := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (J.homEquiv _ _).injective
  change (J.homEquiv _ _)
      ((pullbackChartHom f g hU) ≫
        (chartRefinementSheafHom
          (fun i => f ⁻¹ᵁ U i) (fun j => f ⁻¹ᵁ V j)
          τ (fun j => f.preimage_mono (hτ j))
          (pullbackCocycle f g) (pullbackCocycle f g')
          (pullbackCocycle_refines_original f U V τ hτ g g' h))) =
    (J.homEquiv _ _)
      ((Scheme.Modules.pullback f).map
        (chartRefinementSheafHom U V τ hτ g g' h) ≫
          pullbackChartHom f g' hV)
  rw [J.homEquiv_naturality_right,
    J.homEquiv_naturality_left]
  change
    (pullbackChartAdj f g hU) ≫
      (Scheme.Modules.pushforward f).map
        (chartRefinementSheafHom
          (fun i => f ⁻¹ᵁ U i) (fun j => f ⁻¹ᵁ V j)
          τ (fun j => f.preimage_mono (hτ j))
          (pullbackCocycle f g) (pullbackCocycle f g')
          (pullbackCocycle_refines_original f U V τ hτ g g' h)) =
      (chartRefinementSheafHom U V τ hτ g g' h) ≫
        pullbackChartAdj f g' hV
  exact pullbackChartAdj_refinement_natural
    f U V τ hτ g g' h hU hV

end ArithCoh.Mumford.OriginalS6Divisor
