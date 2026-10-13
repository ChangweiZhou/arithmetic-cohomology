module

public import RequestProject.Mumford.OriginalS6ChartRefinementSheafMap
public import RequestProject.Mumford.OriginalS6LineFrameRefinementComparison
public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# G1.9 — original frame refinement is the INTRINSIC SHEAF map on all opens

In G1.9 the normal form of the canonical atlas change was
already known on a single original global section. But E.ι^*
does not act on arbitrary maps of global sections; it acts
on actual morphisms of module sheaves.

The previous file therefore constructed a bona fide
`chartRefinementSheafHom : Chart(U,g) ⟶ Chart(V,g')`,
with components equal to genuine structural restrictions.

Here we prove that, for the TRUE frames A_i of the SAME sheaf
F and their literal restrictions to V_j ≤ U_(τj),
this actual sheaf morphism equals

   lineFrameIso(U,A).hom ≫ lineFrameIso(V,A|V).inv

as a morphism of genuine module sheaves, NOT merely as an
equivalence of H0 or a Picard class.

The proof works for a section on EVERY original open W. At
the overlap W∩V_j both sides become the SAME coordinate of
the SAME intrinsic F-section through the native
`lineFrameMap_coordinates` and sheaf restriction.
No new multiplier or comparison line is introduced.

As a consequence the exact sheaf equality can legitimately be
mapped through `Scheme.Modules.pullback E.ι`. To identify the
result with the ORIGINAL Cartier chart-module restriction map
one still needs the following precise naturality of the native
`pullbackChartIso`:

    pullbackChartIso(U) ; chartRefinementSheafHom(E^-1U,E^-1V)
       = (E^* chartRefinementSheafHom(U,V)) ; pullbackChartIso(V).

This missing square, rather than an abstract norm theorem,
is the remaining genuine G1.9 sheaf/pullback endpoint.

No Lean/Lake/Actions/axiom audit; uncompiled source candidates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X : Scheme.{0}} {F : X.Modules} {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))
  (A : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤) (hV : (⨆ j, V j) = ⊤)

private abbrev restrictedFrames : ∀ j, ModuleTrivialOn F (V j) :=
  fun j => (A (τ j)).mono (hτ j)

/-- On ANY actual open W, the H7 refinement map equals the
intrinsic identity on the same sheaf F expressed in the
two genuine lineFrameIso presentations. -/
theorem lineFrameRefinementAt_eq_intrinsic
    (W : X.Opens) (s : ChartSec U (lineFrameCocycle U A) W) :
    chartRefinementAt U V τ hτ
      (lineFrameCocycle U A)
      (lineFrameCocycle V (restrictedFrames U V τ hτ A))
      (lineFrameCocycle_refines_original U V τ hτ A)
      W s =
    (appLinearEquiv
      (lineFrameIso V (restrictedFrames U V τ hτ A) hV) W).symm
        ((appLinearEquiv (lineFrameIso U A hU) W) s) := by
  let AV := restrictedFrames U V τ hτ A
  let x : Γ(F, W) :=
    (appLinearEquiv (lineFrameIso U A hU) W) s
  let t : ChartSec V (lineFrameCocycle V AV) W :=
    (appLinearEquiv (lineFrameIso V AV hV) W).symm x
  have ht : (lineFrameMap V AV hV).app W t = x := by
    change (appLinearEquiv (lineFrameIso V AV hV) W)
      ((appLinearEquiv (lineFrameIso V AV hV) W).symm x) = x
    exact LinearEquiv.apply_symm_apply _ _
  apply ChartSec.ext'
  intro j
  let Z : X.Opens := W ⊓ V j
  have hZj : Z ≤ V j := inf_le_right
  have hZold : Z ≤ U (τ j) := (inf_le_right : Z ≤ V j).trans (hτ j)
  have hu := lineFrameMap_coordinates U A hU
    (τ j) Z hZold (chartRes inf_le_left s)
  have hv := lineFrameMap_coordinates V AV hV
    j Z hZj (chartRes inf_le_left t)
  have hresU :
      (lineFrameMap U A hU).app Z (chartRes inf_le_left s) =
        moduleRes F (inf_le_left : Z ≤ W) x := by
    rw [show chartRes (inf_le_left : Z ≤ W) s =
      moduleRes (chartModule U (lineFrameCocycle U A))
        (inf_le_left : Z ≤ W) s from rfl,
      app_moduleRes]
    rfl
  have hresV :
      (lineFrameMap V AV hV).app Z (chartRes inf_le_left t) =
        moduleRes F (inf_le_left : Z ≤ W) x := by
    rw [show chartRes (inf_le_left : Z ≤ W) t =
      moduleRes (chartModule V (lineFrameCocycle V AV))
        (inf_le_left : Z ≤ W) t from rfl,
      app_moduleRes, ht]
  rw [hresU] at hu
  rw [hresV] at hv
  have hframe :
      (AV j).e Z hZj = (A (τ j)).e Z hZold := rfl
  rw [hframe] at hv
  simp only [chartSections_apply, chartRes_apply,
    resO_resO, resO_refl] at hu hv
  change resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j)) =
    t.1 j
  exact hu.symm.trans hv

/-- **Genuine SHEAF comparison (not H0 alone).**
The componentwise restriction morphism equals the unique
original intrinsic line-sheaf change between the two
geometrically constructed frame presentations. -/
theorem chartRefinementSheafHom_lineFrameIso :
    chartRefinementSheafHom U V τ hτ
      (lineFrameCocycle U A)
      (lineFrameCocycle V (restrictedFrames U V τ hτ A))
      (lineFrameCocycle_refines_original U V τ hτ A) =
    (lineFrameIso U A hU).hom ≫
      (lineFrameIso V (restrictedFrames U V τ hτ A) hV).inv := by
  ext W s
  rw [Scheme.Modules.Hom.comp_app]
  exact lineFrameRefinementAt_eq_intrinsic
    U V τ hτ A hU hV W s

/-- The same exact sheaf morphism identity AFTER applying
the actual pullback functor along an arbitrary scheme
morphism f, in particular the original Cartier immersion
E.ι. This is genuine functoriality of pullback on a proved
sheaf equality, not a new norm map. -/
theorem pullback_chartRefinementSheafHom_lineFrameIso
    {Y : Scheme.{0}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).map
      (chartRefinementSheafHom U V τ hτ
        (lineFrameCocycle U A)
        (lineFrameCocycle V (restrictedFrames U V τ hτ A))
        (lineFrameCocycle_refines_original U V τ hτ A)) =
    (Scheme.Modules.pullback f).map
      ((lineFrameIso U A hU).hom ≫
        (lineFrameIso V (restrictedFrames U V τ hτ A) hV).inv) := by
  exact congrArg (Scheme.Modules.pullback f).map
    (chartRefinementSheafHom_lineFrameIso U V τ hτ A hU hV)

end ArithCoh.Mumford.OriginalS6Divisor
