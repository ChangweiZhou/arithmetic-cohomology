module

public import RequestProject.Mumford.OriginalS6ChartRefinementCocycle
public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# G1.9 — native lineFrameIso identifies chart REFINEMENT with one intrinsic sheaf

Let F be the SAME genuine O_X-line sheaf presented on covers
U_i and V_j, with V_j ≤ U_(τ j) and the V-frame literally the
RESTRICTION of the U-frame A_(τ j). The previous modules constructed
the actual componentwise chart-section map
  res_{U→V} : ChartSec(U,cocycle(A)) -> ChartSec(V,cocycle(A|V))
and proved its multiplicativity under the ORIGINAL chart product.

The present result identifies that map with the REAL original
line-sheaf presentation change:
       Chart(U) --lineFrameIso(U,A)--> F
                                      |
                                      | identity
                                      v
       Chart(V) <--lineFrameIso(V,A|V)-- F.

The proof is geometric, by restriction of the same intrinsic
section to V_j and the EXACT native `lineFrameMap_coordinates`,
`app_moduleRes` and `ModuleTrivialOn.mono` identities.
It does NOT assume equality of determinant ideals, invertibility
of an abstract comparison or compatibility of norm lines.

In particular the section-refinement map is BIJECTIVE whenever
U and V both cover X, despite having unrelated index types.
We record the unique induced B-linear equivalence and its equality
with the intrinsic sheaf change.

This proves a substantive NON-PULLBACK part of the remaining G1.9
comparison. The original Cartier E charts are represented by
`pullbackChartIso E.ι`, and the still-missing next input is
the naturality of THAT iso under restriction/refinement:
the present result does not silently identify the E-chart maps
with the pullback of the X-level section map.

No Lean/Lake/CI/axiom audit; source-level proof candidates only.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X : Scheme.{0}} {F : X.Modules} {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))
  (A : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤) (hV : (⨆ j, V j) = ⊤)

/-- The literal original frame on each new open is the
RESTRICTION of the original frame, without any gauge choice. -/
private abbrev restrictedOriginalFrames :
    ∀ j, ModuleTrivialOn F (V j) :=
  fun j => (A (τ j)).mono (hτ j)

/-- The actual restriction of true compatible line-frame chart
sections. Its cocycle compatibility comes from the native
`lineTransition_res`, not from an ad hoc comparison scalar. -/
noncomputable def lineFrameRefinementSectionMap :
    ChartSec U (lineFrameCocycle U A) ⊤
      →ₗ[Γ(X, ⊤)]
    ChartSec V (lineFrameCocycle V
      (restrictedOriginalFrames U V τ hτ A)) ⊤ :=
  chartRefinementSections U V τ hτ
    (lineFrameCocycle U A)
    (lineFrameCocycle V (restrictedOriginalFrames U V τ hτ A))
    (lineFrameCocycle_refines_original U V τ hτ A)

/-- **Original geometric refinement comparison.** For every
ACTUAL intrinsic section x of F, its original U-chart coordinate
tuple, restricted componentwise to V, is EXACTLY its V-chart
tuple in the restricted original frames.

Both sides arise from the true `lineFrameIso` on ONE original
sheaf and the exact existing `chartRefinementSections` map.
This is an equality of actual sections, not of their classes. -/
theorem lineFrameRefinementSectionMap_intrinsic
    (x : Γ(F, ⊤)) :
    lineFrameRefinementSectionMap U V τ hτ A
      ((appLinearEquiv (lineFrameIso U A hU) ⊤).symm x) =
      (appLinearEquiv
        (lineFrameIso V
          (restrictedOriginalFrames U V τ hτ A) hV) ⊤).symm x := by
  let AU := lineFrameCocycle U A
  let AV := lineFrameCocycle V
    (restrictedOriginalFrames U V τ hτ A)
  let sU := (appLinearEquiv (lineFrameIso U A hU) ⊤).symm x
  let sV := (appLinearEquiv
    (lineFrameIso V
      (restrictedOriginalFrames U V τ hτ A) hV) ⊤).symm x
  have hsU : (lineFrameMap U A hU).app ⊤ sU = x := by
    change (appLinearEquiv (lineFrameIso U A hU) ⊤)
      ((appLinearEquiv (lineFrameIso U A hU) ⊤).symm x) = x
    exact LinearEquiv.apply_symm_apply _ _
  have hsV :
      (lineFrameMap V
        (restrictedOriginalFrames U V τ hτ A) hV).app ⊤ sV = x := by
    change (appLinearEquiv
      (lineFrameIso V
        (restrictedOriginalFrames U V τ hτ A) hV) ⊤)
      ((appLinearEquiv
        (lineFrameIso V
          (restrictedOriginalFrames U V τ hτ A) hV) ⊤).symm x) = x
    exact LinearEquiv.apply_symm_apply _ _
  apply ChartSec.ext'
  intro j
  have hcoordU := lineFrameMap_coordinates U A hU
    (τ j) (V j) (hτ j)
    (chartRes (le_top : V j ≤ ⊤) sU)
  have hcoordV := lineFrameMap_coordinates V
    (restrictedOriginalFrames U V τ hτ A) hV
    j (V j) le_rfl (chartRes (le_top : V j ≤ ⊤) sV)
  have hresU :
      (lineFrameMap U A hU).app (V j)
          (chartRes (le_top : V j ≤ ⊤) sU) =
      moduleRes F (le_top : V j ≤ ⊤) x := by
    rw [show chartRes (le_top : V j ≤ ⊤) sU =
      moduleRes (chartModule U AU) (le_top : V j ≤ ⊤) sU from rfl,
      app_moduleRes, hsU]
  have hresV :
      (lineFrameMap V
        (restrictedOriginalFrames U V τ hτ A) hV).app (V j)
          (chartRes (le_top : V j ≤ ⊤) sV) =
      moduleRes F (le_top : V j ≤ ⊤) x := by
    rw [show chartRes (le_top : V j ≤ ⊤) sV =
      moduleRes (chartModule V AV) (le_top : V j ≤ ⊤) sV from rfl,
      app_moduleRes, hsV]
  rw [hresU] at hcoordU
  rw [hresV] at hcoordV
  have he : (restrictedOriginalFrames U V τ hτ A j).e
      (V j) le_rfl =
      (A (τ j)).e (V j) (hτ j) := rfl
  rw [he] at hcoordV
  simp only [chartSections_apply, chartRes_apply,
    resO_resO, top_inf_eq, resO_refl] at hcoordU hcoordV
  change resO (hτ j) (sU.1 (τ j)) = sV.1 j
  exact hcoordU.symm.trans hcoordV

/-- The full B-linear map between original compatible chart
sections is EXACTLY the intrinsic identity on F in the two
lineFrameIso presentations. In particular its bijectivity
follows from the genuine sheaf isos; it is not assumed. -/
theorem lineFrameRefinementSectionMap_eq_intrinsic :
    lineFrameRefinementSectionMap U V τ hτ A =
      ((appLinearEquiv (lineFrameIso U A hU) ⊤).trans
        (appLinearEquiv
          (lineFrameIso V
            (restrictedOriginalFrames U V τ hτ A) hV) ⊤).symm).toLinearMap := by
  apply LinearMap.ext
  intro s
  have h := lineFrameRefinementSectionMap_intrinsic
    U V τ hτ A hU hV
      ((appLinearEquiv (lineFrameIso U A hU) ⊤) s)
  simpa only [LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply] using h

/-- The ACTUAL original chart-cover restriction is a BIJECTION
when the original and refined covers both cover the same sheaf.
This follows from `lineFrameIso`, not a supplied inverse. -/
theorem lineFrameRefinementSectionMap_bijective :
    Function.Bijective
      (lineFrameRefinementSectionMap U V τ hτ A) := by
  rw [lineFrameRefinementSectionMap_eq_intrinsic]
  exact ((appLinearEquiv (lineFrameIso U A hU) ⊤).trans
    (appLinearEquiv
      (lineFrameIso V
        (restrictedOriginalFrames U V τ hτ A) hV) ⊤).symm).bijective

/-- The induced honest original B-linear EQUIVALENCE,
constructed exclusively from the true geometric section
refinement and the prior proof of bijectivity. -/
noncomputable def lineFrameRefinementEquiv :
    ChartSec U (lineFrameCocycle U A) ⊤
      ≃ₗ[Γ(X, ⊤)]
    ChartSec V (lineFrameCocycle V
      (restrictedOriginalFrames U V τ hτ A)) ⊤ :=
  LinearEquiv.ofBijective
    (lineFrameRefinementSectionMap U V τ hτ A)
    (lineFrameRefinementSectionMap_bijective U V τ hτ A hU hV)

end ArithCoh.Mumford.OriginalS6Divisor
