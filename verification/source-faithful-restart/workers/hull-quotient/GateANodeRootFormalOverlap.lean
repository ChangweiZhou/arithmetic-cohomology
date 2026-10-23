import GateACuspRootFormalBasicOpen
import FormalSchemes.TateChartTransition

/-!
# Gate A3(b): formal root charts on the Tate annulus node and its two chain overlaps

Specializes `GateACuspRootFormalBasicOpen` to the SAME Tate annulus node `A = annulusAlgebra R I q`
(ideal of definition `annulusIdealOfDefinition R I q`) out of which the vendored formal root chain
is glued, and to the two overlap charts the chain uses:

* the `x`-overlap `annulusOverlapChart R I q = basicOpenChart _ (overlapX R I q)`;
* the `y`-overlap `annulusOverlapChartY R I q = basicOpenChart _ (overlapY R I q)`.

For ANY node coefficient `θ ∈ A` (in particular the signed cusp coefficients of the actual chain,
which are NOT units on the formal node) and `N > 0`:

* `isOpenImmersion_overlapRootChartX`, `isOpenImmersion_overlapRootChartY`: the root chart over
  each overlap, `Spf A{1/x}[t]/(t^N - θ) ⟶ Spf A[t]/(t^N - θ)` (resp. `y`), is an open immersion
  of locally ringed spaces;
* `overlapRootChartX_over`, `overlapRootChartY_over`: it lies over the chain's own overlap chart
  (the square with the structure morphisms commutes).

So the root charts restrict to the chain overlaps by open immersions — the open-immersion part of a
gluing datum for the formal root cover. The transition isomorphisms between the two overlap root
charts of adjacent nodes (`t_i = T t_{i+1}` over the chain's overlap transition) and the resulting
`FormalScheme.GlueData` are NOT constructed here.

SCOPE: no identification with EtTh's `R_N`/`Y_N`/`s1`, no second action, no all-`N` coherence, no
`H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateANodeRootFormalOverlap

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateACuspRootFormalBasicOpen

variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (θ : annulusAlgebra R I q) (N : ℕ)

/-- The restriction of the node root chart to the `x`-overlap of the chain. -/
abbrev overlapRootChartX :=
  formalBaseLift (annulusIdealOfDefinition R I q)
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))
    (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q))
    (map_awayCompletionHom _ _) 1
    (by rw [one_pow, one_mul] :
      awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q) θ =
        1 ^ N * awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q) θ)

/-- The restriction of the node root chart to the `y`-overlap of the chain. -/
abbrev overlapRootChartY :=
  formalBaseLift (annulusIdealOfDefinition R I q)
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapY R I q))
    (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q))
    (map_awayCompletionHom _ _) 1
    (by rw [one_pow, one_mul] :
      awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q) θ =
        1 ^ N * awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q) θ)

/-- **The root chart over the `x`-overlap is an open piece of the node root chart.** -/
theorem isOpenImmersion_overlapRootChartX (hI : I.FG) (hN : 0 < N) :
    LocallyRingedSpace.IsOpenImmersion (overlapRootChartX R I q θ N) :=
  isOpenImmersion_rootChartAway (overlapX R I q) θ N (annulusIdealOfDefinition_fg R I q hI) hN

/-- **The root chart over the `y`-overlap is an open piece of the node root chart.** -/
theorem isOpenImmersion_overlapRootChartY (hI : I.FG) (hN : 0 < N) :
    LocallyRingedSpace.IsOpenImmersion (overlapRootChartY R I q θ N) :=
  isOpenImmersion_rootChartAway (overlapY R I q) θ N (annulusIdealOfDefinition_fg R I q hI) hN

/-- The `x`-overlap root chart lies over the chain's `x`-overlap chart. -/
theorem overlapRootChartX_over :
    overlapRootChartX R I q θ N ≫ structMap (annulusIdealOfDefinition R I q) θ N =
      structMap _ _ N ≫ annulusOverlapChart R I q :=
  formalBaseLift_over _ _ _ _ _ _

/-- The `y`-overlap root chart lies over the chain's `y`-overlap chart. -/
theorem overlapRootChartY_over :
    overlapRootChartY R I q θ N ≫ structMap (annulusIdealOfDefinition R I q) θ N =
      structMap _ _ N ≫ annulusOverlapChartY R I q :=
  formalBaseLift_over _ _ _ _ _ _

end Iut.SourceFaithful.GateANodeRootFormalOverlap
