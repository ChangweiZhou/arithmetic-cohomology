module

public import RequestProject.Theta.SpinRefine.HolSqrtBall
public import RequestProject.Theta.SpinRefine.SpinSqrtInvariants
public import RequestProject.Theta.SpinRefine.RestrictH0

/-!
# J2: `SpinData` → `SpinAtlas` on a finite disc refinement

Generic (any compact `M`, any `FiniteHolAtlas`, any line cocycle `c` with `SpinData`):

* `discRefinement S`: a chosen finite refinement of `S` by disc charts (`exists_discRefinement`);
* `DiscRefinement.spinSqrt`: on it, the restricted spin witness has chartwise holomorphic square
  roots (`exists_sqrt_of_ball`, the chart targets being discs);
* `spinAtlasOfSpinData hc : SpinAtlas (discRefinement S).atlas`;
* `exists_spinAtlas_of_spinData`: the package — disc targets, the spin line of the `SpinAtlas` is
  the restricted cocycle gauged by `√h`, with the same `h⁰` as `c` itself (`RestrictH0`,
  `SpinSqrtInvariants`) and the same spin quadratic values as the restricted spin structure
  (for every immersed loop of the refined atlas).
-/

@[expose] public noncomputable section

open Set Metric Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

namespace ArithCoh.Theta.SpinRefine

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

namespace DiscRefinement

variable (R : DiscRefinement S) {c : LineCocycle S} {h : S.ι → ℂ → ℂ} (hw : IsSpinWitness S c h)

include hw in
/-- On a disc chart the restricted witness has a holomorphic square root. -/
theorem exists_sqrt (a : R.ι) : ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (R.atlas.chart a).target ∧
    ∀ z ∈ (R.atlas.chart a).target, s z ^ 2 = R.restrictFun h a z := by
  have hb : (R.atlas.chart a).target = ball (R.center a) (R.radius a) := R.chart_target a
  obtain ⟨s, hs, hsq⟩ := exists_sqrt_of_ball ((hw.1 (R.parent a)).1.mono (R.ball_subset a))
    fun z hz => (hw.1 _).2 z (R.ball_subset a hz)
  exact ⟨s, hb ▸ hs, fun z hz => hsq z (hb ▸ hz)⟩

/-- The restricted witness with its chartwise square roots. -/
def spinSqrt : SpinSqrt (R.restrictCocycle c) where
  h := R.restrictFun h
  witness := IsSpinWitness.restrict R hw
  s a := (R.exists_sqrt hw a).choose
  s_diff a := (R.exists_sqrt hw a).choose_spec.1
  s_sq a := (R.exists_sqrt hw a).choose_spec.2

end DiscRefinement

variable [CompactSpace M]

/-- A chosen finite disc refinement of `S`. -/
def discRefinement (S : FiniteHolAtlas M) : DiscRefinement S :=
  Classical.choice (exists_discRefinement S)

/-- **J2 (construction).** The `SpinAtlas` of a spin structure, on the disc refinement. -/
def spinAtlasOfSpinData {c : LineCocycle S} (hc : SpinData S c) :
    SpinAtlas (discRefinement S).atlas :=
  ((discRefinement S).spinSqrt ((spinData_iff S c).mp hc).choose_spec).toSpinAtlas

/-- **J2.** A spin structure `(c, h)` on a finite holomorphic atlas of a compact space gives, on a
finite refinement `R` by disc charts of the same coordinates, chartwise holomorphic `√h` and a
`SpinAtlas` whose spin line is the restriction of `c` gauged by `√h`; that line has the same `h⁰`
as `c`, and every immersed loop of `R` has the same spin quadratic value. -/
theorem exists_spinAtlas_of_spinData (S : FiniteHolAtlas M) (c : LineCocycle S)
    (h : S.ι → ℂ → ℂ) (hw : IsSpinWitness S c h) :
    ∃ (R : DiscRefinement S) (Q : SpinSqrt (R.restrictCocycle c)),
      (∀ a, (R.atlas.chart a).target = ball (R.center a) (R.radius a)) ∧
      (∀ a x, R.atlas.chart a x = S.chart (R.parent a) x) ∧
      Q.h = R.restrictFun h ∧
      (∀ a z, z ∈ (R.atlas.chart a).target → Q.s a z ^ 2 = h (R.parent a) z) ∧
      (∀ a, DifferentiableOn ℂ (Q.s a) (R.atlas.chart a).target) ∧
      (∀ a b z, z ∈ (transition R.atlas.chart a b).source →
        Q.toSpinAtlas.change b a ((R.atlas.chart a).symm z) = Q.gauge.coeff a b z) ∧
      Q.gauge.h0 = c.h0 ∧
      ∀ γ : ImmersedLoop R.atlas, spinQuadraticOf R.atlas (R.restrictCocycle c) Q.h γ =
        spinQuadraticOf R.atlas Q.gauge (fun _ _ => 1) γ :=
  ⟨discRefinement S, (discRefinement S).spinSqrt hw, (discRefinement S).chart_target,
    fun _ _ => rfl, rfl, ((discRefinement S).spinSqrt hw).s_sq, ((discRefinement S).spinSqrt hw).s_diff,
    fun _ _ _ hz => ((discRefinement S).spinSqrt hw).toSpinAtlas_change hz,
    ((discRefinement S).spinSqrt hw).gauge_h0.trans ((discRefinement S).restrictCocycle_h0 c),
    ((discRefinement S).spinSqrt hw).spinQuadraticOf_gauge⟩

end ArithCoh.Theta.SpinRefine
