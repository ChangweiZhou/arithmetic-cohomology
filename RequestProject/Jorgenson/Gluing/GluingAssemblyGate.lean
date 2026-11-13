module

public import RequestProject.Jorgenson.Gluing.GluingAssemblyResidual
public import RequestProject.Jorgenson.ForwardJorgensonM0v4

/-!
# Gluing assembly, part 6: `GluingGateMatched` from the named residuals

With cap lengths `Lcap n m = m` and a fixed cap cut radius `0 < r₀ < ¼`:

* **`gluingGateMatched_of_residuals`**: `GluingGateMatched S` from `h⁰ = 0` (eventually on the
  fibres, on both bases) and `MatchedGluingResiduals` for both members of every pair;
* **`gluingGateMatched_of_residualsEv`**: the same with `h⁰ = 0` supplied by the Fay/theta data
  (`FayBaseDataEv`, `CitedThetaEv`; `fibre₁_factsEv`, `fibre₀_factsEv`, `hS₁`, `hS₀`): the only
  remaining hypotheses are the residuals `MatchedGluingResiduals` (uniform fibre gap, uniform
  capped gap, uniform fibre trace bound, uniform fibre outside HS bound at the matched radii).
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Jorgenson.Gluing.GluingAssembly

open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v4

/-- **The residuals of the matched gate**: `MatchedGluingResiduals` at cut radius `r₀` for both
members of every supplied pair. -/
def GateResiduals (S : SupplyOfPairs) (r₀ : ℝ) : Prop :=
  ∀ n, MatchedGluingResiduals (S.geom n).pair.B₁ (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁
      (S.geom n).pair.A₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.τ r₀ ∧
    MatchedGluingResiduals (S.geom n).pair.B₀ (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀
      (S.geom n).pair.A₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.τ r₀

set_option maxHeartbeats 1000000 in
/-- **`GluingGateMatched` from `h⁰ = 0` and the residuals** (`Lcap n m = m`). -/
def gluingGateMatched_of_residuals (S : SupplyOfPairs) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 4)
    (hZ₁ : ∀ n, ∀ᶠ m in atTop, FibreSpinNoHarmonic (S.geom n).pair.B₁ ((S.geom n).pair.τ m)
      (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁
      (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁)
    (hZ₀ : ∀ n, ∀ᶠ m in atTop, FibreSpinNoHarmonic (S.geom n).pair.B₀ ((S.geom n).pair.τ m)
      (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀
      (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀)
    (hS₁ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁
      (S.geom n).pair.A₁ (S.geom n).pair.Q₁)
    (hS₀ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀
      (S.geom n).pair.A₀ (S.geom n).pair.Q₀)
    (R : GateResiduals S r₀) : GluingGateMatched S where
  Lcap _ m := m
  hdd n := matchedPair_hdd_of_residuals (S.geom n).pair.B₁ (S.geom n).pair.S₁
    (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁
    (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.B₀
    (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀
    (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀
    (S.geom n).pair.τ (S.geom n).pair.τ_tendsto (fun m => (m : ℝ)) tendsto_natCast_atTop_atTop
    hr₀ hr₀' (hZ₁ n) (hZ₀ n) (hS₁ n) (hS₀ n) (R n).1 (R n).2

set_option maxHeartbeats 1000000 in
/-- **`GluingGateMatched` from the residuals alone**, with `h⁰ = 0` from the Fay/theta data. -/
def gluingGateMatched_of_residualsEv (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (T : CitedThetaEv S F) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 4)
    (R : GateResiduals S r₀) : GluingGateMatched S :=
  gluingGateMatched_of_residuals S hr₀ hr₀'
    (fun n => (fibre₁_factsEv (S.geom n) (F.fay n) (T.hm₁ n) (T.hV₁ n) (T.hS₁ n) (T.hmF₁ n)
      (T.hVF₁ n)).mono fun _ h => h.2.2)
    (fun n => (fibre₀_factsEv (S.geom n) (F.fay n) (T.hm₀ n) (T.hV₀ n) (T.hS₀ n) (T.hmF₀ n)
      (T.hVF₀ n)).mono fun _ h => h.2.2)
    T.hS₁ T.hS₀ R

end ArithCoh.Jorgenson.Gluing.GluingAssembly
