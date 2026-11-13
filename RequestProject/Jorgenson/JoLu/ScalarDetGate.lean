module

public import RequestProject.Jorgenson.JoLu.ScalarAssembly
public import RequestProject.Jorgenson.JoLu.VolSplit

/-!
# The scalar gate from the `log det*` Krein residuals (volume residuals discharged)

`JoLu.VolSplit` proves both volume splits (R1, R2), given cap lengths `→ ∞`. Hence the C2 target
reduces to the `hdet` field `scalarLogDetDD → 0`. This file gives the Krein version of that
target. **`ScalarPairDetResiduals p`** extends the Krein core `ScalarAssembly.ScalarKreinCore`
(R3b, R3c, R3e on `C⊥`, split `Φ = Ψ + χ`) by:

* `hL`: `Lcap m → ∞`;
* `hzeroDet` (R3e, part `C`, without volumes): `−½ ∫₀^∞ χ_m → 0`.

* **`ScalarPairDetResiduals.hdet`**: `scalarLogDetDD p Lcap → 0`;
* **`ScalarKreinDetResiduals S`**, **`gluingGateScalarMatched_of_detResiduals`**,
  **`citedJoLuOnPairs_of_detResiduals`**, **`jorgenson_theorem_3_13_M0v8_scalarDet`**.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarDetGate

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.JoLu.ScalarAssembly

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- **The `log det*` Krein residuals of one pair.** -/
structure ScalarPairDetResiduals extends ScalarKreinCore p where
  hL : Tendsto Lcap atTop atTop
  /-- R3e, `C`: the Schur-block part of the Krein integrand integrates to `o(1)`. -/
  hzeroDet : Tendsto (fun m => -(1 / 2) * ∫ lam in Ioi 0, χ m lam) atTop (𝓝 0)

namespace ScalarPairDetResiduals

variable {p} (R : ScalarPairDetResiduals p)

/-- **The `hdet` field for one pair**: `scalarLogDetDD p Lcap → 0`. -/
theorem hdet [ConnectedSpace X₁] [ConnectedSpace X₀] :
    Tendsto (scalarLogDetDD p R.Lcap) atTop (𝓝 0) := by
  refine tendsto_of_eq_neg_half_integral_add (Ψ := R.Ψ) (g := R.g)
    (κ := fun m => -(1 / 2) * ∫ lam in Ioi 0, R.χ m lam) ?_
    (Eventually.of_forall R.hΨi) R.hg R.hbound R.hlim R.hzeroDet
  filter_upwards [R.toScalarKreinCore.logDet_eq] with m hm
  rw [hm, integral_add (R.hΨi m) (R.hχi m)]
  ring

end ScalarPairDetResiduals

end Pair

/-- **The `log det*` Krein residuals on a supply.** -/
def ScalarKreinDetResiduals (S : SupplyOfPairs) : Type :=
  ∀ n, ScalarPairDetResiduals (S.geom n).pair

/-- **The C2 residuals (`ScalarGateResiduals`) from the Krein residuals.** -/
def scalarGateResiduals_of_detResiduals (S : SupplyOfPairs) (R : ScalarKreinDetResiduals S) :
    ScalarGateResiduals S :=
  VolSplit.ScalarGateResiduals.ofLogDet S (fun n => (R n).Lcap) (fun n => (R n).hL)
    (fun n => (R n).hdet)

/-- **The scalar gate from the `log det*` Krein residuals.** -/
def gluingGateScalarMatched_of_detResiduals (S : SupplyOfPairs) (R : ScalarKreinDetResiduals S) :
    GluingGateScalarMatched S :=
  (scalarGateResiduals_of_detResiduals S R).toGate

/-- **C2 from the `log det*` Krein residuals.** -/
def citedJoLuOnPairs_of_detResiduals (S : SupplyOfPairs) (R : ScalarKreinDetResiduals S) :
    CitedJoLuOnPairs S :=
  citedJoLuOnPairs_of_scalarGate S (gluingGateScalarMatched_of_detResiduals S R)

section M0v8

open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.ForwardJorgensonM0v3
open ArithCoh.Jorgenson.ForwardJorgensonM0v4 ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-- **Milestone M0v8 with `Gs` replaced by the `log det*` Krein residuals.** -/
theorem jorgenson_theorem_3_13_M0v8_scalarDet (hD : CitedDeligne)
    (R : ScalarKreinDetResiduals towerSupply7)
    (T : CitedThetaEvV3 towerSupply7 towerFay7)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  ForwardJorgensonM0v8.jorgenson_theorem_3_13_M0v8 hD
    (gluingGateScalarMatched_of_detResiduals _ R) T X hX

end M0v8

end ArithCoh.Jorgenson.JoLu.ScalarDetGate
