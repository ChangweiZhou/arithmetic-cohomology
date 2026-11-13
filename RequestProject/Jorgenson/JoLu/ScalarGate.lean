module

public import RequestProject.Jorgenson.ForwardJorgensonM0v6

/-!
# C2 (`CitedJoLuOnPairs`, JoLu Thm 3.11 compact form) is exactly a scalar matched gate

`CitedJoLuOnPairs S` (`ForwardJorgensonM0v2`) asks, for every supplied pair, `p.C3`
= `CitedInputs.Theorem311Compact`: the scalar structure constants
`c = log det*Δ − log vol` (AtlasPort normalization) of the grafted fibres satisfy

  `c(X_{τ,1}) − c(X_{τ,0}) → c(X₁, A₁) − c(X₀, A₀)`.

The gluing route (`docs/Jorgenson/DESIGN_SPIKE_C3C4.md`, item B-C3) replaces this by the
*scalar double difference* of the flat-neck fibres and the matched capped bases. This file shows
that the replacement is **lossless**:

* `scalarDD p Lcap n`: the scalar double difference
  `[c(flatFibre₁) − c(flatFibre₀)] − [c(mcap₁) − c(mcap₀)]` at `τ n`, cap length `Lcap n`;
* **`scalarDD_eq`**: for every `n` and every cap length (connected bases, matched disks),
  `scalarDD p Lcap n = [c(fibre₁) − c(fibre₀)] − [c(base₁) − c(base₀)]` *exactly*
  (pair Polyakov: both conformal changes are local and cancel in the pair);
* **`c3_iff_scalarDD`**: `p.C3 ↔ scalarDD p Lcap → 0`, for any `Lcap`;
* `GluingGateScalarMatched S` (cap lengths + `hdd`), **`citedJoLuOnPairs_of_scalarGate`**,
  **`citedJoLuOnPairs_iff_scalarGate`**;
* **`jorgenson_theorem_3_13_M0v6_scalarGate`**: M0v6 with `Jo` replaced by the scalar gate.

So C2 has no hidden content beyond the scalar analogue of the gluing gate `hG`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.JoLu

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFayFinal
open ArithCoh.Jorgenson.Degeneration.TowerLowGenus

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- The pair difference of the grafted-fibre structure constants at `τ n`. -/
def fibreDiff (n : ℕ) : ℝ :=
  CitedInputs.plumbingStructureConst p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ -
    CitedInputs.plumbingStructureConst p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀

/-- The pair difference of the base structure constants `c(X₁, A₁) − c(X₀, A₀)`. -/
def baseDiff : ℝ :=
  CitedInputs.baseStructureConst p.S₁ p.hcharts₁ p.A₁ -
    CitedInputs.baseStructureConst p.S₀ p.hcharts₀ p.A₀

/-- The flat-neck fibre structure constant of member 1 at `τ n`. -/
def flat₁ (n : ℕ) : ℝ :=
  Gluing.flatFibreStructureConst p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁

/-- The flat-neck fibre structure constant of member 0 at `τ n`. -/
def flat₀ (n : ℕ) : ℝ :=
  Gluing.flatFibreStructureConst p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀

/-- The matched capped base structure constant of member 1 at cap length `L`. -/
def mcap₁ (L : ℝ) : ℝ :=
  Gluing.matchedCappedBaseStructureConst p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ L

/-- The matched capped base structure constant of member 0 at cap length `L`. -/
def mcap₀ (L : ℝ) : ℝ :=
  Gluing.matchedCappedBaseStructureConst p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ L

/-- **The scalar double difference** of the pair at `τ n`, cap length `Lcap n`:
`[c(flatFibre₁) − c(flatFibre₀)] − [c(mcap₁) − c(mcap₀)]`. -/
def scalarDD (Lcap : ℕ → ℝ) (n : ℕ) : ℝ :=
  flat₁ p n - flat₀ p n - (mcap₁ p (Lcap n) - mcap₀ p (Lcap n))

theorem c3_iff_fibreDiff : p.C3 ↔ Tendsto (fibreDiff p) atTop (𝓝 (baseDiff p)) := Iff.rfl

/-- **Exact pair-Polyakov identity.** For connected bases and matched disks (a field of `p`),
at every `n` and every cap length, the scalar double difference *is* the C3 defect
`[c(fibre₁) − c(fibre₀)] − [c(base₁) − c(base₀)]`. -/
theorem scalarDD_eq [ConnectedSpace X₁] [ConnectedSpace X₀] (Lcap : ℕ → ℝ) (n : ℕ) :
    scalarDD p Lcap n = fibreDiff p n - baseDiff p := by
  have f₁ := Gluing.flatFibre_sub_plumbing_scalar p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.A₁ p.hfirst₁
    p.hsecond₁
  have f₀ := Gluing.flatFibre_sub_plumbing_scalar p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.A₀ p.hfirst₀
    p.hsecond₀
  have c₁ := Gluing.matchedCappedBase_sub_base_scalar p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁
    p.he₁₁ p.he₂₁ (Lcap n)
  have c₀ := Gluing.matchedCappedBase_sub_base_scalar p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀
    p.he₁₀ p.he₂₀ (Lcap n)
  have hf := Gluing.fibreLocal_eq_of_matched_scalar p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁
    p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ (p.τ n) p.matched
  have hc := Gluing.baseLocalMatched_eq_of_matched p.B₁ p.S₁ p.hcharts₁ p.A₁ p.B₀ p.S₀
    p.hcharts₀ p.A₀ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.matched
    (Gluing.capRadius (Lcap n))
  rw [hf] at f₁
  rw [hc] at c₁
  unfold scalarDD flat₁ flat₀ mcap₁ mcap₀ fibreDiff baseDiff
  linarith

/-- **C3 of a pair ⟺ its scalar double difference tends to 0**, for any cap lengths. -/
theorem c3_iff_scalarDD [ConnectedSpace X₁] [ConnectedSpace X₀] (Lcap : ℕ → ℝ) :
    p.C3 ↔ Tendsto (scalarDD p Lcap) atTop (𝓝 0) := by
  rw [c3_iff_fibreDiff]
  have he : scalarDD p Lcap = fun n => fibreDiff p n - baseDiff p :=
    funext (scalarDD_eq p Lcap)
  rw [he]
  constructor
  · intro h
    simpa using h.sub_const (baseDiff p)
  · intro h
    simpa using h.add_const (baseDiff p)

/-- C3 from the scalar double difference (direction used by the plan). -/
theorem c3_of_scalarDD [ConnectedSpace X₁] [ConnectedSpace X₀] (Lcap : ℕ → ℝ)
    (h : Tendsto (scalarDD p Lcap) atTop (𝓝 0)) : p.C3 :=
  (c3_iff_scalarDD p Lcap).2 h

end Pair

/-! ### The scalar gate on a supply -/

/-- **`GluingGateScalarMatched`**: the scalar analogue of `GluingGateMatched`: for every
supplied pair, cap lengths `Lcap n` and the limit `hdd` of the scalar double difference
(flat-neck fibres minus matched capped bases, structure constants `c = log det*Δ − log vol`). -/
structure GluingGateScalarMatched (S : SupplyOfPairs) where
  Lcap : ℕ → ℕ → ℝ
  hdd : ∀ n, Tendsto (scalarDD (S.geom n).pair (Lcap n)) atTop (𝓝 0)

/-- **C2 from the scalar gate.** -/
def citedJoLuOnPairs_of_scalarGate (S : SupplyOfPairs) (G : GluingGateScalarMatched S) :
    CitedJoLuOnPairs S :=
  ⟨fun n => c3_of_scalarDD (S.geom n).pair (G.Lcap n) (G.hdd n)⟩

/-- **The scalar gate from C2**, with *any* prescribed cap lengths. -/
def scalarGate_of_citedJoLuOnPairs (S : SupplyOfPairs) (Jo : CitedJoLuOnPairs S)
    (Lcap : ℕ → ℕ → ℝ) : GluingGateScalarMatched S :=
  ⟨Lcap, fun n => (c3_iff_scalarDD (S.geom n).pair (Lcap n)).1 (Jo.c3 n)⟩

/-- **C2 is exactly the scalar matched gate** (no loss in either direction). -/
theorem citedJoLuOnPairs_iff_scalarGate (S : SupplyOfPairs) :
    Nonempty (CitedJoLuOnPairs S) ↔ Nonempty (GluingGateScalarMatched S) :=
  ⟨fun ⟨Jo⟩ => ⟨scalarGate_of_citedJoLuOnPairs S Jo fun _ _ => 0⟩,
    fun ⟨G⟩ => ⟨citedJoLuOnPairs_of_scalarGate S G⟩⟩

/-- **Milestone M0v6 with C2 replaced by the scalar matched gate.** -/
theorem jorgenson_theorem_3_13_M0v6_scalarGate (hL : LiftBilinearMarkedR)
    (hD : CitedDeligne) (Gs : GluingGateScalarMatched (towerSupply3 hL))
    (T : CitedThetaEvV3 (towerSupply3 hL) (towerFayBaseDataEv3 hL))
    (hG : GluingGateMatched (towerSupply3 hL)) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  ForwardJorgensonM0v6.jorgenson_theorem_3_13_M0v6 hL hD
    (citedJoLuOnPairs_of_scalarGate (towerSupply3 hL) Gs) T hG X hX

end ArithCoh.Jorgenson.JoLu
