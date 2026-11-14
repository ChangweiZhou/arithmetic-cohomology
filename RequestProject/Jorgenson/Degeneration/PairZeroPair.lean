module

public import RequestProject.Jorgenson.Degeneration.PairZeroP1Metric
public import RequestProject.Jorgenson.Degeneration.PairZeroTorus

/-!
# An inhabitant of `GeometricPairData 0`: the (2,1) pair (flat torus, P¹)

Satisfiability test for M0 (`docs/Jorgenson/M0_REVIEW.md`, review item 4).

## The pair

* **Member 1** (genus-1 base `X₁ = FlatTorus`, plumbed to genus 2): the marked rectangular flat
  torus with `b = 1`, charted space `torusChartedSpace 1` (`pzCS`), marked charts `torusBase 1`,
  atlas `torusBaseAtlas 1` (marked indices `markedFirst`, `markedSecond`, `he = rfl`), background
  metric `torusBaseMetric 1` (flat `|dW|²`, weight `ε²` in the marked charts), spin structure
  `torusMarkedSpin 1 ε δ` (flat spin line of the character `(ε, δ)`);
* **Member 0** (genus-0 base `X₀ = ProjLine`, plumbed to genus 1): `tateBase`, `tateP1Atlas`
  (indices `tateE1`, `tateE2`), spin `tateP1Spin` (O(−1)), background metric
  `p1DiskBaseMetric (4ε²)`, which is `ε² |dzₖ|²` on both marked unit disks;
* `τ` arbitrary with `τ n → 0`; characteristics arbitrary (marking data).

`MatchedMarkedDisks` holds because both background metrics have the constant weight `ε²` on the
closed unit disks of the marked charts (`pairZeroAt_matched` is the field proof).

* `pairZeroAt ε δ τ hτ …`: the general `GeometricOneNodePair FlatTorus ProjLine Unit Empty`;
* `pairZeroPair`: the concrete one with the even spin structure `(ε, δ) = (true, true)`,
  `τ = (torusSeeds 1).parameter` (so `hτ₁` holds with `k₁ = 0`), zero base characteristics and
  fibre characteristics `Sum.elim base 0` (`CharacteristicMatching`, `ZeroBaseCharacteristic`);
* **`pairZero : GeometricPairData 0`**.

## Fay data (partial)

`pairZero_N₁ = torusSeeds 1`, `pairZero_P₁ = torusBPeriods 1 (1/2)`, `pairZero_hτ₁` (`k₁ = 0`)
and the Thm 2.4 inputs `pairZero_thm24₁` are the member-1 fields of `FayPairData pairZero` that
can be filled. See the report for the remaining fields.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.GeometricPair

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

/-- The complex structure of the genus-1 base (`b = 1`). -/
abbrev pzCS : ChartedSpace ℂ FlatTorus := torusChartedSpace 1 one_pos

attribute [local instance] pzCS

theorem pzMan : IsManifold complexModel ∞ FlatTorus := torusIsManifold 1 one_pos

attribute [local instance] pzMan

/-- The P¹ disk constant: `4ε²`, so that the P¹ weight in the marked charts is `ε²`. -/
def pzC : ℝ := 4 * Complex.normSq (eps 1 : ℂ)

theorem pzC_pos : 0 < pzC := by
  unfold pzC
  have := Complex.normSq_pos.mpr (eps_ne_zero 1 one_pos)
  positivity

theorem pzC_div_four : pzC / 4 = Complex.normSq (eps 1 : ℂ) := by unfold pzC; ring

/-- The P¹ background metric of the pair. -/
abbrev pzA₀ : AtlasMetric (baseMetricChart (X := ProjLine)) := p1DiskBaseMetric pzC pzC_pos

/-- The torus background metric of the pair. -/
abbrev pzA₁ : AtlasMetric (baseMetricChart (X := FlatTorus)) := torusBaseMetric 1 one_pos

/-- **Isometric collars** for the (torus, P¹) bases. -/
theorem pairZero_matched :
    CitedInputs.MatchedMarkedDisks (torusBase 1 one_pos) (torusBaseAtlas_mem 1 one_pos markedFirst)
      (torusBaseAtlas_mem 1 one_pos markedSecond) pzA₁
      tateBase tateBase_first_mem tateBase_second_mem pzA₀ := by
  intro z hz
  exact ⟨(torusBaseMetric_first 1 one_pos ((torusBase 1 one_pos).first_disk hz)).trans
      ((p1DiskBaseMetric_first pzC pzC_pos hz).trans pzC_div_four).symm,
    (torusBaseMetric_second 1 one_pos ((torusBase 1 one_pos).second_disk hz)).trans
      ((p1DiskBaseMetric_second pzC pzC_pos hz).trans pzC_div_four).symm⟩

/-- **The (2,1) geometric pair** (flat torus with spin character `(ε, δ)`, P¹), for any common
parameters `τ → 0` and any characteristics. -/
def pairZeroAt (ε δ : Bool) (τ : ℕ → Parameter)
    (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0))
    (α₁ β₁ : Unit → ℝ) (fα₁ fβ₁ : Unit ⊕ Unit → ℝ) (fα₀ fβ₀ : Empty ⊕ Unit → ℝ) :
    GeometricOneNodePair FlatTorus ProjLine Unit Empty where
  B₁ := torusBase 1 one_pos
  S₁ := torusBaseAtlas 1 one_pos
  hcharts₁ := torusBaseAtlas_mem 1 one_pos
  e₁₁ := markedFirst
  e₂₁ := markedSecond
  he₁₁ := rfl
  he₂₁ := rfl
  A₁ := pzA₁
  Q₁ := torusMarkedSpin 1 one_pos ε δ
  baseα₁ := α₁
  baseβ₁ := β₁
  fibreα₁ := fα₁
  fibreβ₁ := fβ₁
  B₀ := tateBase
  S₀ := tateP1Atlas
  hcharts₀ := tateP1_hcharts
  e₁₀ := tateE1
  e₂₀ := tateE2
  he₁₀ := tateP1_he₁
  he₂₀ := tateP1_he₂
  A₀ := pzA₀
  Q₀ := tateP1Spin
  baseα₀ := fun e => e.elim
  baseβ₀ := fun e => e.elim
  fibreα₀ := fα₀
  fibreβ₀ := fβ₀
  τ := τ
  τ_tendsto := hτ
  matched := pairZero_matched

/-- The common parameters: those of the torus seed collection (`k₁ = 0`). -/
def pairZeroTau : ℕ → Parameter := (torusSeeds 1 one_pos).parameter

theorem pairZeroTau_tendsto : Tendsto (fun n => (pairZeroTau n).value) atTop (𝓝 0) :=
  sequenceParameter_tendsto (torusSeeds 1 one_pos).fixed

/-- **The concrete (2,1) pair**: even spin structure `(true, true)` on the torus, `O(−1)` on P¹,
zero base characteristics, fibre characteristics extended by `0`. -/
def pairZeroPair : GeometricOneNodePair FlatTorus ProjLine Unit Empty :=
  pairZeroAt true true pairZeroTau pairZeroTau_tendsto 0 0 (Sum.elim 0 0) (Sum.elim 0 0)
    (Sum.elim (fun e => e.elim) 0) (Sum.elim (fun e => e.elim) 0)

theorem pairZeroPair_characteristicMatching : pairZeroPair.CharacteristicMatching := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> (funext x; rcases x with e | u; exact e.elim; rfl)

theorem pairZeroPair_zeroBaseCharacteristic : pairZeroPair.ZeroBaseCharacteristic := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> (funext e; exact e.elim)

/-- **`GeometricPairData 0` is inhabited**: the (genus 2, genus 1) pair over the bases
(flat torus, P¹). -/
def pairZero : ArithCoh.Jorgenson.ForwardJorgensonM0.GeometricPairData 0 where
  X₁ := FlatTorus
  X₀ := ProjLine
  ι₁ := Unit
  ι₀ := Empty
  pair := pairZeroPair
  card₁ := rfl
  card₀ := rfl

/-! ### The member-1 Fay data -/

/-- `N₁`: Codex's normalized seed collection on the marked torus. -/
def pairZero_N₁ : NormalizedSeedCollection (ι := pairZero.ι₁) pairZero.pair.B₁ pairZero.pair.S₁
    pairZero.pair.e₁₁ pairZero.pair.e₂₁ :=
  torusSeeds 1 one_pos

theorem pairZero_hr₁ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
theorem pairZero_hr1₁ : (1 / 2 : ℝ) < 1 := by norm_num

/-- `P₁`: the fixed B-period data on the marked torus (`r₁ = 1/2`). -/
def pairZero_P₁ : FixedBPeriodData pairZero_N₁ (1 / 2) pairZero_hr₁ pairZero_hr1₁ :=
  torusBPeriods 1 one_pos (1 / 2) pairZero_hr₁ pairZero_hr1₁

/-- `hτ₁` with `k₁ = 0`. -/
theorem pairZero_hτ₁ : ∀ m, pairZero_N₁.parameter (m + 0) = pairZero.pair.τ m := fun _ => rfl

/-- The Theorem 2.4 inputs of member 1: the old period matrix is `(i)`, `Im > 0`, `θ ≠ 0`. -/
theorem pairZero_thm24₁ :
    pairZero_P₁.oldPeriodMatrix = Ωt 1 ∧
      (∀ x : Unit → ℝ, x ≠ 0 →
        0 < ArithCoh.Jorgenson.Theta.quad (ArithCoh.Jorgenson.Theta.imMat pairZero_P₁.oldPeriodMatrix) x) ∧
      0 < ArithCoh.Jorgenson.Theta.thetaNormSq pairZero_P₁.oldPeriodMatrix :=
  ⟨oldPeriodMatrix_eq 1 one_pos _ _ _, torus_hpos 1 one_pos _ _ _, torus_htheta 1 one_pos _ _ _⟩

/-! ### The trivial member-0 fields (genus 0, `ι₀ = Empty`)

Whatever `N₀`, `P₀`, `mB₀` are eventually supplied, the period-matrix, spin-characteristic and
base-characteristic fields of member 0 hold trivially (all index types are empty). -/

open ArithCoh.Jorgenson.ThetaBridge in
theorem pairZero_hΩ₀ (N₀ : NormalizedSeedCollection (ι := pairZero.ι₀) pairZero.pair.B₀
      pairZero.pair.S₀ pairZero.pair.e₁₀ pairZero.pair.e₂₀)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₀ : FixedBPeriodData N₀ r hr hr1)
    (mB₀ : ArithCoh.Theta.SymplecticMarking pairZero.pair.S₀ pairZero.ι₀) :
    P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix pairZero.pair.S₀ mB₀ := by
  funext i; exact i.elim

open ArithCoh.Jorgenson.ThetaBridge in
theorem pairZero_hε₀ (mB₀ : ArithCoh.Theta.SymplecticMarking pairZero.pair.S₀ pairZero.ι₀) :
    ArithCoh.Theta.IsSpinCharacteristic pairZero.pair.S₀ mB₀ (spinCocycle pairZero.pair.Q₀)
      (spinData_spinCocycle pairZero.pair.Q₀) (0 : ArithCoh.Theta.HalfChar pairZero.ι₀) :=
  Prod.ext (funext fun i => i.elim) (funext fun i => i.elim)

theorem pairZero_hb₀ :
    pairZero.pair.baseα₀ =
        (fun i => ((((0 : ArithCoh.Theta.HalfChar pairZero.ι₀).1 i).val : ℝ)) / 2) ∧
      pairZero.pair.baseβ₀ =
        (fun i => ((((0 : ArithCoh.Theta.HalfChar pairZero.ι₀).2 i).val : ℝ)) / 2) :=
  ⟨funext fun i => i.elim, funext fun i => i.elim⟩

/-- **`LowGenusModels.p1B₀` holds for this pair**, for any member-0 Fay data `N₀`, `P₀`: the
genus-0 base is literally `baseSurface tateP1Atlas tateP1Spin tateP1_hcharts A₀ Ω α β`. -/
theorem pairZero_p1Model (N₀ : NormalizedSeedCollection (ι := pairZero.ι₀) pairZero.pair.B₀
      pairZero.pair.S₀ pairZero.pair.e₁₀ pairZero.pair.e₂₀)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₀ : FixedBPeriodData N₀ r hr hr1) :
    ArithCoh.Jorgenson.ForwardJorgensonM0.P1Model (pairZero.pair.base₀ N₀ P₀) :=
  ⟨pzA₀, Empty, inferInstance, inferInstance, inferInstance, _, _, _, rfl⟩

end ArithCoh.Jorgenson.Degeneration.PairZero
