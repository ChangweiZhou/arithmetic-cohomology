module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorusSpin
public import RequestProject.Jorgenson.Degeneration.PairZeroP1Forms

/-!
# Fay fields of the pair-0 inhabitant `pairZero`

## Member 1 (genus-1 base: the marked flat torus, `b = 1`, spin `(true, true)`)

All marking fields of `FayPairDataEv pairZero` for member 1 except the eventual fibre markings
`I₁`:
* `pairZeroMB₁ : SymplecticMarking pairZero.pair.S₁ pairZero.ι₁` (A-loop `Im W = 1/4`, B-loop
  `Re W = 1/4`; Riemann bilinear identities and generation proved);
* `pairZeroHΩ₁ : pairZero_P₁.oldPeriodMatrix = periodMatrix S₁ pairZeroMB₁` (both are `(i)`);
* `pairZeroε₁ = 0`, `pairZeroHε₁` (the spin quadratic form vanishes on both loops),
  `pairZeroHb₁` (the base characteristics of `pairZero` are `0 = ε₁ / 2`);
* `pairZeroGenus₁`: `genus S₁ = card ι₁ = 1`.

## Member 0 (P¹, `ι₀ = Empty`)

`pairZero_mB₀`, `pairZero_hε₀`, `pairZero_hb₀`, `pairZero_hΩ₀` are in `PairZeroP1Forms` /
`PairZeroPair`. The common-parameter field `hτ₀` is **not satisfiable from the given data in
general**: `pairZero_hτ₀_iff` shows that, for any member-0 seed collection `N₀`, a shift `k₀` with
`N₀.parameter (m + k₀) = pairZero.pair.τ m` exists iff
`commonCutoff R₀ ≤ commonCutoff R₁`, where `R₀`, `R₁` are the sewing regions of `N₀` and
of `torusSeeds 1` and `commonCutoff` is a `Classical.choose`; neither inequality is provable.
`pairZeroSync N₀` re-chooses the common parameters `τ` (as a tail of the torus parameters) so that
`hτ₁` and `hτ₀` both hold (`pairZeroSync_hτ₁`, `pairZeroSync_hτ₀`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

/-! ### Member 1 -/

/-- **`mB₁`**: the symplectic marking of the genus-1 base of `pairZero`. -/
def pairZeroMB₁ : ArithCoh.Theta.SymplecticMarking pairZero.pair.S₁ pairZero.ι₁ :=
  torusMarking 1 one_pos (torusAreaIdentity 1 one_pos)

/-- **`hΩ₁`**. -/
theorem pairZeroHΩ₁ :
    pairZero_P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix pairZero.pair.S₁ pairZeroMB₁ :=
  pairZero_thm24₁.1.trans (torusMarking_periodMatrix 1 one_pos (torusAreaIdentity 1 one_pos)).symm

/-- **`ε₁`**: the (even) spin characteristic is `0`. -/
def pairZeroε₁ : ArithCoh.Theta.HalfChar pairZero.ι₁ := 0

/-- **`hε₁`**: `0` is the spin characteristic of `torusMarkedSpin 1 true true` w.r.t. `mB₁`. -/
theorem pairZeroHε₁ :
    ArithCoh.Theta.IsSpinCharacteristic pairZero.pair.S₁ pairZeroMB₁ (spinCocycle pairZero.pair.Q₁)
      (spinData_spinCocycle pairZero.pair.Q₁) pairZeroε₁ := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (torusALoop_spinQuadratic 1 one_pos).symm
  · exact (torusBLoop_spinQuadratic 1 one_pos).symm

/-- **`hb₁`**. -/
theorem pairZeroHb₁ :
    pairZero.pair.baseα₁ = (fun i => ((pairZeroε₁.1 i).val : ℝ) / 2) ∧
      pairZero.pair.baseβ₁ = (fun i => ((pairZeroε₁.2 i).val : ℝ) / 2) := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> simp [pairZeroε₁] <;> rfl

/-- `genus S₁ = card ι₁` for `mB₁` (`= 1`). -/
theorem pairZeroGenus₁ :
    ArithCoh.Theta.genus pairZero.pair.S₁ = Fintype.card pairZero.ι₁ :=
  pairZero_genus₁

/-! ### Member 0: the common-parameter obstruction -/

theorem parameter_eq_iff {τ σ : Parameter} : τ = σ ↔ τ.value = σ.value := by
  refine ⟨congrArg _, fun h => ?_⟩
  cases τ; cases σ
  simp only at h
  subst h
  rfl

theorem parameterValue_injective : Function.Injective parameterValue := by
  intro n m h
  unfold parameterValue at h
  rw [one_div, one_div, inv_inj, add_left_inj] at h
  exact_mod_cast h

/-- The sewing regions of a seed collection. -/
def nseedRegions {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type}
    [TopologicalSpace X] [T2Space X] {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
    (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂) : ι ⊕ Unit → SewingRegion :=
  fun i => (N.fixed i).sewingRegion

theorem nseed_parameter_value {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type}
    [TopologicalSpace X] [T2Space X] {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
    (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂) (n : ℕ) :
    (N.parameter n).value =
      parameterValue (n + commonCutoff (nseedRegions N)) := rfl

/-- **The `hτ₀` obstruction**: for any member-0 seed collection `N₀` and shift `k`, the field
`hτ₀` holds iff `k + commonCutoff R₀ = commonCutoff R₁`. -/
theorem pairZero_hτ₀_iff
    (N₀ : NormalizedSeedCollection (ι := pairZero.ι₀) pairZero.pair.B₀ pairZero.pair.S₀
      pairZero.pair.e₁₀ pairZero.pair.e₂₀) (k : ℕ) :
    (∀ m, N₀.parameter (m + k) = pairZero.pair.τ m) ↔
      k + commonCutoff (nseedRegions N₀) = commonCutoff (nseedRegions pairZero_N₁) := by
  have hτ : ∀ m, (pairZero.pair.τ m).value =
      parameterValue (m + commonCutoff (nseedRegions pairZero_N₁)) := fun m => rfl
  constructor
  · intro h
    have h0 := congrArg Parameter.value (h 0)
    rw [nseed_parameter_value, hτ] at h0
    have := parameterValue_injective h0
    omega
  · intro h m
    rw [parameter_eq_iff, nseed_parameter_value, hτ]
    congr 1
    omega

theorem pairZero_exists_hτ₀_iff
    (N₀ : NormalizedSeedCollection (ι := pairZero.ι₀) pairZero.pair.B₀ pairZero.pair.S₀
      pairZero.pair.e₁₀ pairZero.pair.e₂₀) :
    (∃ k, ∀ m, N₀.parameter (m + k) = pairZero.pair.τ m) ↔
      commonCutoff (nseedRegions N₀) ≤ commonCutoff (nseedRegions pairZero_N₁) := by
  simp only [pairZero_hτ₀_iff]
  constructor
  · rintro ⟨k, hk⟩; omega
  · intro h; exact ⟨_, Nat.sub_add_cancel h⟩

/-! ### The synchronized pair -/

attribute [local instance] pzCS pzMan

/-- The synchronized cutoff `max c₀ c₁`. -/
def syncCutoff
    (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
      Plumbing.TatePlumbing.tateP1Atlas
      Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2) : ℕ :=
  max (commonCutoff (nseedRegions N₀)) (commonCutoff (nseedRegions pairZero_N₁))

/-- The synchronized common parameters: a tail of the torus parameters. -/
def syncTau
    (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
      Plumbing.TatePlumbing.tateP1Atlas
      Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2) (n : ℕ) : Parameter :=
  pairZero_N₁.parameter (n + (syncCutoff N₀ - commonCutoff (nseedRegions pairZero_N₁)))

theorem syncTau_tendsto
    (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
      Plumbing.TatePlumbing.tateP1Atlas
      Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2) :
    Tendsto (fun n => (syncTau N₀ n).value) atTop (𝓝 0) :=
  (sequenceParameter_tendsto pairZero_N₁.fixed).comp (tendsto_add_atTop_nat _)

/-- **The synchronized (2,1) pair**: as `pairZero`, with common parameters `syncTau N₀`. -/
def pairZeroSync
    (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
      Plumbing.TatePlumbing.tateP1Atlas
      Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2) :
    ArithCoh.Jorgenson.ForwardJorgensonM0.GeometricPairData 0 where
  X₁ := FlatTorus
  X₀ := ProjLine
  ι₁ := Unit
  ι₀ := Empty
  pair := pairZeroAt true true (syncTau N₀) (syncTau_tendsto N₀) 0 0 (Sum.elim 0 0) (Sum.elim 0 0)
    (Sum.elim (fun e => e.elim) 0) (Sum.elim (fun e => e.elim) 0)
  card₁ := rfl
  card₀ := rfl

theorem pairZeroSync_hτ₁
    (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
      Plumbing.TatePlumbing.tateP1Atlas
      Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2) :
    ∀ m, pairZero_N₁.parameter (m + (syncCutoff N₀ - commonCutoff (nseedRegions pairZero_N₁))) =
      (pairZeroSync N₀).pair.τ m := fun _ => rfl

theorem pairZeroSync_hτ₀
    (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
      Plumbing.TatePlumbing.tateP1Atlas
      Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2) :
    ∀ m, N₀.parameter (m + (syncCutoff N₀ - commonCutoff (nseedRegions N₀))) =
      (pairZeroSync N₀).pair.τ m := by
  intro m
  rw [parameter_eq_iff]
  change (N₀.parameter _).value = (pairZero_N₁.parameter _).value
  rw [nseed_parameter_value, nseed_parameter_value]
  congr 1
  have h0 := le_max_left (commonCutoff (nseedRegions N₀)) (commonCutoff (nseedRegions pairZero_N₁))
  have h1 := le_max_right (commonCutoff (nseedRegions N₀)) (commonCutoff (nseedRegions pairZero_N₁))
  simp only [syncCutoff] at h0 h1 ⊢
  omega

end ArithCoh.Jorgenson.Degeneration.PairZero
