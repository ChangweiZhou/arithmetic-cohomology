module

public import RequestProject.Jorgenson.Degeneration.PairOnePair
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesRealize
public import RequestProject.Jorgenson.ForwardJorgensonM0v2PairZero

/-!
# Fay data of the (3,2) pair `pairOneSync τs N₁`, and its genus-1 model clause

## Member 0 (genus-1 base: the marked flat torus) — reused from the (2,1) pair

Member 0 of `pairOneSync τs N₁` is literally member 1 of `pairZeroSync pairZeroN₀`
(`PairOnePair.pairOneAt_member₀`). Hence all member-0 fields of `FayPairDataEv` are the member-1
fields of pair 0: `N₀ = pzN₁` (torus seeds), `P₀ = pzP₁` (`r₀ = 1/2`), `mB₀ = pzMB₁`,
`hΩ₀ = syncHΩ₁`, `ε₀ = 0`, `hε₀ = syncHε₁`, `hb₀ = syncHb₁`, `k₀ = p1SyncK₀ N₁`,
`hτ₀ = pairOneSync_hτ₀`; and the eventual fibre markings `I₀` of pair 1 are *the same
proposition* as the eventual fibre markings `I₁` of pair 0 (`pairOneCore_I₀Prop_iff`, `Iff.rfl`),
so they follow from the two residual genus-2 analytic statements of pair 0
(`pairOneCore_I₀Prop_of_area_lattice`: `PZ1AreaBasis`, `PZ1LatticePeriods`, eventually).

## Member 1 (genus-2 base: the plumbed torus) — the input record

`PairOneGenusTwoFay τs` collects the member-1 Fay fields that concern only the genus-2 base
(seed collection `N₁`, fixed B-period data `P₁`, marking `mB₁`, `hΩ₁`, `ε₁`, `hε₁`, `hb₁`).
Given it, `pairOneCore D : FayPairDataEvCore (pairOneSync τs D.N₁)` (with `k₁ = p1SyncK₁`,
`hτ₁ = pairOneSync_hτ₁`) and `pairOneFay D h₁ h₀ : FayPairDataEv (pairOneSync τs D.N₁)` for
proofs of the two eventual fibre-marking fields.

## Genus-1 model clause (`LowGenusModelsOnTargets.tate32B₀`)

`pairOne_base₀_genusOneModel`: the genus-1 base of the (3,2) pair is a marked flat torus
(`GenusOneModel`), for every member-0 Fay data with fixed period matrix `(i)`; in particular for
the Fay data `pairOneFay D h₁ h₀` (`pairOneFay_tate32B₀`).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

attribute [local instance] pzCS pzMan p1CS p1Man

/-- **The member-1 (genus-2 base) Fay fields of the (3,2) pair**: a normalized seed collection
on the plumbed torus with its two new marked charts, fixed B-period data, a base marking with
period matrix `P₁.oldPeriodMatrix`, and the base spin characteristic (which is `0` by `hb₁`,
the base characteristic of the pair being `0`). -/
structure PairOneGenusTwoFay (τs : Parameter) where
  r₁ : ℝ
  hr₁ : 1 / 4 < r₁
  hr1₁ : r₁ < 1
  N₁ : P1Seeds τs
  P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁
  mB₁ : ArithCoh.Theta.SymplecticMarking (p1S₁ τs) (Unit ⊕ Unit)
  hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix (p1S₁ τs) mB₁
  ε₁ : ArithCoh.Theta.HalfChar (Unit ⊕ Unit)
  hε₁ : ArithCoh.Theta.IsSpinCharacteristic (p1S₁ τs) mB₁ (spinCocycle (p1Q₁ τs))
    (spinData_spinCocycle (p1Q₁ τs)) ε₁
  hb₁ : (0 : Unit ⊕ Unit → ℝ) = (fun i => ((ε₁.1 i).val : ℝ) / 2) ∧
    (0 : Unit ⊕ Unit → ℝ) = (fun i => ((ε₁.2 i).val : ℝ) / 2)

variable {τs : Parameter}

/-- **Every field of `FayPairDataEv (pairOneSync τs D.N₁)` except `I₁`, `I₀`.** Member 0 is
pair 0's member-1 data. -/
def pairOneCore (D : PairOneGenusTwoFay τs) : FayPairDataEvCore (pairOneSync τs D.N₁) where
  r₁ := D.r₁
  hr₁ := D.hr₁
  hr1₁ := D.hr1₁
  N₁ := D.N₁
  P₁ := D.P₁
  k₁ := p1SyncK₁ D.N₁
  hτ₁ := pairOneSync_hτ₁ τs D.N₁
  mB₁ := D.mB₁
  hΩ₁ := D.hΩ₁
  ε₁ := D.ε₁
  hε₁ := D.hε₁
  hb₁ := D.hb₁
  r₀ := 1 / 2
  hr₀ := pairZero_hr₁
  hr1₀ := pairZero_hr1₁
  N₀ := pzN₁
  P₀ := pzP₁
  k₀ := p1SyncK₀ D.N₁
  hτ₀ := pairOneSync_hτ₀ τs D.N₁
  mB₀ := pzMB₁
  hΩ₀ := syncHΩ₁ pairZeroN₀
  ε₀ := syncε₁ pairZeroN₀
  hε₀ := syncHε₁ pairZeroN₀
  hb₀ := syncHb₁ pairZeroN₀

theorem pairOneCore_N₀ (D : PairOneGenusTwoFay τs) : (pairOneCore D).N₀ = pzN₁ := rfl
theorem pairOneCore_P₀ (D : PairOneGenusTwoFay τs) : (pairOneCore D).P₀ = pzP₁ := rfl

/-- **The member-0 fibre markings of pair 1 are the member-1 fibre markings of pair 0.** -/
theorem pairOneCore_I₀Prop_iff (D : PairOneGenusTwoFay τs) :
    (pairOneCore D).I₀Prop ↔ pairZeroSyncFayCore.I₁Prop := Iff.rfl

/-- **`I₀` of pair 1 from the two residual genus-2 analytic statements of pair 0.** -/
theorem pairOneCore_I₀Prop_of_area_lattice (D : PairOneGenusTwoFay τs)
    (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m) (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) :
    (pairOneCore D).I₀Prop :=
  (pairOneCore_I₀Prop_iff D).mpr (pairZeroSyncFayCore_I₁Prop_of_area_lattice hβ hγ)

/-- **`FayPairDataEv` of the (3,2) pair** from the genus-2 base data and the two eventual fibre
markings. -/
def pairOneFay (D : PairOneGenusTwoFay τs) (h₁ : (pairOneCore D).I₁Prop)
    (h₀ : (pairOneCore D).I₀Prop) : FayPairDataEv (pairOneSync τs D.N₁) :=
  (pairOneCore D).toEv h₁ h₀

/-- The same with `I₀` discharged by pair 0's residual analytic statements. -/
def pairOneFay_of_area_lattice (D : PairOneGenusTwoFay τs) (h₁ : (pairOneCore D).I₁Prop)
    (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m) (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) :
    FayPairDataEv (pairOneSync τs D.N₁) :=
  pairOneFay D h₁ (pairOneCore_I₀Prop_of_area_lattice D hβ hγ)

/-! ### The genus-1 model clause -/

variable (τs)

/-- **The genus-1 base of the (3,2) pair is a genus-one model** (marked flat torus, kind
`.diagonal`), whenever the member-0 fixed period matrix is `(i)`. -/
theorem pairOne_base₀_genusOneModel (N₁ : P1Seeds τs)
    (N₀ : NormalizedSeedCollection (ι := (pairOneSync τs N₁).ι₀) (pairOneSync τs N₁).pair.B₀
      (pairOneSync τs N₁).pair.S₀ (pairOneSync τs N₁).pair.e₁₀ (pairOneSync τs N₁).pair.e₂₀)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₀ : FixedBPeriodData N₀ r hr hr1)
    (hP : P₀.oldPeriodMatrix = Ωt 1) :
    GenusOneModel ((pairOneSync τs N₁).pair.base₀ N₀ P₀) :=
  pairZero_base₁_genusOneModel N₀ P₀ hP

variable {τs}

/-- **`tate32B₀` for the Fay data `pairOneFay`.** -/
theorem pairOneFay_tate32B₀ (D : PairOneGenusTwoFay τs) (h₁ : (pairOneCore D).I₁Prop)
    (h₀ : (pairOneCore D).I₀Prop) :
    GenusOneModel ((pairOneSync τs D.N₁).pair.base₀ (pairOneFay D h₁ h₀).N₀
      (pairOneFay D h₁ h₀).P₀) :=
  pairOne_base₀_genusOneModel τs D.N₁ pzN₁ pzP₁ pairZero_thm24₁.1

/-- **The Fay data of pair 1 exist** as soon as the genus-2 base data, the genus-3 fibre markings
`I₁`, and pair 0's residual genus-2 analytic statements are supplied. -/
theorem pairOne_fay_of (D : PairOneGenusTwoFay τs) (h₁ : (pairOneCore D).I₁Prop)
    (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m) (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) :
    Nonempty (FayPairDataEv (pairOneSync τs D.N₁)) :=
  ⟨pairOneFay_of_area_lattice D h₁ hβ hγ⟩

end ArithCoh.Jorgenson.Degeneration.PairOne
