module

public import RequestProject.Jorgenson.Degeneration.PairZeroP1Seed
public import RequestProject.Jorgenson.ForwardJorgensonM0v2

/-!
# Fay data of the synchronized (2,1) pair `pairZeroSync pairZeroN₀`

## Generic reduction

`FayPairDataEvCore G`: all fields of `FayPairDataEv G` **except** the eventual fibre markings
`I₁`, `I₀`. `FayPairDataEvCore.I₁Prop C`, `I₀Prop C` are exactly the types of those two fields
(for the data of `C`), `FayPairDataEvCore.toEv C h₁ h₀ : FayPairDataEv G`, and
`nonempty_fayPairDataEv_iff : Nonempty (FayPairDataEv G) ↔ ∃ C, C.I₁Prop ∧ C.I₀Prop`.

## The synchronized pair

For an arbitrary member-0 seed collection `N₀` and B-period data `P₀`:
* member 1: `syncMB₁`, `syncHΩ₁`, `syncε₁`, `syncHε₁`, `syncHb₁`, `syncGenus₁`
  (the fields of `PairZeroFay` restated for `pairZeroSync N₀`), `k₁`, `hτ₁ = pairZeroSync_hτ₁`;
* member 0: `syncMB₀ = tateP1EmptyMarking`, `syncHΩ₀`, `syncHε₀`, `syncHb₀`, `syncGenus₀`,
  `k₀`, `hτ₀ = pairZeroSync_hτ₀`;
* `pairZeroSyncCore N₀ P₀ : FayPairDataEvCore (pairZeroSync N₀)`.

With the constructed seeds of `PairZeroP1Seed`:
* **`pairZeroSyncFayCore : FayPairDataEvCore (pairZeroSync pairZeroN₀)`** (`r₀ = r₁ = 1/2`);
* **`pairZeroSyncFay h₁ h₀ : FayPairDataEv (pairZeroSync pairZeroN₀)`** for any proofs
  `h₁ : pairZeroSyncFayCore.I₁Prop`, `h₀ : pairZeroSyncFayCore.I₀Prop` of the two eventual
  fibre-marking fields, and `pairZeroSync_fay_of_markings`.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v2

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

/-- **All fields of `FayPairDataEv G` except the eventual fibre markings `I₁`, `I₀`.** -/
structure FayPairDataEvCore {n : ℕ} (G : GeometricPairData n) where
  r₁ : ℝ
  hr₁ : 1 / 4 < r₁
  hr1₁ : r₁ < 1
  N₁ : NormalizedSeedCollection (ι := G.ι₁) G.pair.B₁ G.pair.S₁ G.pair.e₁₁ G.pair.e₂₁
  P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁
  k₁ : ℕ
  hτ₁ : ∀ m, N₁.parameter (m + k₁) = G.pair.τ m
  mB₁ : ArithCoh.Theta.SymplecticMarking G.pair.S₁ G.ι₁
  hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix G.pair.S₁ mB₁
  ε₁ : ArithCoh.Theta.HalfChar G.ι₁
  hε₁ : ArithCoh.Theta.IsSpinCharacteristic G.pair.S₁ mB₁ (spinCocycle G.pair.Q₁)
    (spinData_spinCocycle G.pair.Q₁) ε₁
  hb₁ : G.pair.baseα₁ = (fun i => ((ε₁.1 i).val : ℝ) / 2) ∧
    G.pair.baseβ₁ = (fun i => ((ε₁.2 i).val : ℝ) / 2)
  r₀ : ℝ
  hr₀ : 1 / 4 < r₀
  hr1₀ : r₀ < 1
  N₀ : NormalizedSeedCollection (ι := G.ι₀) G.pair.B₀ G.pair.S₀ G.pair.e₁₀ G.pair.e₂₀
  P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀
  k₀ : ℕ
  hτ₀ : ∀ m, N₀.parameter (m + k₀) = G.pair.τ m
  mB₀ : ArithCoh.Theta.SymplecticMarking G.pair.S₀ G.ι₀
  hΩ₀ : P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix G.pair.S₀ mB₀
  ε₀ : ArithCoh.Theta.HalfChar G.ι₀
  hε₀ : ArithCoh.Theta.IsSpinCharacteristic G.pair.S₀ mB₀ (spinCocycle G.pair.Q₀)
    (spinData_spinCocycle G.pair.Q₀) ε₀
  hb₀ : G.pair.baseα₀ = (fun i => ((ε₀.1 i).val : ℝ) / 2) ∧
    G.pair.baseβ₀ = (fun i => ((ε₀.2 i).val : ℝ) / 2)

namespace FayPairDataEvCore

variable {n : ℕ} {G : GeometricPairData n}

/-- The type of the field `FayPairDataEv.I₁` for the data of `C`. -/
def I₁Prop (C : FayPairDataEvCore G) : Prop :=
  ∀ᶠ m in atTop, ∃ I : FibreMarkingInput G.pair.hcharts₁ G.pair.he₁₁ G.pair.he₂₁ C.N₁ C.P₁ C.mB₁ m,
    G.pair.fibreα₁ = (fun j => (((I.char G.pair.Q₁).1 j).val : ℝ) / 2) ∧
    G.pair.fibreβ₁ = (fun j => (((I.char G.pair.Q₁).2 j).val : ℝ) / 2)

/-- The type of the field `FayPairDataEv.I₀` for the data of `C`. -/
def I₀Prop (C : FayPairDataEvCore G) : Prop :=
  ∀ᶠ m in atTop, ∃ I : FibreMarkingInput G.pair.hcharts₀ G.pair.he₁₀ G.pair.he₂₀ C.N₀ C.P₀ C.mB₀ m,
    G.pair.fibreα₀ = (fun j => (((I.char G.pair.Q₀).1 j).val : ℝ) / 2) ∧
    G.pair.fibreβ₀ = (fun j => (((I.char G.pair.Q₀).2 j).val : ℝ) / 2)

/-- **A core together with the two eventual fibre markings is a `FayPairDataEv`.** -/
def toEv (C : FayPairDataEvCore G) (h₁ : C.I₁Prop) (h₀ : C.I₀Prop) : FayPairDataEv G where
  r₁ := C.r₁
  hr₁ := C.hr₁
  hr1₁ := C.hr1₁
  N₁ := C.N₁
  P₁ := C.P₁
  k₁ := C.k₁
  hτ₁ := C.hτ₁
  mB₁ := C.mB₁
  hΩ₁ := C.hΩ₁
  ε₁ := C.ε₁
  hε₁ := C.hε₁
  hb₁ := C.hb₁
  I₁ := h₁
  r₀ := C.r₀
  hr₀ := C.hr₀
  hr1₀ := C.hr1₀
  N₀ := C.N₀
  P₀ := C.P₀
  k₀ := C.k₀
  hτ₀ := C.hτ₀
  mB₀ := C.mB₀
  hΩ₀ := C.hΩ₀
  ε₀ := C.ε₀
  hε₀ := C.hε₀
  hb₀ := C.hb₀
  I₀ := h₀

end FayPairDataEvCore

/-- The core of a `FayPairDataEv`. -/
def FayPairDataEv.core {n : ℕ} {G : GeometricPairData n} (D : FayPairDataEv G) :
    FayPairDataEvCore G :=
  ⟨D.r₁, D.hr₁, D.hr1₁, D.N₁, D.P₁, D.k₁, D.hτ₁, D.mB₁, D.hΩ₁, D.ε₁, D.hε₁, D.hb₁,
    D.r₀, D.hr₀, D.hr1₀, D.N₀, D.P₀, D.k₀, D.hτ₀, D.mB₀, D.hΩ₀, D.ε₀, D.hε₀, D.hb₀⟩

/-- **`FayPairDataEv G` reduces exactly to `I₁ ∧ I₀` over its core.** -/
theorem nonempty_fayPairDataEv_iff {n : ℕ} (G : GeometricPairData n) :
    Nonempty (FayPairDataEv G) ↔ ∃ C : FayPairDataEvCore G, C.I₁Prop ∧ C.I₀Prop := by
  constructor
  · rintro ⟨D⟩
    exact ⟨D.core, D.I₁, D.I₀⟩
  · rintro ⟨C, h₁, h₀⟩
    exact ⟨C.toEv h₁ h₀⟩

end ArithCoh.Jorgenson.ForwardJorgensonM0v2

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

attribute [local instance] pzCS pzMan

variable (N₀ : NormalizedSeedCollection (ι := Empty) Plumbing.TatePlumbing.tateBase
  Plumbing.TatePlumbing.tateP1Atlas
  Plumbing.TatePlumbing.tateE1 Plumbing.TatePlumbing.tateE2)

/-! ### Member 1 of `pairZeroSync N₀` -/

/-- `N₁` of the synchronized pair. -/
def syncN₁ : NormalizedSeedCollection (ι := (pairZeroSync N₀).ι₁) (pairZeroSync N₀).pair.B₁
    (pairZeroSync N₀).pair.S₁ (pairZeroSync N₀).pair.e₁₁ (pairZeroSync N₀).pair.e₂₁ :=
  pairZero_N₁

/-- `P₁` of the synchronized pair (`r₁ = 1/2`). -/
def syncP₁ : FixedBPeriodData (syncN₁ N₀) (1 / 2) pairZero_hr₁ pairZero_hr1₁ := pairZero_P₁

/-- `k₁` of the synchronized pair. -/
def syncK₁ : ℕ := syncCutoff N₀ - commonCutoff (nseedRegions pairZero_N₁)

theorem syncHτ₁ : ∀ m, (syncN₁ N₀).parameter (m + syncK₁ N₀) = (pairZeroSync N₀).pair.τ m :=
  pairZeroSync_hτ₁ N₀

/-- **`mB₁`** for `pairZeroSync N₀`. -/
def syncMB₁ : ArithCoh.Theta.SymplecticMarking (pairZeroSync N₀).pair.S₁ (pairZeroSync N₀).ι₁ :=
  pairZeroMB₁

/-- **`hΩ₁`** for `pairZeroSync N₀`. -/
theorem syncHΩ₁ :
    (syncP₁ N₀).oldPeriodMatrix =
      ArithCoh.Theta.periodMatrix (pairZeroSync N₀).pair.S₁ (syncMB₁ N₀) :=
  pairZeroHΩ₁

/-- **`ε₁`** for `pairZeroSync N₀`. -/
def syncε₁ : ArithCoh.Theta.HalfChar (pairZeroSync N₀).ι₁ := pairZeroε₁

/-- **`hε₁`** for `pairZeroSync N₀`. -/
theorem syncHε₁ :
    ArithCoh.Theta.IsSpinCharacteristic (pairZeroSync N₀).pair.S₁ (syncMB₁ N₀)
      (spinCocycle (pairZeroSync N₀).pair.Q₁) (spinData_spinCocycle (pairZeroSync N₀).pair.Q₁)
      (syncε₁ N₀) :=
  pairZeroHε₁

/-- **`hb₁`** for `pairZeroSync N₀`. -/
theorem syncHb₁ :
    (pairZeroSync N₀).pair.baseα₁ = (fun i => (((syncε₁ N₀).1 i).val : ℝ) / 2) ∧
      (pairZeroSync N₀).pair.baseβ₁ = (fun i => (((syncε₁ N₀).2 i).val : ℝ) / 2) :=
  pairZeroHb₁

/-- `genus S₁ = card ι₁` for `pairZeroSync N₀`. -/
theorem syncGenus₁ :
    ArithCoh.Theta.genus (pairZeroSync N₀).pair.S₁ = Fintype.card (pairZeroSync N₀).ι₁ :=
  pairZeroGenus₁

/-! ### Member 0 of `pairZeroSync N₀` -/

/-- `k₀` of the synchronized pair. -/
def syncK₀ : ℕ := syncCutoff N₀ - commonCutoff (nseedRegions N₀)

theorem syncHτ₀ : ∀ m, N₀.parameter (m + syncK₀ N₀) = (pairZeroSync N₀).pair.τ m :=
  pairZeroSync_hτ₀ N₀

/-- **`mB₀`** for `pairZeroSync N₀`: the empty marking of P¹. -/
def syncMB₀ : ArithCoh.Theta.SymplecticMarking (pairZeroSync N₀).pair.S₀ (pairZeroSync N₀).ι₀ :=
  tateP1EmptyMarking

/-- **`hΩ₀`** for `pairZeroSync N₀`. -/
theorem syncHΩ₀ {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₀ : FixedBPeriodData N₀ r hr hr1) :
    P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix (pairZeroSync N₀).pair.S₀ (syncMB₀ N₀) := by
  funext i; exact i.elim

/-- **`hε₀`** for `pairZeroSync N₀` (`ε₀ = 0`). -/
theorem syncHε₀ :
    ArithCoh.Theta.IsSpinCharacteristic (pairZeroSync N₀).pair.S₀ (syncMB₀ N₀)
      (spinCocycle (pairZeroSync N₀).pair.Q₀) (spinData_spinCocycle (pairZeroSync N₀).pair.Q₀)
      (0 : ArithCoh.Theta.HalfChar (pairZeroSync N₀).ι₀) :=
  Prod.ext (funext fun i => i.elim) (funext fun i => i.elim)

/-- **`hb₀`** for `pairZeroSync N₀`. -/
theorem syncHb₀ :
    (pairZeroSync N₀).pair.baseα₀ =
        (fun i => ((((0 : ArithCoh.Theta.HalfChar (pairZeroSync N₀).ι₀).1 i).val : ℝ)) / 2) ∧
      (pairZeroSync N₀).pair.baseβ₀ =
        (fun i => ((((0 : ArithCoh.Theta.HalfChar (pairZeroSync N₀).ι₀).2 i).val : ℝ)) / 2) :=
  ⟨funext fun i => i.elim, funext fun i => i.elim⟩

/-- `genus S₀ = card ι₀` (`= 0`) for `pairZeroSync N₀`. -/
theorem syncGenus₀ :
    ArithCoh.Theta.genus (pairZeroSync N₀).pair.S₀ = Fintype.card (pairZeroSync N₀).ι₀ :=
  pairZero_genus₀

/-! ### The core -/

/-- **Every field of `FayPairDataEv (pairZeroSync N₀)` except `I₁`, `I₀`**, for any member-0
B-period data `P₀`. -/
def pairZeroSyncCore {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
    (P₀ : FixedBPeriodData N₀ r hr hr1) : FayPairDataEvCore (pairZeroSync N₀) where
  r₁ := 1 / 2
  hr₁ := pairZero_hr₁
  hr1₁ := pairZero_hr1₁
  N₁ := syncN₁ N₀
  P₁ := syncP₁ N₀
  k₁ := syncK₁ N₀
  hτ₁ := syncHτ₁ N₀
  mB₁ := syncMB₁ N₀
  hΩ₁ := syncHΩ₁ N₀
  ε₁ := syncε₁ N₀
  hε₁ := syncHε₁ N₀
  hb₁ := syncHb₁ N₀
  r₀ := r
  hr₀ := hr
  hr1₀ := hr1
  N₀ := N₀
  P₀ := P₀
  k₀ := syncK₀ N₀
  hτ₀ := syncHτ₀ N₀
  mB₀ := syncMB₀ N₀
  hΩ₀ := syncHΩ₀ N₀ P₀
  ε₀ := 0
  hε₀ := syncHε₀ N₀
  hb₀ := syncHb₀ N₀

end ArithCoh.Jorgenson.Degeneration.PairZero

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.ForwardJorgensonM0v2

/-! ### With the constructed P¹ seeds -/

theorem pairZero_hr₀ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
theorem pairZero_hr1₀ : (1 / 2 : ℝ) < 1 := by norm_num

/-- **The core Fay data of `pairZeroSync pairZeroN₀`**: every field of `FayPairDataEv` except
the eventual fibre markings, with `N₀ = pairZeroN₀`, `P₀ = pairZeroP₀ (1/2)`. -/
def pairZeroSyncFayCore : FayPairDataEvCore (pairZeroSync pairZeroN₀) :=
  pairZeroSyncCore pairZeroN₀ (pairZeroP₀ (1 / 2) pairZero_hr₀ pairZero_hr1₀)

/-- **`FayPairDataEv (pairZeroSync pairZeroN₀)`** from the two eventual fibre markings. -/
def pairZeroSyncFay (h₁ : pairZeroSyncFayCore.I₁Prop) (h₀ : pairZeroSyncFayCore.I₀Prop) :
    FayPairDataEv (pairZeroSync pairZeroN₀) :=
  pairZeroSyncFayCore.toEv h₁ h₀

/-- **The reduction**: the Fay data of the synchronized pair exist as soon as the two eventual
fibre-marking fields `I₁`, `I₀` hold for `pairZeroSyncFayCore`. -/
theorem pairZeroSync_fay_of_markings :
    (pairZeroSyncFayCore.I₁Prop ∧ pairZeroSyncFayCore.I₀Prop) →
      Nonempty (FayPairDataEv (pairZeroSync pairZeroN₀)) :=
  fun h => ⟨pairZeroSyncFay h.1 h.2⟩

end ArithCoh.Jorgenson.Degeneration.PairZero
