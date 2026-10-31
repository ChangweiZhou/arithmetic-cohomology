module

public import RequestProject.Jorgenson.Degeneration.PairOneGenusTwoTransfer
public import RequestProject.Jorgenson.Degeneration.PairOneFay
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Bilinear

/-!
# The genus-2 base of the (3,2) pair is the genus-2 fibre of the (2,1) pair, with two more charts

At the parameter `p1τ m = pzN₁.parameter m` (the `m`-th parameter of the torus seeds; e.g.
`pairOne` uses `m = 0`), the genus-2 base atlas `p1S₁ (p1τ m)` of the (3,2) pair (Codex's
differential atlas of `torusAtlas4`) and the `m`-th member-1 fibre atlas `pz1Fib m` of the (2,1)
pair (Codex's differential atlas of `torusBaseAtlas`) live on the *same* space
`Fiber (torusBase 1) (p1τ m)`, and `pz1Fib m` is the sub-atlas of `p1S₁ (p1τ m)` obtained by
dropping the two reserved charts:

* `p1Emb m : (pz1Fib m).ι → (p1S₁ (p1τ m)).ι` (injective), `p1_chart`: the charts agree;
* `p1Ret m`: every chart of `p1S₁` lies in a chart of `pz1Fib m` (`p1Ret_source`: the reserved
  charts lie in the flat torus charts `torusChart (false,false)`, `torusChart (true,false)`).

Consequences (via `PairOneGenusTwoTransfer`):

* **`p1_genus : genus (p1S₁ (p1τ m)) = 2`**;
* `p1Res m : holForms (p1S₁ (p1τ m)) ≃ₗ[ℂ] holForms (pz1Fib m)` (restriction);
* the Fay forms `p1W m j` of pair 0, transported to `p1S₁`, with A-periods `δ` on the pushed
  Codex A-cycles (`p1A_W`) and B-periods `pz1Ω m` (`p1B_W`), spanning (`p1_span`);
  the period matrix is symmetric (`p1Ω_symm`, from pair 0's planar Stokes `pz1_periodSymm`);
* `p1Marking m mS`: a symplectic marking of `pz1Fib m` pushed to `p1S₁` (`subPushMarking`), with
  the same period matrix (`p1Marking_periodMatrix`);
* **`p1MarkingOf m hb hβ hγ`**: a symplectic marking of the genus-2 base `p1S₁ (p1τ m)` from
  pair 0's two residual genus-2 statements `PZ1AreaBasis m`, `PZ1LatticePeriods m` (and the neck
  slope bound `hb`, true for large `m`), with period matrix Codex's B-period matrix `pz1Ω m`
  (`p1MarkingOf_periodMatrix`).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.PairZero

attribute [local instance] pzCS pzMan

/-- The plumbing parameter: the `m`-th parameter of the torus seeds. -/
abbrev p1τ (m : ℕ) : Parameter := pzN₁.parameter m

/-- The charts of `pz1Fib m` as charts of `p1S₁ (p1τ m)`. -/
def p1Emb (m : ℕ) : (pz1Fib m).ι → (p1S₁ (p1τ m)).ι := Sum.map Sum.inl id

theorem p1Emb_injective (m : ℕ) : Function.Injective (p1Emb m) :=
  Sum.map_injective.mpr ⟨Sum.inl_injective, fun _ _ h => h⟩

theorem p1_chart (m : ℕ) (i : (pz1Fib m).ι) :
    (pz1Fib m).chart i = (p1S₁ (p1τ m)).chart (p1Emb m i) := by
  rcases i with i | i <;> rfl

/-- A chart of `pz1Fib m` containing a given chart of `p1S₁ (p1τ m)`. -/
def p1Ret (m : ℕ) : (p1S₁ (p1τ m)).ι → (pz1Fib m).ι
  | .inl (.inl i) => .inl i
  | .inl (.inr false) => .inl (.inl (false, false))
  | .inl (.inr true) => .inl (.inl (true, false))
  | .inr u => .inr u

theorem p1Ret_source (m : ℕ) (k : (p1S₁ (p1τ m)).ι) :
    ((p1S₁ (p1τ m)).chart k).source ⊆ ((pz1Fib m).chart (p1Ret m k)).source := by
  rcases k with (i | (_ | _)) | u
  · exact le_rfl
  · intro p hp
    have h1 : p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
        (.inl (.inr false))).source := hp
    rw [IteratedPlumbing.differentialChart_inl_source] at h1
    show p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
        (.inl (.inl (false, false)))).source
    rw [IteratedPlumbing.differentialChart_inl_source]
    obtain ⟨x, hx, rfl⟩ := h1
    exact ⟨x, (markedChart_source 1 one_pos hx).1, rfl⟩
  · intro p hp
    have h1 : p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
        (.inl (.inr true))).source := hp
    rw [IteratedPlumbing.differentialChart_inl_source] at h1
    show p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
        (.inl (.inl (true, false)))).source
    rw [IteratedPlumbing.differentialChart_inl_source]
    obtain ⟨x, hx, rfl⟩ := h1
    exact ⟨x, (markedChart_source 1 one_pos hx).1, rfl⟩
  · exact le_rfl

/-! ### Genus and holomorphic forms -/

/-- **The genus-2 base of the (3,2) pair has genus 2.** -/
theorem p1_genus (m : ℕ) : ArithCoh.Theta.genus (p1S₁ (p1τ m)) = 2 :=
  (sub_genus (p1_chart m)).symm.trans (pz1_genus m)

/-- Restriction of holomorphic forms from `p1S₁` to `pz1Fib m`. -/
def p1Res (m : ℕ) : ArithCoh.Theta.holForms (p1S₁ (p1τ m)) ≃ₗ[ℂ] ArithCoh.Theta.holForms (pz1Fib m) :=
  subResEquiv (p1_chart m)

/-- The Fay forms of pair 0 on the genus-2 base of the (3,2) pair. -/
def p1W (m : ℕ) (j : Unit ⊕ Unit) : ArithCoh.Theta.holForms (p1S₁ (p1τ m)) :=
  (p1Res m).symm (pz1W m j)

theorem p1Res_W (m : ℕ) (j : Unit ⊕ Unit) : p1Res m (p1W m j) = pz1W m j :=
  (p1Res m).apply_symm_apply _

/-- Codex's A-cycles of pair 0, read on `p1S₁`. -/
abbrev p1Acyc (m : ℕ) (j : Unit ⊕ Unit) := subPushChain (p1_chart m) (pz1Acyc m j)

/-- Codex's B-cycles of pair 0, read on `p1S₁`. -/
abbrev p1Bcyc (m : ℕ) (j : Unit ⊕ Unit) := subPushChain (p1_chart m) (pz1Bcyc m j)

/-- The A-period functionals on `p1S₁`. -/
abbrev p1A (m : ℕ) (j : Unit ⊕ Unit) : ArithCoh.Theta.holForms (p1S₁ (p1τ m)) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chartChainIntegral _ (p1Acyc m j)

/-- The B-period functionals on `p1S₁`. -/
abbrev p1B (m : ℕ) (j : Unit ⊕ Unit) : ArithCoh.Theta.holForms (p1S₁ (p1τ m)) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chartChainIntegral _ (p1Bcyc m j)

theorem p1A_apply (m : ℕ) (j : Unit ⊕ Unit) (f : ArithCoh.Theta.holForms (p1S₁ (p1τ m))) :
    p1A m j f = pz1A m j (p1Res m f) := rfl

theorem p1B_apply (m : ℕ) (j : Unit ⊕ Unit) (f : ArithCoh.Theta.holForms (p1S₁ (p1τ m))) :
    p1B m j f = pz1B m j (p1Res m f) := rfl

theorem p1A_W (m : ℕ) (i j : Unit ⊕ Unit) : p1A m i (p1W m j) = if i = j then 1 else 0 := by
  rw [p1A_apply, p1Res_W, pz1A_W]

theorem p1B_W (m : ℕ) (i j : Unit ⊕ Unit) : p1B m i (p1W m j) = pz1Ω m i j := by
  rw [p1B_apply, p1Res_W, pz1B_W]

/-- **The two transported Fay forms span the holomorphic forms of the genus-2 base.** -/
theorem p1_span (m : ℕ) (f : ArithCoh.Theta.holForms (p1S₁ (p1τ m))) :
    f = p1A m pzU₁ f • p1W m pzU₁ + p1A m pzU₂ f • p1W m pzU₂ := by
  apply (p1Res m).injective
  rw [map_add, map_smul, map_smul, p1Res_W, p1Res_W, p1A_apply, p1A_apply]
  exact pz1_span m _

/-- **The Fay B-period matrix of the genus-2 base is symmetric** (pair 0's planar Stokes). -/
theorem p1Ω_symm (m : ℕ) : pz1Ω m pzU₁ pzU₂ = pz1Ω m pzU₂ pzU₁ := pz1_periodSymm m

/-! ### Markings -/

/-- A symplectic marking of `pz1Fib m`, read on the genus-2 base `p1S₁ (p1τ m)`. -/
def p1Marking (m : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mS : ArithCoh.Theta.SymplecticMarking (pz1Fib m) κ) :
    ArithCoh.Theta.SymplecticMarking (p1S₁ (p1τ m)) κ :=
  subPushMarking (p1_chart m) (p1Ret_source m) (p1Emb_injective m) mS

theorem p1Marking_periodMatrix (m : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mS : ArithCoh.Theta.SymplecticMarking (pz1Fib m) κ) :
    ArithCoh.Theta.periodMatrix _ (p1Marking m mS) = ArithCoh.Theta.periodMatrix _ mS :=
  sub_periodMatrix (p1_chart m) (p1Ret_source m) (p1Emb_injective m) mS

/-- Pair 0's fibre-marking input on `pz1Fib m` (explicit loops `pushLoop extALoop`, `coreLoop`,
`pushLoop extBLoop`, `pz1BNew m hb`) from its two residual genus-2 statements. -/
def p1PZInput (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) (hβ : PZ1AreaBasis m)
    (hγ : PZ1LatticePeriods m) : PZ1Input m :=
  pz1InputB m hb ((pz1_holoAlt_iff m hb).mpr (pz1_periodSymm m)) ((pz1_innerEq_iff m hb).mpr hβ)
    ((pz1_generates_iff m hb).mpr hγ)

/-- **A symplectic marking of the genus-2 base of the (3,2) pair**, from pair 0's residual
genus-2 statements (area identity and lattice periods on the Fay basis). -/
def p1MarkingOf (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) (hβ : PZ1AreaBasis m)
    (hγ : PZ1LatticePeriods m) : ArithCoh.Theta.SymplecticMarking (p1S₁ (p1τ m)) (Unit ⊕ Unit) :=
  p1Marking m (p1PZInput m hb hβ hγ).marking

/-- **Its period matrix is Codex's Fay B-period matrix `pz1Ω m`.** -/
theorem p1MarkingOf_periodMatrix (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (hβ : PZ1AreaBasis m) (hγ : PZ1LatticePeriods m) :
    ArithCoh.Theta.periodMatrix _ (p1MarkingOf m hb hβ hγ) = pz1Ω m := by
  rw [p1MarkingOf, p1Marking_periodMatrix]
  exact (FibreMarkingInput.bPeriodMatrix_eq _).symm

end ArithCoh.Jorgenson.Degeneration.PairOne
