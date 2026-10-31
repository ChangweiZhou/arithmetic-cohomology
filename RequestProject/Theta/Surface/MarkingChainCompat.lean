module

public import RequestProject.Theta.Core.Statements

/-!
# Chain markings: the primary marking interface, and compatibility with `SymplecticMarking`

A `ChainMarking S κ` has the fields (α), (β), (γ) of `SymplecticMarking S κ` verbatim, with closed
chart loops (`ChartLoop S`: piecewise C¹, corners allowed) in place of embedded C¹ loops.
`SymplecticMarking.toChainMarking` forgets embeddedness. Nothing in `SymplecticMarking`, in the
T0 Props or in their signatures is changed. This file adds, for chain markings:

| `SymplecticMarking` (T0, unchanged) | chain-marking version (primary) | compatibility |
|---|---|---|
| `SymplecticMarking.A/B` | `ChainMarking.A/B` | `ChainMarking.A_toChainMarking`, `B_toChainMarking` (rfl) |
| `IsNormalizedPeriodMatrix S m Ω` | `ChainMarking.IsNormalizedPeriodMatrix S m Ω` | `isNormalizedPeriodMatrix_toChainMarking` (Iff.rfl) |
| `periodMatrix S m` | `ChainMarking.periodMatrix S m` | `periodMatrix_toChainMarking` (rfl) |
| `NormalizedBasisExists S m` | `ChainMarking.NormalizedBasisExists S m` | `normalizedBasisExists_toChainMarking` |
| `RiemannBilinear S m` | `ChainMarking.RiemannBilinear S m` | `riemannBilinear_toChainMarking` |
| `GenusEqMarkingCard S m` | `ChainMarking.GenusEqMarkingCard S m` | `genusEqMarkingCard_toChainMarking` |
| `IsSpinCharacteristic S m c hc ε` | `ChainMarking.IsSpinCharacteristic S m c hc ε` | `isSpinCharacteristic_toChainMarking` |
| `SpinThetaVanishing S m c hc` | `ChainMarking.SpinThetaVanishing S m c hc` | `spinThetaVanishing_toChainMarking` |

All compatibility statements are about `m.toChainMarking` for `m : SymplecticMarking S κ`.

`NondegChainMarking S κ` (extends `ChainMarking`, adds `card_eq_genus`) is the non-degenerate
marking; `SymplecticMarking.toNondegChainMarking m h` for `h : GenusEqMarkingCard S m`.

**Spin.** The square-root lift condition `SpinLiftPeriodic` only reads the chart data of a
loop, so it is restated on `ChartLoop`s (`SpinLiftPeriodicChart`, `chartSpinQuadratic`;
`spinQuadratic_eq_chartSpinQuadratic` is `rfl`). The spin quadratic form is a homology
invariant only on simple loops (Johnson). So the chain version of the spin characteristic
*requires* the marking loops to have embedded C¹ representatives (`ChartLoop.IsEmbedded`).
For a chain marking with non-embedded loops, `ChainMarking.IsSpinCharacteristic` is never
satisfied, and `ChainMarking.SpinThetaVanishing` holds vacuously. The spin form that is
intended for general chain markings is the Abel form (THETA_PACKAGE_PLAN.md, T11).
-/

@[expose] public noncomputable section

open Set Complex
open scoped ComplexConjugate ComplexOrder
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

section General

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- A marking by **closed chart loops** (piecewise C¹; no embeddedness): the fields (α), (β),
(γ) of `SymplecticMarking` verbatim. -/
structure ChainMarking (κ : Type w) [Fintype κ] where
  a : κ → ChartLoop S
  b : κ → ChartLoop S
  holo_alt : ∀ f g : holForms S,
    ∑ i, (chainIntegral S (a i) f * chainIntegral S (b i) g -
      chainIntegral S (b i) f * chainIntegral S (a i) g) = 0
  inner_eq : ∀ (P : ChartPartition S) (f g : holForms S),
    formInner S P f g = (I / 2) *
      ∑ i, (chainIntegral S (a i) f * conj (chainIntegral S (b i) g) -
        chainIntegral S (b i) f * conj (chainIntegral S (a i) g))
  generates : ∀ γ : ChartLoop S, ∃ m n : κ → ℤ, ∀ f : holForms S,
    chainIntegral S γ f = ∑ i, ((m i : ℂ) * chainIntegral S (a i) f +
      (n i : ℂ) * chainIntegral S (b i) f)

variable {S}
variable {κ : Type w} [Fintype κ]

/-- Forget embeddedness. -/
def SymplecticMarking.toChainMarking (m : SymplecticMarking S κ) : ChainMarking S κ where
  a i := (m.a i).toChartLoop
  b i := (m.b i).toChartLoop
  holo_alt := m.holo_alt
  inner_eq := m.inner_eq
  generates := m.generates

@[simp] theorem SymplecticMarking.toChainMarking_a (m : SymplecticMarking S κ) (i : κ) :
    m.toChainMarking.a i = (m.a i).toChartLoop := rfl

@[simp] theorem SymplecticMarking.toChainMarking_b (m : SymplecticMarking S κ) (i : κ) :
    m.toChainMarking.b i = (m.b i).toChartLoop := rfl

namespace ChainMarking

/-- The A-period functional `Aᵢ`. -/
def A (m : ChainMarking S κ) (i : κ) : holForms S →ₗ[ℂ] ℂ := chainIntegral S (m.a i)

/-- The B-period functional `Bᵢ`. -/
def B (m : ChainMarking S κ) (i : κ) : holForms S →ₗ[ℂ] ℂ := chainIntegral S (m.b i)

theorem A_toChainMarking (m : SymplecticMarking S κ) (i : κ) : m.toChainMarking.A i = m.A i :=
  rfl

theorem B_toChainMarking (m : SymplecticMarking S κ) (i : κ) : m.toChainMarking.B i = m.B i :=
  rfl

variable (S)
variable [DecidableEq κ]

/-- `Ω` is the normalised period matrix of the chain marking (as `IsNormalizedPeriodMatrix`). -/
def IsNormalizedPeriodMatrix (m : ChainMarking S κ) (Ω : Matrix κ κ ℂ) : Prop :=
  ∃ f : κ → holForms S, (∀ i j, m.A i (f j) = if i = j then 1 else 0) ∧
    ∀ i j, Ω i j = m.B i (f j)

open scoped Classical in
/-- The period matrix of a chain marking: the normalised one when it exists, `0` otherwise. -/
def periodMatrix (m : ChainMarking S κ) : Matrix κ κ ℂ :=
  if h : ∃ Ω, IsNormalizedPeriodMatrix S m Ω then h.choose else 0

theorem periodMatrix_spec (m : ChainMarking S κ) (h : ∃ Ω, IsNormalizedPeriodMatrix S m Ω) :
    IsNormalizedPeriodMatrix S m (periodMatrix S m) := by
  classical
  rw [periodMatrix, dif_pos h]
  exact h.choose_spec

/-- (b) The chain marking admits an A-normalised basis-candidate. -/
def NormalizedBasisExists (m : ChainMarking S κ) : Prop :=
  ∃ Ω, IsNormalizedPeriodMatrix S m Ω

/-- (b) Riemann's bilinear relations for the chain marking. -/
def RiemannBilinear (m : ChainMarking S κ) : Prop :=
  NormalizedBasisExists S m ∧ IsSiegel (periodMatrix S m)

/-- (d) The genus equals the rank of the chain marking. -/
def GenusEqMarkingCard (_m : ChainMarking S κ) : Prop := genus S = Fintype.card κ

/-! #### Compatibility -/

theorem isNormalizedPeriodMatrix_toChainMarking (m : SymplecticMarking S κ)
    (Ω : Matrix κ κ ℂ) :
    IsNormalizedPeriodMatrix S m.toChainMarking Ω ↔ ArithCoh.Theta.IsNormalizedPeriodMatrix S m Ω :=
  Iff.rfl

theorem periodMatrix_toChainMarking (m : SymplecticMarking S κ) :
    periodMatrix S m.toChainMarking = ArithCoh.Theta.periodMatrix S m := rfl

theorem normalizedBasisExists_toChainMarking (m : SymplecticMarking S κ) :
    NormalizedBasisExists S m.toChainMarking ↔ ArithCoh.Theta.NormalizedBasisExists S m :=
  Iff.rfl

theorem riemannBilinear_toChainMarking (m : SymplecticMarking S κ) :
    RiemannBilinear S m.toChainMarking ↔ ArithCoh.Theta.RiemannBilinear S m :=
  Iff.rfl

theorem genusEqMarkingCard_toChainMarking (m : SymplecticMarking S κ) :
    GenusEqMarkingCard S m.toChainMarking ↔ ArithCoh.Theta.GenusEqMarkingCard S m :=
  Iff.rfl

end ChainMarking

/-! ### Non-degenerate chain markings

MT5D (`PoincareDualObstruction.lean`, `SymplecticMarking.extendNull`) shows that (α), (β), (γ)
admit null loops, so `card κ` is not controlled. The non-degenerate marking adds
`card κ = genus S`. This is the hypothesis every T4/T5 consequence consumes
(`riemannBilinear_of_card`, the HodgeRank equivalences), and it excludes null loops
(`NondegChainMarking.A_ne_zero`, `B_ne_zero` in `MarkingChainNondeg.lean`). -/

variable (S) in
/-- A chain marking whose rank is the genus. -/
structure NondegChainMarking (κ : Type w) [Fintype κ] extends ChainMarking S κ where
  card_eq_genus : Fintype.card κ = genus S

/-- A symplectic marking with `GenusEqMarkingCard` is a non-degenerate chain marking. -/
def SymplecticMarking.toNondegChainMarking [DecidableEq κ] (m : SymplecticMarking S κ)
    (h : GenusEqMarkingCard S m) : NondegChainMarking S κ :=
  ⟨m.toChainMarking, h.symm⟩

@[simp] theorem SymplecticMarking.toNondegChainMarking_toChainMarking [DecidableEq κ]
    (m : SymplecticMarking S κ) (h : GenusEqMarkingCard S m) :
    (m.toNondegChainMarking h).toChainMarking = m.toChainMarking := rfl

theorem NondegChainMarking.genusEqMarkingCard [DecidableEq κ] (m : NondegChainMarking S κ) :
    ChainMarking.GenusEqMarkingCard S m.toChainMarking :=
  m.card_eq_genus.symm

end General

/-! ### Spin (universe 0, as in `Statements.lean`) -/

section Spin

variable {M : Type} [TopologicalSpace M] (S : FiniteHolAtlas.{0} M)

/-- `γ` has an embedded C¹ representative with the same chart data. -/
def ChartLoop.IsEmbedded (γ : ChartLoop S) : Prop :=
  ∃ γ' : EmbeddedLoop S, γ'.toChartLoop = γ

/-- `SpinLiftPeriodic`, read on the chart data of a closed chart loop. -/
def SpinLiftPeriodicChart (c : LineCocycle S) (h : S.ι → ℂ → ℂ) (γ : ChartLoop S) : Prop :=
  ∃ u : Fin (γ.len + 1) → ℝ → ℂ,
    (∀ k, ContinuousOn (u k) (Icc (0 : ℝ) 1)) ∧
    (∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < h (γ.chain.index k) (γ.chain.curve k t) * u k t ^ 2 * deriv (γ.chain.curve k) t) ∧
    (∀ k : Fin γ.len, u k.castSucc 1 =
      c.coeff (γ.chain.index k.castSucc) (γ.chain.index k.succ) (γ.chain.curve k.castSucc 1) *
        u k.succ 0) ∧
    u (Fin.last γ.len) 1 =
      c.coeff (γ.chain.index (Fin.last γ.len)) (γ.chain.index 0)
        (γ.chain.curve (Fin.last γ.len) 1) * u 0 0

theorem spinLiftPeriodic_iff_chart (c : LineCocycle S) (h : S.ι → ℂ → ℂ) (γ : ImmersedLoop S) :
    SpinLiftPeriodic S c h γ ↔ SpinLiftPeriodicChart S c h γ.toChartLoop := Iff.rfl

open scoped Classical in
/-- The spin quadratic value of a closed chart loop (meaningful for immersed, and as a
homology invariant for embedded, loops). -/
def chartSpinQuadratic (c : LineCocycle S) (hc : SpinData S c) (γ : ChartLoop S) : ZMod 2 :=
  if SpinLiftPeriodicChart S c hc.choose γ then 1 else 0

theorem spinQuadratic_eq_chartSpinQuadratic (c : LineCocycle S) (hc : SpinData S c)
    (γ : ImmersedLoop S) : spinQuadratic S c hc γ = chartSpinQuadratic S c hc γ.toChartLoop :=
  rfl

namespace ChainMarking

variable {κ : Type w} [Fintype κ]

/-- The spin characteristic of `hc` for a chain marking whose loops have embedded C¹
representatives: `ε = (q(aᵢ))ᵢ`, `ε' = (q(bᵢ))ᵢ`. -/
def IsSpinCharacteristic (m : ChainMarking S κ) (c : LineCocycle S) (hc : SpinData S c)
    (ε : HalfChar κ) : Prop :=
  (∀ i, (m.a i).IsEmbedded S ∧ (m.b i).IsEmbedded S) ∧
    ε = (fun i => chartSpinQuadratic S c hc (m.a i), fun i => chartSpinQuadratic S c hc (m.b i))

/-- (c) Riemann's vanishing theorem in spin form, for a chain marking. -/
def SpinThetaVanishing [DecidableEq κ] (m : ChainMarking S κ) (c : LineCocycle S)
    (hc : SpinData S c) : Prop :=
  ∀ ε : HalfChar κ, IsSpinCharacteristic S m c hc ε →
    (c.h0 = 0 ↔ ε.theta (periodMatrix S m) 0 ≠ 0)

theorem isEmbedded_toChainMarking (m : SymplecticMarking S κ) (i : κ) :
    (m.toChainMarking.a i).IsEmbedded S ∧ (m.toChainMarking.b i).IsEmbedded S :=
  ⟨⟨m.a i, rfl⟩, ⟨m.b i, rfl⟩⟩

theorem isSpinCharacteristic_toChainMarking (m : SymplecticMarking S κ) (c : LineCocycle S)
    (hc : SpinData S c) (ε : HalfChar κ) :
    IsSpinCharacteristic S m.toChainMarking c hc ε ↔
      ArithCoh.Theta.IsSpinCharacteristic S m c hc ε :=
  ⟨fun h => h.2, fun h => ⟨isEmbedded_toChainMarking S m, h⟩⟩

theorem spinThetaVanishing_toChainMarking [DecidableEq κ] (m : SymplecticMarking S κ)
    (c : LineCocycle S) (hc : SpinData S c) :
    SpinThetaVanishing S m.toChainMarking c hc ↔ ArithCoh.Theta.SpinThetaVanishing S m c hc := by
  unfold SpinThetaVanishing ArithCoh.Theta.SpinThetaVanishing
  simp only [isSpinCharacteristic_toChainMarking, periodMatrix_toChainMarking]

end ChainMarking

end Spin

end ArithCoh.Theta
