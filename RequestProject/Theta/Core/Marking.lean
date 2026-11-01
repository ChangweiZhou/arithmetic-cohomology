module

public import RequestProject.Theta.Core.Sections
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# T0 `Marking.lean`: loops, periods, the area pairing and symplectic markings

Vendored interface: see the table in `RequestProject/Theta/Core/Sections.lean` (commit
`8d3760cf7fdd46379347272ee126de1cbab99e35` of `origin/jorgenson/branch`).

* Chains are Jorgenson's `Differentials.ChartChain S n` (no separate `ClosedChain` type).
  `ChartLoop S` is such a chain together with `finish = start`.
* `ImmersedLoop S`: a closed chain that is C¹ as a loop on `M`: every segment is regular and the
  velocity is carried to the next segment by the derivative of the chart transition, at every
  join and at the seam `last → 0`. `EmbeddedLoop S` adds injectivity on
  `Fin (n+1) × [0, 1)`, i.e. the loop is a simple closed curve.
* `chartChainIntegral`, `chainIntegral`: the period of a holomorphic form along a chain / loop,
  the sum of Jorgenson's segment `period`s.
* `ChartPartition S`: a partition of unity on `M` (Mathlib's `PartitionOfUnity`) subordinate to
  the chart sources. `formInner P ω η = Σᵢ ∫_{targetᵢ} ρᵢ ωᵢ conj ηᵢ = (i/2) ∫ ω ∧ η̄`.
* `SymplecticMarking S κ`: an explicit marking by **embedded C¹ loops** `a i, b i`, characterised
  analytically by the Riemann bilinear identities (α) and (β) and by generation (γ).
* `IsNormalizedPeriodMatrix`, `periodMatrix` (row = B-cycle, column = A-normalised form, as in
  Jorgenson's `oneNodePeriods`).
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped ComplexConjugate

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u w

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-! ### Loops -/

/-- A closed chart chain: one of Jorgenson's `ChartChain`s whose finish is its start. -/
structure ChartLoop where
  /-- The chain has `len + 1` segments. -/
  len : ℕ
  chain : ChartChain S len
  closed : chain.finish = chain.start

/-- A C¹ immersed closed chart chain. Each segment is regular on `[0, 1]`; at each join, and at
the seam from the last segment back to the first, the velocity of the outgoing segment is the
derivative of the chart transition applied to the velocity of the incoming one. -/
structure ImmersedLoop extends ChartLoop S where
  regular : ∀ k, ∀ t ∈ uIcc (0 : ℝ) 1, deriv (chain.curve k) t ≠ 0
  velocity_join : ∀ k : Fin len,
    deriv (transition S.chart (chain.index k.castSucc) (chain.index k.succ))
        (chain.curve k.castSucc 1) * deriv (chain.curve k.castSucc) 1 =
      deriv (chain.curve k.succ) 0
  velocity_seam :
    deriv (transition S.chart (chain.index (Fin.last len)) (chain.index 0))
        (chain.curve (Fin.last len) 1) * deriv (chain.curve (Fin.last len)) 1 =
      deriv (chain.curve 0) 0

/-- An embedded C¹ closed chart chain: an immersed loop that is injective on
`Fin (len + 1) × [0, 1)` (each join point is counted once, as the start of a segment). -/
structure EmbeddedLoop extends ImmersedLoop S where
  injective : ∀ (k l : Fin (len + 1)) (s t : ℝ), s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
    (S.chart (chain.index k)).symm (chain.curve k s) =
      (S.chart (chain.index l)).symm (chain.curve l t) → k = l ∧ s = t

/-! ### Periods of holomorphic forms -/

theorem chartChain_integral_smul {n : ℕ} (C : ChartChain S n) (c : ℂ) (f : Differential S ℂ) :
    C.integral (c • f) = c * C.integral f := by
  unfold ChartChain.integral period
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change deriv (C.curve k) t * (c * coefficient f (C.index k) (C.curve k t)) =
    c * (deriv (C.curve k) t * coefficient f (C.index k) (C.curve k t))
  ring

/-- The period of a holomorphic form along a chart chain: Jorgenson's `ChartChain.integral`. -/
def chartChainIntegral {n : ℕ} (C : ChartChain S n) : holForms S →ₗ[ℂ] ℂ where
  toFun f := C.integral (holFormToDifferential S f)
  map_add' f g := by
    rw [map_add]
    exact C.integral_add _ _
  map_smul' c f := by
    rw [map_smul]
    exact chartChain_integral_smul S C c _

/-- The period of a holomorphic form along a closed chart chain. -/
def chainIntegral (γ : ChartLoop S) : holForms S →ₗ[ℂ] ℂ := chartChainIntegral S γ.chain

theorem chainIntegral_apply (γ : ChartLoop S) (f : holForms S) :
    chainIntegral S γ f = γ.chain.integral (holFormToDifferential S f) := rfl

/-- Chains run inside chart targets, so cutting a differential down to its junk-free
representative does not change any chain integral. -/
theorem chartChainIntegral_differentialToHolForm {n : ℕ} (C : ChartChain S n)
    (f : Differential S ℂ) : chartChainIntegral S C (differentialToHolForm S f) = C.integral f := by
  change C.integral (holFormToDifferential S (differentialToHolForm S f)) = C.integral f
  unfold ChartChain.integral period
  refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t ht => ?_
  simp only [coefficient_holFormToDifferential,
    differentialToHolForm_apply_of_mem S f (C.mem k ht)]

theorem chainIntegral_differentialToHolForm (γ : ChartLoop S) (f : Differential S ℂ) :
    chainIntegral S γ (differentialToHolForm S f) = γ.chain.integral f :=
  chartChainIntegral_differentialToHolForm S γ.chain f

/-! ### The area pairing -/

/-- A partition of unity on `M` subordinate to the chart sources. -/
structure ChartPartition where
  toPartitionOfUnity : PartitionOfUnity S.ι M
  subordinate : toPartitionOfUnity.IsSubordinate fun i => (S.chart i).source

/-- The area (Petersson) pairing `⟨ω, η⟩ = (i/2) ∫_M ω ∧ η̄`, computed through a chart
partition: `Σᵢ ∫_{(chart i).target} ρᵢ(chart⁻¹ z) ωᵢ(z) conj ηᵢ(z) dz`. -/
def formInner (P : ChartPartition S) (f g : holForms S) : ℂ :=
  ∑ᶠ i, ∫ z in (S.chart i).target,
    ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * f.1 i z * conj (g.1 i z)

/-! ### Symplectic markings -/

/-- A symplectic marking of the atlas by embedded C¹ loops `a i, b i` (`i : κ`), characterised by
analytic properties of their periods `Aᵢ = chainIntegral (a i)`, `Bᵢ = chainIntegral (b i)`:
* (α) `Σᵢ (Aᵢω Bᵢη − Bᵢω Aᵢη) = 0` for holomorphic `ω, η`;
* (β) `⟨ω, η⟩ = (i/2) Σᵢ (Aᵢω conj(Bᵢη) − Bᵢω conj(Aᵢη))` for every chart partition;
* (γ) every closed chain's period functional is an integral combination of the `Aᵢ, Bᵢ`.
Classically this is equivalent to `[aᵢ], [bᵢ]` being a symplectic ℤ-basis of `H₁(M, ℤ)`. -/
structure SymplecticMarking (κ : Type w) [Fintype κ] where
  a : κ → EmbeddedLoop S
  b : κ → EmbeddedLoop S
  holo_alt : ∀ f g : holForms S,
    ∑ i, (chainIntegral S (a i).toChartLoop f * chainIntegral S (b i).toChartLoop g -
      chainIntegral S (b i).toChartLoop f * chainIntegral S (a i).toChartLoop g) = 0
  inner_eq : ∀ (P : ChartPartition S) (f g : holForms S),
    formInner S P f g = (I / 2) *
      ∑ i, (chainIntegral S (a i).toChartLoop f * conj (chainIntegral S (b i).toChartLoop g) -
        chainIntegral S (b i).toChartLoop f * conj (chainIntegral S (a i).toChartLoop g))
  generates : ∀ γ : ChartLoop S, ∃ m n : κ → ℤ, ∀ f : holForms S,
    chainIntegral S γ f = ∑ i, ((m i : ℂ) * chainIntegral S (a i).toChartLoop f +
      (n i : ℂ) * chainIntegral S (b i).toChartLoop f)

variable {S}

namespace SymplecticMarking

variable {κ : Type w} [Fintype κ] (m : SymplecticMarking S κ)

/-- The A-period functional `Aᵢ`. -/
def A (i : κ) : holForms S →ₗ[ℂ] ℂ := chainIntegral S (m.a i).toChartLoop

/-- The B-period functional `Bᵢ`. -/
def B (i : κ) : holForms S →ₗ[ℂ] ℂ := chainIntegral S (m.b i).toChartLoop

theorem A_apply (i : κ) (f : holForms S) : m.A i f = chainIntegral S (m.a i).toChartLoop f := rfl

theorem B_apply (i : κ) (f : holForms S) : m.B i f = chainIntegral S (m.b i).toChartLoop f := rfl

theorem holo_alt' (f g : holForms S) : ∑ i, (m.A i f * m.B i g - m.B i f * m.A i g) = 0 :=
  m.holo_alt f g

end SymplecticMarking

variable (S)
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- `Ω` is the normalised period matrix of the marking: there is a basis-candidate `ω` with
`Aᵢ(ωⱼ) = δᵢⱼ` and `Ωᵢⱼ = Bᵢ(ωⱼ)` (row = B-cycle, column = A-normalised form). -/
def IsNormalizedPeriodMatrix (m : SymplecticMarking S κ) (Ω : Matrix κ κ ℂ) : Prop :=
  ∃ f : κ → holForms S, (∀ i j, m.A i (f j) = if i = j then 1 else 0) ∧
    ∀ i j, Ω i j = m.B i (f j)

open scoped Classical in
/-- The period matrix of a marking: the normalised one when it exists, `0` otherwise. -/
def periodMatrix (m : SymplecticMarking S κ) : Matrix κ κ ℂ :=
  if h : ∃ Ω, IsNormalizedPeriodMatrix S m Ω then h.choose else 0

theorem periodMatrix_spec (m : SymplecticMarking S κ)
    (h : ∃ Ω, IsNormalizedPeriodMatrix S m Ω) :
    IsNormalizedPeriodMatrix S m (periodMatrix S m) := by
  classical
  rw [periodMatrix, dif_pos h]
  exact h.choose_spec

end ArithCoh.Theta
