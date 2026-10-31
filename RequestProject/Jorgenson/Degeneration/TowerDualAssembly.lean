module

public import RequestProject.Jorgenson.Degeneration.TowerDualEndgame

/-!
# Route D endgame: the dual basis of a plumbed surface from three families of forms

`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md`, §4.2–§4.3 (lemmas N9, N11, N12), in abstract form.

Setting: a compact surface `S` with loops `γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S` indexed as
Codex's fibre loops: `old x` (`x : ι ⊕ ι`, the pushed old `aᵢ = old (inl i)`, `bᵢ = old (inr i)`),
the core `inl (inr ())` and the new B-loop `inr (inr ())`. The data `FibreDualData` are

1. **old dual forms** `ω x` (L's dual forms, made to vanish near the disks and extended by `0`
   over the neck): `∫_{old y} ω x = δ`, `∫_core ω x = 0`, integral periods, and cup matrix
   `stdCup` on `ι ⊕ ι`;
2. **the neck form** `η = dλ(|z|)`: zero periods on the old loops, `∫_{bNew} η = 1`, integral
   periods, and the Poincaré-dual identity `∫ β ∧ η = ∫_core β` for every closed `β`;
3. **the chord form** `J` (`Jform` of a chord loop realizing `bNew` in the complement of the old
   loops): zero periods on the old loops, periods in `2πℤ`, and the Poincaré-dual identity
   `∫ J ∧ β = 2π ∫_{bNew} β` for every closed `β`.

From these, **`FibreDualData.toDualBasis`** builds the dual basis

  `ζ (old x) = ω x − (∫_{bNew} ω x) η`,   `ζ core = J / 2π`,   `ζ bNew = η`,

and proves that its period matrix on `γ` is the identity and its cup matrix is `stdCup` (i.e. the
intersection matrix of the loops `γ` is standard). Everything else (core period of `J`, the
vanishing `∫_{bNew} J = 0`, `∫_core η = 0`, all mixed cup products) is *derived* from the two
Poincaré-dual identities and antisymmetry of `formWedge`.
-/

@[expose] public noncomputable section

open Set Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDual

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike SmoothRealForm'

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### One-term combinations -/

/-- `a − c • b`. -/
def sub1 (a : SmoothRealForm S) (c : ℝ) (b : SmoothRealForm S) : SmoothRealForm S :=
  combK a (fun _ : Unit => c) (fun _ => b)

theorem sub1_isClosedForm {a b : SmoothRealForm S} (ha : a.IsClosedForm) (c : ℝ)
    (hb : b.IsClosedForm) : (sub1 a c b).IsClosedForm :=
  combK_isClosedForm ha _ fun _ => hb

theorem chainPeriod_sub1 (a : SmoothRealForm S) (c : ℝ) (b : SmoothRealForm S) {m : ℕ}
    (C : ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain S m) :
    (sub1 a c b).chainPeriod C = a.chainPeriod C - c * b.chainPeriod C := by
  rw [sub1, chainPeriod_combK, Fintype.sum_unique]

theorem formWedge_sub1_left [CompactSpace M] (P : ChartPartition S) (a : SmoothRealForm S) (c : ℝ)
    (b X : SmoothRealForm S) :
    formWedge S P (sub1 a c b) X = formWedge S P a X - c * formWedge S P b X := by
  rw [sub1, formWedge_combK_left, Fintype.sum_unique]

theorem formWedge_sub1_right [CompactSpace M] (P : ChartPartition S) (a : SmoothRealForm S) (c : ℝ)
    (b X : SmoothRealForm S) :
    formWedge S P X (sub1 a c b) = formWedge S P X a - c * formWedge S P X b := by
  rw [formWedge_antisymm, formWedge_sub1_left, formWedge_antisymm P a X, formWedge_antisymm P b X]
  ring

theorem formWedge_self [CompactSpace M] (P : ChartPartition S) (a : SmoothRealForm S) :
    formWedge S P a a = 0 := by
  have := formWedge_antisymm P a a
  linarith

/-! ### The data -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The old loop indices inside Codex's index type. -/
def old : ι ⊕ ι → (ι ⊕ Unit) ⊕ (ι ⊕ Unit) := Sum.map Sum.inl Sum.inl

/-- The core index (`A`-loop of the new pair). -/
abbrev core : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) := Sum.inl (Sum.inr ())

/-- The new B-loop index. -/
abbrev bnew : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) := Sum.inr (Sum.inr ())

theorem old_injective : Function.Injective (old (ι := ι)) :=
  Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩

variable (S) in
/-- **The three families of closed forms of route D** (§4.2) for the loops `γ`. -/
structure FibreDualData (γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S) where
  P : SmoothChartPartition S
  /-- (1) the old dual forms. -/
  ω : ι ⊕ ι → SmoothRealForm S
  ω_closed : ∀ x, (ω x).IsClosedForm
  ω_old : ∀ x y, (ω y).chainPeriod (γ (old x)).chain = if x = y then 1 else 0
  ω_core : ∀ y, (ω y).chainPeriod (γ core).chain = 0
  ω_integral : ∀ y (δ : ChartLoop S), ∃ n : ℤ, (ω y).chainPeriod δ.chain = n
  ω_cup : ∀ x y, formWedge S P.toChartPartition (ω x) (ω y) = stdCup x y
  /-- (2) the neck form `η = dλ(|z|)`. -/
  η : SmoothRealForm S
  η_closed : η.IsClosedForm
  η_old : ∀ x, η.chainPeriod (γ (old x)).chain = 0
  η_bnew : η.chainPeriod (γ bnew).chain = 1
  η_integral : ∀ δ : ChartLoop S, ∃ n : ℤ, η.chainPeriod δ.chain = n
  /-- Poincaré duality of `η` with the core: `∫ β ∧ η = ∫_core β`. -/
  η_pd : ∀ β : SmoothRealForm S, β.IsClosedForm →
    formWedge S P.toChartPartition β η = β.chainPeriod (γ core).chain
  /-- (3) the chord form `J = Jform Γ`. -/
  J : SmoothRealForm S
  J_closed : J.IsClosedForm
  J_old : ∀ x, J.chainPeriod (γ (old x)).chain = 0
  J_integral : ∀ δ : ChartLoop S, ∃ n : ℤ, J.chainPeriod δ.chain = 2 * Real.pi * n
  /-- Poincaré duality of `J` with the new B-loop: `∫ J ∧ β = 2π ∫_{bNew} β`. -/
  J_pd : ∀ β : SmoothRealForm S, β.IsClosedForm →
    formWedge S P.toChartPartition J β = 2 * Real.pi * β.chainPeriod (γ bnew).chain

namespace FibreDualData

variable {γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S} (F : FibreDualData S γ)

/-- The `bNew`-periods `c x = ∫_{bNew} ω x` of the old dual forms. -/
def c (x : ι ⊕ ι) : ℝ := (F.ω x).chainPeriod (γ bnew).chain

theorem c_integral (x : ι ⊕ ι) : ∃ n : ℤ, F.c x = n := F.ω_integral x (γ bnew)

/-- The corrected old dual forms `ω x − c x • η`. -/
def ζold (x : ι ⊕ ι) : SmoothRealForm S := sub1 (F.ω x) (F.c x) F.η

/-- The core dual form `J / 2π`. -/
def ζcore : SmoothRealForm S := sub1 F.J (1 - 1 / (2 * Real.pi)) F.J

/-- **The dual basis.** -/
def ζ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → SmoothRealForm S
  | Sum.inl (Sum.inl i) => F.ζold (Sum.inl i)
  | Sum.inr (Sum.inl i) => F.ζold (Sum.inr i)
  | Sum.inl (Sum.inr _) => F.ζcore
  | Sum.inr (Sum.inr _) => F.η

theorem ζ_old (x : ι ⊕ ι) : F.ζ (old x) = F.ζold x := by
  rcases x with i | i <;> rfl

theorem chainPeriod_ζcore {m : ℕ}
    (C : ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain S m) :
    F.ζcore.chainPeriod C = F.J.chainPeriod C / (2 * Real.pi) := by
  rw [ζcore, chainPeriod_sub1]
  have : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring

theorem ζold_closed (x : ι ⊕ ι) : (F.ζold x).IsClosedForm :=
  sub1_isClosedForm (F.ω_closed x) _ F.η_closed

theorem ζcore_closed : F.ζcore.IsClosedForm := sub1_isClosedForm F.J_closed _ F.J_closed

theorem ζ_closed (y : (ι ⊕ Unit) ⊕ (ι ⊕ Unit)) : (F.ζ y).IsClosedForm := by
  rcases y with (i | u) | (i | u)
  · exact F.ζold_closed _
  · exact F.ζcore_closed
  · exact F.ζold_closed _
  · exact F.η_closed

/-! #### Derived periods and cup products -/

variable [CompactSpace M]

/-- `∫_core η = ∫ η ∧ η = 0`. -/
theorem η_core : F.η.chainPeriod (γ core).chain = 0 := by
  rw [← F.η_pd F.η F.η_closed, formWedge_self]

/-- `∫_{bNew} J = (1/2π) ∫ J ∧ J = 0`. -/
theorem J_bnew : F.J.chainPeriod (γ bnew).chain = 0 := by
  have h := F.J_pd F.J F.J_closed
  rw [formWedge_self] at h
  have : (2 * Real.pi) ≠ 0 := by positivity
  rcases mul_eq_zero.1 h.symm with h' | h'
  · exact absurd h' this
  · exact h'

/-- `∫ J ∧ η = 2π`. -/
theorem wedge_J_η : formWedge S F.P.toChartPartition F.J F.η = 2 * Real.pi := by
  rw [F.J_pd F.η F.η_closed, F.η_bnew, mul_one]

/-- `∫_core J = 2π`. -/
theorem J_core : F.J.chainPeriod (γ core).chain = 2 * Real.pi := by
  rw [← F.η_pd F.J F.J_closed, wedge_J_η]

/-- `∫ ω x ∧ η = ∫_core ω x = 0`. -/
theorem wedge_ω_η (x : ι ⊕ ι) : formWedge S F.P.toChartPartition (F.ω x) F.η = 0 := by
  rw [F.η_pd _ (F.ω_closed x), F.ω_core]

/-- `∫ J ∧ ω x = 2π c x`. -/
theorem wedge_J_ω (x : ι ⊕ ι) :
    formWedge S F.P.toChartPartition F.J (F.ω x) = 2 * Real.pi * F.c x :=
  F.J_pd _ (F.ω_closed x)

/-! #### Periods of the dual basis -/

theorem ζold_period_old (x y : ι ⊕ ι) :
    (F.ζold y).chainPeriod (γ (old x)).chain = if x = y then 1 else 0 := by
  rw [ζold, chainPeriod_sub1, F.ω_old, F.η_old, mul_zero, sub_zero]

theorem ζold_period_core (y : ι ⊕ ι) : (F.ζold y).chainPeriod (γ core).chain = 0 := by
  rw [ζold, chainPeriod_sub1, F.ω_core, F.η_core, mul_zero, sub_zero]

theorem ζold_period_bnew (y : ι ⊕ ι) : (F.ζold y).chainPeriod (γ bnew).chain = 0 := by
  rw [ζold, chainPeriod_sub1, F.η_bnew, mul_one]
  exact sub_self _

theorem ζcore_period_old (x : ι ⊕ ι) : F.ζcore.chainPeriod (γ (old x)).chain = 0 := by
  rw [chainPeriod_ζcore, F.J_old, zero_div]

theorem ζcore_period_core : F.ζcore.chainPeriod (γ core).chain = 1 := by
  rw [chainPeriod_ζcore, F.J_core]
  have : (2 * Real.pi) ≠ 0 := by positivity
  exact div_self this

theorem ζcore_period_bnew : F.ζcore.chainPeriod (γ bnew).chain = 0 := by
  rw [chainPeriod_ζcore, F.J_bnew, zero_div]

/-- **The period matrix of the dual basis on the loops is the identity.** -/
theorem ζ_dual (x y : (ι ⊕ Unit) ⊕ (ι ⊕ Unit)) :
    (F.ζ y).chainPeriod (γ x).chain = if x = y then 1 else 0 := by
  have hold : ∀ (a : ι ⊕ ι) (b : ι ⊕ ι), (F.ζ (old b)).chainPeriod (γ (old a)).chain =
      if old a = old b then 1 else 0 := fun a b => by
    rw [ζ_old, ζold_period_old]
    exact if_congr (old_injective (ι := ι)).eq_iff.symm rfl rfl
  rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
  · exact hold (Sum.inl i) (Sum.inl j)
  · exact (F.ζcore_period_old (Sum.inl i)).trans (by simp)
  · exact hold (Sum.inl i) (Sum.inr j)
  · exact (F.η_old (Sum.inl i)).trans (by simp)
  · exact (F.ζold_period_core (Sum.inl j)).trans (by simp)
  · cases u; cases v; exact F.ζcore_period_core.trans (by simp)
  · exact (F.ζold_period_core (Sum.inr j)).trans (by simp)
  · cases u; cases v; exact F.η_core.trans (by simp)
  · exact hold (Sum.inr i) (Sum.inl j)
  · exact (F.ζcore_period_old (Sum.inr i)).trans (by simp)
  · exact hold (Sum.inr i) (Sum.inr j)
  · exact (F.η_old (Sum.inr i)).trans (by simp)
  · exact (F.ζold_period_bnew (Sum.inl j)).trans (by simp)
  · cases u; cases v; exact F.ζcore_period_bnew.trans (by simp)
  · exact (F.ζold_period_bnew (Sum.inr j)).trans (by simp)
  · cases u; cases v; exact F.η_bnew.trans (by simp)

/-- Integral periods of the dual basis. -/
theorem ζ_integral (y : (ι ⊕ Unit) ⊕ (ι ⊕ Unit)) (δ : ChartLoop S) :
    ∃ n : ℤ, (F.ζ y).chainPeriod δ.chain = n := by
  have hold : ∀ x : ι ⊕ ι, ∃ n : ℤ, (F.ζold x).chainPeriod δ.chain = n := fun x => by
    obtain ⟨a, ha⟩ := F.ω_integral x δ
    obtain ⟨b, hb⟩ := F.η_integral δ
    obtain ⟨k, hk⟩ := F.c_integral x
    exact ⟨a - k * b, by rw [ζold, chainPeriod_sub1, ha, hb, hk]; push_cast; ring⟩
  rcases y with (i | u) | (i | u)
  · exact hold _
  · obtain ⟨n, hn⟩ := F.J_integral δ
    refine ⟨n, ?_⟩
    change F.ζcore.chainPeriod δ.chain = n
    rw [chainPeriod_ζcore, hn]
    have : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  · exact hold _
  · exact F.η_integral δ

/-! #### The cup matrix of the dual basis -/

theorem cup_old_old (x y : ι ⊕ ι) :
    formWedge S F.P.toChartPartition (F.ζold x) (F.ζold y) = stdCup x y := by
  rw [ζold, ζold, formWedge_sub1_left, formWedge_sub1_right, formWedge_sub1_right, F.ω_cup,
    F.wedge_ω_η, formWedge_antisymm _ F.η (F.ω y), F.wedge_ω_η, formWedge_self]
  ring

theorem cup_old_η (x : ι ⊕ ι) : formWedge S F.P.toChartPartition (F.ζold x) F.η = 0 := by
  rw [ζold, formWedge_sub1_left, F.wedge_ω_η, formWedge_self]
  ring

theorem cup_old_core (x : ι ⊕ ι) : formWedge S F.P.toChartPartition (F.ζold x) F.ζcore = 0 := by
  rw [ζold, formWedge_sub1_left, ζcore, formWedge_sub1_right, formWedge_sub1_right,
    formWedge_antisymm _ (F.ω x) F.J, F.wedge_J_ω, formWedge_antisymm _ F.η F.J, F.wedge_J_η]
  ring

theorem cup_core_η : formWedge S F.P.toChartPartition F.ζcore F.η = 1 := by
  rw [ζcore, formWedge_sub1_left, F.wedge_J_η]
  have : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring

theorem cup_core_core : formWedge S F.P.toChartPartition F.ζcore F.ζcore = 0 := formWedge_self _ _

/-- **The cup matrix of the dual basis is standard.** -/
theorem ζ_cup (x y : (ι ⊕ Unit) ⊕ (ι ⊕ Unit)) :
    formWedge S F.P.toChartPartition (F.ζ x) (F.ζ y) = stdCup x y := by
  have anti : ∀ a b : SmoothRealForm S, formWedge S F.P.toChartPartition a b = 0 →
      formWedge S F.P.toChartPartition b a = 0 := fun a b h => by
    rw [formWedge_antisymm, h, neg_zero]
  rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
  · exact (F.cup_old_old (Sum.inl i) (Sum.inl j))
  · exact (F.cup_old_core (Sum.inl i)).trans rfl
  · exact (F.cup_old_old (Sum.inl i) (Sum.inr j)).trans (by simp)
  · exact (F.cup_old_η (Sum.inl i)).trans rfl
  · exact (anti _ _ (F.cup_old_core (Sum.inl j))).trans rfl
  · exact F.cup_core_core.trans rfl
  · exact (anti _ _ (F.cup_old_core (Sum.inr j))).trans rfl
  · cases u; cases v; exact F.cup_core_η.trans (by simp)
  · exact (F.cup_old_old (Sum.inr i) (Sum.inl j)).trans (by simp)
  · exact (F.cup_old_core (Sum.inr i)).trans rfl
  · exact (F.cup_old_old (Sum.inr i) (Sum.inr j))
  · exact (F.cup_old_η (Sum.inr i)).trans rfl
  · exact (anti _ _ (F.cup_old_η (Sum.inl j))).trans rfl
  · cases u; cases v
    rw [formWedge_antisymm]
    change -formWedge S F.P.toChartPartition F.ζcore F.η = _
    rw [F.cup_core_η]
    simp
  · exact (anti _ _ (F.cup_old_η (Sum.inr j))).trans rfl
  · exact (formWedge_self _ _).trans rfl

/-- **The dual basis of route D** (§4.2–§4.3): identity period matrix on `γ`, integral periods,
standard cup matrix. -/
def toDualBasis : DualBasis S γ where
  ζ := F.ζ
  closed := F.ζ_closed
  dual := F.ζ_dual
  integral := F.ζ_integral
  P := F.P
  cup := F.ζ_cup

end FibreDualData

/-- **The period marking of the loops `γ` from (S1) and the three families of forms.** -/
theorem periodMarking_of_fibreDualData [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    [Nonempty M] {γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S} (hS1 : SmoothExactRel S γ)
    (F : FibreDualData S γ) :
    ∃ p : PeriodMarking S (ι ⊕ Unit), ∀ x, p.P x = chainIntegral S (γ x) :=
  periodMarking_of_dualBasis hS1 F.toDualBasis

end ArithCoh.Jorgenson.Degeneration.TowerDual
