module

public import RequestProject.Theta.SpinRefine.SubdividePeriod

/-!
# Item 3(a): transporting a symplectic marking to a disc refinement

The loops on `M` are the same; only the chart bookkeeping changes. For a disc refinement `R`
`(n + 1)`-adapted to every segment of every marking loop (`exists_adapted_marking`: such `R`, `n`
exist on a compact space):

* `transportMarking m hA hB : SymplecticMarking R.atlas κ`, with loops `subLoop (m.a i)`,
  `subLoop (m.b i)`. (α) and (β) transfer through `formsEquiv` (periods: `chainIntegral_subLoop`;
  area pairing: `formInner_pushPartition`); (γ) transfers through `liftLoop`.
* `transport_A`, `transport_B`: the period functionals are those of `m` under `formsEquiv`;
* `isNormalizedPeriodMatrix_transport_iff` and **`periodMatrix_transport`**: the period matrix is
  unchanged.
-/

@[expose] public noncomputable section

open Set Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}
  {κ : Type} [Fintype κ]

/-- **Adapted refinements exist for all loops of a marking.** -/
theorem exists_adapted_marking [CompactSpace M] (m : SymplecticMarking S κ) :
    ∃ (R : DiscRefinement S) (n : ℕ), (∀ i, R.AdaptedChain (m.a i).chain n) ∧
      ∀ i, R.AdaptedChain (m.b i).chain n := by
  let loop : κ ⊕ κ → EmbeddedLoop S := Sum.elim m.a m.b
  obtain ⟨R, n, h⟩ := exists_adapted S (L := Σ x : κ ⊕ κ, Fin ((loop x).len + 1))
    (fun l => (loop l.1).chain.index l.2) (fun l => (loop l.1).chain.curve l.2)
    (fun l => ((loop l.1).chain.smooth l.2).continuous)
    (fun l _ ht => (loop l.1).chain.mem l.2 (by rwa [uIcc_of_le zero_le_one]))
  exact ⟨R, n, fun i k => h ⟨Sum.inl i, k⟩, fun i k => h ⟨Sum.inr i, k⟩⟩

variable [CompactSpace M] [T2Space M] {R : DiscRefinement S} {n : ℕ}
  (m : SymplecticMarking S κ) (hA : ∀ i, R.AdaptedChain (m.a i).chain n)
  (hB : ∀ i, R.AdaptedChain (m.b i).chain n)

/-- **The transported marking.** -/
def transportMarking : SymplecticMarking R.atlas κ where
  a i := subLoop (m.a i) (hA i)
  b i := subLoop (m.b i) (hB i)
  holo_alt f g := by
    obtain ⟨f₀, rfl⟩ := R.formsEquiv.surjective f
    obtain ⟨g₀, rfl⟩ := R.formsEquiv.surjective g
    simp only [chainIntegral_subLoop]
    exact m.holo_alt f₀ g₀
  inner_eq P f g := by
    obtain ⟨f₀, rfl⟩ := R.formsEquiv.surjective f
    obtain ⟨g₀, rfl⟩ := R.formsEquiv.surjective g
    rw [← R.formInner_pushPartition P f₀ g₀]
    simp only [chainIntegral_subLoop]
    exact m.inner_eq _ f₀ g₀
  generates γ := by
    obtain ⟨p, q, h⟩ := m.generates (R.liftLoop γ)
    refine ⟨p, q, fun f => ?_⟩
    obtain ⟨f₀, rfl⟩ := R.formsEquiv.surjective f
    rw [← R.chainIntegral_liftLoop, h]
    simp only [chainIntegral_subLoop]

theorem transport_a (i : κ) : (transportMarking m hA hB).a i = subLoop (m.a i) (hA i) := rfl

theorem transport_b (i : κ) : (transportMarking m hA hB).b i = subLoop (m.b i) (hB i) := rfl

theorem transport_A (i : κ) (f : holForms S) :
    (transportMarking m hA hB).A i (R.formsEquiv f) = m.A i f :=
  chainIntegral_subLoop (m.a i) (hA i) f

theorem transport_B (i : κ) (f : holForms S) :
    (transportMarking m hA hB).B i (R.formsEquiv f) = m.B i f :=
  chainIntegral_subLoop (m.b i) (hB i) f

variable [DecidableEq κ]

theorem isNormalizedPeriodMatrix_transport_iff (Ω : Matrix κ κ ℂ) :
    IsNormalizedPeriodMatrix R.atlas (transportMarking m hA hB) Ω ↔
      IsNormalizedPeriodMatrix S m Ω := by
  constructor
  · rintro ⟨f, h1, h2⟩
    refine ⟨fun j => R.formsEquiv.symm (f j), fun i j => ?_, fun i j => ?_⟩
    · rw [← transport_A m hA hB, LinearEquiv.apply_symm_apply]; exact h1 i j
    · rw [← transport_B m hA hB, LinearEquiv.apply_symm_apply]; exact h2 i j
  · rintro ⟨f, h1, h2⟩
    refine ⟨fun j => R.formsEquiv (f j), fun i j => ?_, fun i j => ?_⟩
    · rw [transport_A]; exact h1 i j
    · rw [transport_B]; exact h2 i j

omit [Fintype κ] [DecidableEq κ] [CompactSpace M] [T2Space M] in
open scoped Classical in
theorem dite_choose_congr {P Q : Matrix κ κ ℂ → Prop} (h : P = Q) :
    (if h : ∃ x, P x then h.choose else 0) = if h : ∃ x, Q x then h.choose else 0 := by
  subst h; rfl

/-- **3(a): the period matrix is unchanged.** -/
theorem periodMatrix_transport :
    periodMatrix R.atlas (transportMarking m hA hB) = periodMatrix S m := by
  have hP : (fun Ω => IsNormalizedPeriodMatrix R.atlas (transportMarking m hA hB) Ω) =
      fun Ω => IsNormalizedPeriodMatrix S m Ω :=
    funext fun Ω => propext (isNormalizedPeriodMatrix_transport_iff m hA hB Ω)
  unfold periodMatrix
  exact dite_choose_congr hP

end ArithCoh.Theta.SpinRefine.DiscRefinement
