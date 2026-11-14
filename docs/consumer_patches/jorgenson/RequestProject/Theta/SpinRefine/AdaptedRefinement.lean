module

public import RequestProject.Theta.SpinRefine.DiscRefinement

/-!
# Disc refinements adapted to finitely many chart curves

`R.Adapted N i γ`: for every `m < N` the piece `γ([m/N, (m+1)/N])` of the chart curve `γ` (in
the chart `i` of `S`) lies in one disc of `R` whose parent chart is `i` itself. Then a loop of
`S` can be cut into `N` pieces per segment, each a segment of a loop of `R.atlas`, without
changing coordinates (`LoopSubdivide`).

`exists_adapted`: on a compact space, for finitely many chart curves mapping `[0, 1]` into
their chart targets, there is a disc refinement and a uniform `N = n + 1` adapted to all of them
(finite subcover of `[0, 1]`, then a Lebesgue number). The refinement is the one of
`exists_discRefinement` together with the finitely many discs found along the curves.
-/

@[expose] public noncomputable section

open Set Metric Topology
open ArithCoh.Jorgenson.Surface

namespace ArithCoh.Theta.SpinRefine

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

namespace DiscRefinement

/-- `R` is `N`-adapted to the chart curve `γ` of the chart `i`. -/
def Adapted (R : DiscRefinement S) (N : ℕ) (i : S.ι) (γ : ℝ → ℂ) : Prop :=
  ∀ m : Fin N, ∃ a, R.parent a = i ∧
    MapsTo γ (Icc ((m : ℝ) / N) (((m : ℝ) + 1) / N)) (ball (R.center a) (R.radius a))

end DiscRefinement

/-- One chart curve: a Lebesgue number for finitely many discs (with parent `i`) covering it. -/
theorem exists_discs_along (i : S.ι) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hmem : MapsTo γ (Icc (0 : ℝ) 1) (S.chart i).target) :
    ∃ (T : Finset (Icc (0 : ℝ) 1)) (c : T → ℂ) (r : T → ℝ),
      (∀ t, ball (c t) (r t) ⊆ (S.chart i).target) ∧ ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1,
        ∃ t, ball x δ ⊆ γ ⁻¹' ball (c t) (r t) := by
  have hr : ∀ t : Icc (0 : ℝ) 1, ∃ r > 0, ball (γ t) r ⊆ (S.chart i).target := fun t =>
    Metric.isOpen_iff.mp (S.chart i).open_target _ (hmem t.2)
  choose r hr0 hrb using hr
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc (0 : ℝ) 1 =>
      γ ⁻¹' ball (γ t) (r t)) (fun t => isOpen_ball.preimage hγ)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr0 _)⟩)
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun t : T => γ ⁻¹' ball (γ t) (r t))
    isCompact_Icc (fun t => isOpen_ball.preimage hγ) (fun x hx => by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hT hx)
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hxt⟩)
  exact ⟨T, fun t => γ t.1, fun t => r t.1, fun t => hrb t.1, δ, hδ, hL⟩

/-- **Adapted disc refinements exist.** -/
theorem exists_adapted [CompactSpace M] (S : FiniteHolAtlas M) {L : Type} [Fintype L]
    (i : L → S.ι) (γ : L → ℝ → ℂ) (hγ : ∀ l, Continuous (γ l))
    (hmem : ∀ l, MapsTo (γ l) (Icc (0 : ℝ) 1) (S.chart (i l)).target) :
    ∃ (R : DiscRefinement S) (n : ℕ), ∀ l, R.Adapted (n + 1) (i l) (γ l) := by
  classical
  obtain ⟨R₀⟩ := exists_discRefinement S
  choose T c r hcr δ hδ hL using fun l => exists_discs_along (i l) (γ l) (hγ l) (hmem l)
  have hn : ∀ l, ∃ n : ℕ, 1 / ((n : ℝ) + 1) < δ l := fun l => exists_nat_one_div_lt (hδ l)
  choose nl hnl using hn
  let n := Finset.univ.sup nl
  letI := R₀.fintype
  let R : DiscRefinement S :=
    { ι := R₀.ι ⊕ Σ l, T l
      fintype := inferInstance
      parent := Sum.elim R₀.parent fun x => i x.1
      center := Sum.elim R₀.center fun x => c x.1 x.2
      radius := Sum.elim R₀.radius fun x => r x.1 x.2
      ball_subset := fun
        | Sum.inl a => R₀.ball_subset a
        | Sum.inr x => hcr x.1 x.2
      cover := fun p => let ⟨a, h⟩ := R₀.cover p; ⟨Sum.inl a, h⟩ }
  refine ⟨R, n, fun l m => ?_⟩
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm1 : ((m : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast m.2
  have hx : (m : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    push_cast
    exact ⟨by positivity, (div_le_one hN).mpr (by linarith)⟩
  obtain ⟨t, ht⟩ := hL l _ hx
  refine ⟨Sum.inr ⟨l, t⟩, rfl, fun y hy => ht ?_⟩
  have hle : (nl l : ℝ) ≤ n := by exact_mod_cast Finset.le_sup (f := nl) (Finset.mem_univ l)
  have hstep : 1 / ((n : ℝ) + 1) ≤ 1 / ((nl l : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [mem_ball, Real.dist_eq]
  push_cast at hy ⊢
  have h1 : ((m : ℝ) + 1) / ((n : ℝ) + 1) - (m : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [abs_lt]
  constructor <;> linarith [hy.1, hy.2, hnl l]

end ArithCoh.Theta.SpinRefine
