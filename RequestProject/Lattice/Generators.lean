module

public import RequestProject.Lattice.Summable

/-!
# Independent vectors to generators (V.07)
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **V.07 (independent vectors to generators).** If a full lattice `Λ` of rank `R` contains `R`
real-linearly independent vectors of norm at most `b`, then it has a finite integral generating
family whose vectors have norm at most `R b`. -/
theorem generators_of_independent {ι : Type*} [Fintype ι] (v : ι → V)
    (hcard : Fintype.card ι = finrank ℝ V) (hli : LinearIndependent ℝ v) (hvΛ : ∀ i, v i ∈ Λ)
    {b : ℝ} (hvb : ∀ i, ‖v i‖ ≤ b) :
    ∃ S : Finset V, (↑S ⊆ (Λ : Set V)) ∧ (∀ s ∈ S, ‖s‖ ≤ finrank ℝ V * b) ∧
      span ℤ (S : Set V) = Λ := by
  classical
  set R := finrank ℝ V
  have hfin := finite_norm_lt Λ (R * b + 1)
  set S : Finset V := (hfin.toFinset.filter (fun y : Λ => ‖(y : V)‖ ≤ R * b)).image Subtype.val
  have hSmem : ∀ y : V, y ∈ Λ → ‖y‖ ≤ R * b → y ∈ S := by
    intro y hy hyb
    refine Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_filter.2 ⟨?_, hyb⟩, rfl⟩
    rw [Set.Finite.mem_toFinset]
    show ‖y‖ < R * b + 1
    linarith
  refine ⟨S, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact z.2
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hz).2
  · apply le_antisymm
    · rw [span_le]
      intro y hy
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
      exact z.2
    · intro x hx
      rcases isEmpty_or_nonempty ι with hι | hι
      · -- rank zero: the space is trivial
        have : R = 0 := by rw [← hcard]; simp
        haveI := finrank_zero_iff.1 this
        rw [Subsingleton.elim x 0]
        exact zero_mem _
      · set bv := basisOfLinearIndependentOfCardEqFinrank hli hcard
        have hbv : ∀ i, bv i = v i := fun i => by simp [bv]
        have hfloor : ((ZSpan.floor bv x : span ℤ (Set.range bv)) : V) ∈
            span ℤ (Set.range v) := by
          have hrange : Set.range bv = Set.range v := by ext; simp [hbv]
          exact span_mono hrange.subset (ZSpan.floor bv x).2
        have hvS : Set.range v ⊆ (S : Set V) := by
          rintro _ ⟨i, rfl⟩
          apply hSmem _ (hvΛ i)
          have hR : (1 : ℝ) ≤ R := by
            have : 0 < R := by rw [← hcard]; exact Fintype.card_pos
            exact_mod_cast this
          have hb : 0 ≤ b := (norm_nonneg _).trans (hvb i)
          nlinarith [hvb i]
        have hspanv : span ℤ (Set.range v) ≤ span ℤ (S : Set V) := span_mono hvS
        have hspanvΛ : span ℤ (Set.range v) ≤ Λ := by
          rw [span_le]; rintro _ ⟨i, rfl⟩; exact hvΛ i
        have hfract : ZSpan.fract bv x ∈ (S : Set V) := by
          apply hSmem
          · rw [ZSpan.fract_apply]
            exact Λ.sub_mem hx (hspanvΛ hfloor)
          · calc ‖ZSpan.fract bv x‖ ≤ ∑ i, ‖bv i‖ := ZSpan.norm_fract_le bv x
              _ ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ => by rw [hbv]; exact hvb i
              _ = R * b := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        have hx' : x = ZSpan.fract bv x + (ZSpan.floor bv x : V) := by
          rw [ZSpan.fract_apply]; abel
        rw [hx']
        exact add_mem (subset_span hfract) (hspanv hfloor)

end ArithCoh
