module

public import RequestProject.Lattice.Defs

/-!
# The dual of a Euclidean lattice

We show that the dual `Λ^#` of a full lattice is again a full lattice, spanned by the
inner-product dual basis, and that `(Λ^#)^# = Λ`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vectors of the inner-product dual basis: `⟪innerDualVec b i, y⟫ = b.repr y i`. -/
def innerDualVec (b : Basis ι ℝ V) (i : ι) : V :=
  (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (b.coord i))

lemma inner_innerDualVec_left (b : Basis ι ℝ V) (i : ι) (y : V) :
    inner ℝ (innerDualVec b i) y = b.repr y i := by
  simp [innerDualVec, InnerProductSpace.toDual_symm_apply]

lemma inner_basis_innerDualVec (b : Basis ι ℝ V) (i j : ι) :
    inner ℝ (b i) (innerDualVec b j) = if i = j then 1 else 0 := by
  rw [real_inner_comm, inner_innerDualVec_left, b.repr_self, Finsupp.single_apply]

lemma linearIndependent_innerDualVec (b : Basis ι ℝ V) :
    LinearIndependent ℝ (innerDualVec b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun v => inner ℝ (b j) v) hc
  simp only [inner_sum, inner_smul_right, inner_basis_innerDualVec, inner_zero_right] at this
  simpa using this

/-- The inner-product dual basis. -/
def innerDualBasis (b : Basis ι ℝ V) : Basis ι ℝ V :=
  Basis.mk (linearIndependent_innerDualVec b)
    ((linearIndependent_innerDualVec b).span_eq_top_of_card_eq_finrank'
      (by rw [finrank_eq_card_basis b])).ge

@[simp] lemma innerDualBasis_apply (b : Basis ι ℝ V) (i : ι) :
    innerDualBasis b i = innerDualVec b i := by
  simp [innerDualBasis]

/-- Biorthogonal bases span dual lattices. -/
lemma dualLattice_span_eq_of_biorthogonal (b d : Basis ι ℝ V)
    (h : ∀ i j, inner ℝ (b i) (d j) = if i = j then (1 : ℝ) else 0) :
    dualLattice (span ℤ (Set.range b)) = span ℤ (Set.range d) := by
  classical
  apply le_antisymm
  · intro w hw
    have hc : ∀ i, inner ℝ (b i) w = d.repr w i := by
      intro i
      conv_lhs => rw [← d.sum_repr w]
      rw [inner_sum]
      simp_rw [inner_smul_right, h]
      simp
    rw [← d.sum_repr w]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨n, hn⟩ := hw (b i) (subset_span ⟨i, rfl⟩)
    rw [← hc i, hn, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rw [span_le]
    rintro _ ⟨j, rfl⟩ x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [h]; split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [inner_add_left, hm, hn]; push_cast; ring⟩
    | smul c x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨c * m, by rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, hm]; simp⟩

lemma dualLattice_span_basis (b : Basis ι ℝ V) :
    dualLattice (span ℤ (Set.range b)) = span ℤ (Set.range (innerDualBasis b)) := by
  classical
  apply dualLattice_span_eq_of_biorthogonal
  intro i j; rw [innerDualBasis_apply, inner_basis_innerDualVec]

lemma dualLattice_span_innerDualBasis (b : Basis ι ℝ V) :
    dualLattice (span ℤ (Set.range (innerDualBasis b))) = span ℤ (Set.range b) := by
  classical
  apply dualLattice_span_eq_of_biorthogonal
  intro i j
  rw [innerDualBasis_apply, real_inner_comm, inner_basis_innerDualVec]
  simp [eq_comm]

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A chosen real basis of `V` which is a `ℤ`-basis of `Λ`. -/
def latticeBasis : Basis (Free.ChooseBasisIndex ℤ Λ) ℝ V :=
  (Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ

instance : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
instance : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ

lemma span_latticeBasis : span ℤ (Set.range (latticeBasis Λ)) = Λ :=
  Basis.ofZLatticeBasis_span ℝ Λ _

lemma dualLattice_eq_span : dualLattice Λ = span ℤ (Set.range (innerDualBasis (latticeBasis Λ))) := by
  conv_lhs => rw [← span_latticeBasis Λ]
  exact dualLattice_span_basis _

instance instDiscreteTopologyDualLattice : DiscreteTopology (dualLattice Λ) := by
  rw [dualLattice_eq_span]; infer_instance

instance instIsZLatticeDualLattice : IsZLattice ℝ (dualLattice Λ) where
  span_top := by
    rw [dualLattice_eq_span]
    exact (instIsZLatticeRealSpan (innerDualBasis (latticeBasis Λ))).span_top

/-- Biduality `(Λ^#)^# = Λ`. -/
theorem dualLattice_dualLattice : dualLattice (dualLattice Λ) = Λ := by
  rw [dualLattice_eq_span Λ, dualLattice_span_innerDualBasis, span_latticeBasis]

end ArithCoh
