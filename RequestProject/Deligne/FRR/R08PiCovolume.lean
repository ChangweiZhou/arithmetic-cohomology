import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Constructions.Pi

/-! # R08 (X01 core): the covolume of a product lattice (worker wF2)

`frrR08PiLattice L = Π L_i ⊂ Π E_i` is discrete and full, and **`frrR08_covolume_pi`**:
`covol(Π L_i, Π μ_i) = Π covol(L_i, μ_i)` (fundamental domain `Π F_i`).
-/
noncomputable section
open MeasureTheory Module Set
open scoped BigOperators

namespace ArithCoh.Deligne.FRR

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  (L : ∀ i, Submodule ℤ (E i)) [∀ i, DiscreteTopology (L i)] [∀ i, IsZLattice ℝ (L i)]

/-- The product lattice `Π L_i ⊂ Π E_i`. -/
abbrev frrR08PiLattice : Submodule ℤ (∀ i, E i) := Submodule.pi univ L

omit [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, IsZLattice ℝ (L i)] in
theorem frrR08PiLattice_discrete : DiscreteTopology (frrR08PiLattice L) := by
  let e : frrR08PiLattice L ≃ₜ (∀ i, L i) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i (mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  exact e.symm.discreteTopology

omit [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] in
theorem frrR08PiLattice_span : Submodule.span ℝ (frrR08PiLattice L : Set (∀ i, E i)) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro v -
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hv : v i ∈ Submodule.span ℝ (L i : Set (E i)) := by
    rw [IsZLattice.span_top]; trivial
  have h := Submodule.mem_map_of_mem (f := LinearMap.single ℝ E i) hv
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, hx, rfl⟩
  intro j _
  by_cases hj : j = i
  · subst hj; simpa using hx
  · simp [hj]

instance frrR08PiLattice_discreteInst : DiscreteTopology (frrR08PiLattice L) :=
  frrR08PiLattice_discrete L

instance frrR08PiLattice_isZLattice : IsZLattice ℝ (frrR08PiLattice L) :=
  ⟨frrR08PiLattice_span L⟩

theorem frrR08PiLattice_fundamentalDomain (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)] :
    IsAddFundamentalDomain (frrR08PiLattice L)
      (univ.pi fun i => ZSpan.fundamentalDomain
        ((Module.Free.chooseBasis ℤ (L i)).ofZLatticeBasis ℝ (L i))) (Measure.pi μ) := by
  have hu : ∀ i (x : E i), ∃! g : L i, g +ᵥ x ∈ ZSpan.fundamentalDomain
      ((Module.Free.chooseBasis ℤ (L i)).ofZLatticeBasis ℝ (L i)) := by
    intro i x
    have h := ZSpan.exist_unique_vadd_mem_fundamentalDomain
      ((Module.Free.chooseBasis ℤ (L i)).ofZLatticeBasis ℝ (L i)) x
    convert h
    all_goals exact ((Module.Free.chooseBasis ℤ (L i)).ofZLatticeBasis_span ℝ).symm
  refine IsAddFundamentalDomain.mk' ?_ fun x => ?_
  · exact (MeasurableSet.univ_pi fun i => ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet
  · choose g hg hgu using fun i => hu i (x i)
    refine ⟨⟨fun i => (g i).1, fun i _ => (g i).2⟩, ?_, ?_⟩
    · intro i _
      exact hg i
    · rintro y hy
      apply Subtype.ext
      funext i
      have := hgu i ⟨y.1 i, y.2 i (mem_univ i)⟩ (hy i (mem_univ i))
      exact congrArg Subtype.val this

/-- **Covolume of a product lattice**: `covol(Π L_i) = Π covol(L_i)` for the product measure. -/
theorem frrR08_covolume_pi (μ : ∀ i, Measure (E i)) [∀ i, Measure.IsAddHaarMeasure (μ i)] :
    ZLattice.covolume (frrR08PiLattice L) (Measure.pi μ) =
      ∏ i, ZLattice.covolume (L i) (μ i) := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (frrR08PiLattice_fundamentalDomain L μ),
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ (L i)) (μ i)), measureReal_def]

end ArithCoh.Deligne.FRR
