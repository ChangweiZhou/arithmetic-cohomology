module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentials
public import RequestProject.Jorgenson.Degeneration.ConformalMetricGluing

/-! # Gluing holomorphic differentials on actual open covers

The forward derivative covector law on the overlap suffices. The reverse law
is derived from the actual inverse derivative, as for the already built metric.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface Conformal Plumbing

universe u v w
variable {X : Type u} {Y : Type v} {M : Type (max u v)} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
variable {f : X → M} {g : Y → M}
variable (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
variable (SX : FiniteHolAtlas X) (SY : FiniteHolAtlas Y)
variable (hcover : ∀ p : M, (∃ x, f x = p) ∨ ∃ y, g y = p)
variable (hhol : ∀ i j, transition (liftedChart hf hg SX.chart SY.chart) i j ∈ complexGroupoid)

def gluedAtlas : FiniteHolAtlas M where
  ι := SX.ι ⊕ SY.ι
  fintype := by letI := SX.fintype; letI := SY.fintype; infer_instance
  chart := liftedChart hf hg SX.chart SY.chart
  cover p := by
    rcases hcover p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨i, hi⟩ := SX.cover x
      exact ⟨Sum.inl i, ⟨x, hi, rfl⟩⟩
    · obtain ⟨j, hj⟩ := SY.cover y
      exact ⟨Sum.inr j, ⟨y, hj, rfl⟩⟩
  holo := hhol

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Construct a global holomorphic differential on the actual open-cover
atlas from the two local differentials and their forward overlap identity. -/
def glue (ωX : Differential SX E) (ωY : Differential SY E)
    (hcross : ∀ i j z, z ∈
      (transition (liftedChart hf hg SX.chart SY.chart) (Sum.inl i) (Sum.inr j)).source →
      coefficient ωX i z =
        deriv (transition (liftedChart hf hg SX.chart SY.chart) (Sum.inl i) (Sum.inr j)) z •
        coefficient ωY j
          (transition (liftedChart hf hg SX.chart SY.chart) (Sum.inl i) (Sum.inr j) z)) :
    Differential (gluedAtlas hf hg SX SY hcover hhol) E := by
  refine ⟨Sum.elim (coefficient ωX) (coefficient ωY), ?_, ?_⟩
  · intro a
    cases a with
    | inl i => exact coefficient_holomorphic ωX i
    | inr j => exact coefficient_holomorphic ωY j
  · intro a b z hz
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [gluedAtlas, transition, liftedChart,
          OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
        exact coefficient_transform ωX i j hz
      | inr j => exact hcross i j z hz
    | inr j =>
      cases b with
      | inr k =>
        simp only [gluedAtlas, transition, liftedChart,
          OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
        exact coefficient_transform ωY j k hz
      | inl i =>
        let C := liftedChart hf hg SX.chart SY.chart
        have hpoint : (C (Sum.inr j)).symm z ∈ (C (Sum.inl i)).source := hz.2
        have hw : transition C (Sum.inr j) (Sum.inl i) z ∈
            (transition C (Sum.inl i) (Sum.inr j)).source := by
          refine ⟨(C (Sum.inl i)).map_source hpoint, ?_⟩
          change (C (Sum.inl i)).symm ((C (Sum.inl i)) ((C (Sum.inr j)).symm z)) ∈
            (C (Sum.inr j)).source
          rw [(C (Sum.inl i)).left_inv hpoint]
          exact (C (Sum.inr j)).map_target hz.1
        have hback : transition C (Sum.inl i) (Sum.inr j)
            (transition C (Sum.inr j) (Sum.inl i) z) = z := by
          change (C (Sum.inr j)) ((C (Sum.inl i)).symm
            ((C (Sum.inl i)) ((C (Sum.inr j)).symm z))) = z
          rw [(C (Sum.inl i)).left_inv hpoint, (C (Sum.inr j)).right_inv hz.1]
        have hh := hcross i j (transition C (Sum.inr j) (Sum.inl i) z) hw
        rw [hback] at hh
        change coefficient ωY j z = deriv (transition C (Sum.inr j) (Sum.inl i)) z •
          coefficient ωX i (transition C (Sum.inr j) (Sum.inl i) z)
        rw [hh, smul_smul, mul_comm]
        rw [transition_deriv_inverse C hhol (Sum.inr j) (Sum.inl i) hz, one_smul]

end ArithCoh.Jorgenson.Degeneration.Differentials
