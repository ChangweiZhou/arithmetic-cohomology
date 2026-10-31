module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric

/-! # Gluing actual conformal metrics on an open cover

The forward overlap tensor law suffices: the reverse law follows from the
actual inverse derivative identity. Thus this constructs a metric on the
covering atlas, without assuming that such a global metric already exists.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Conformal

open ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X Y M ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]

/-- The atlas lifted from the two open pieces. -/
def liftedChart {f : X → M} {g : Y → M} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (cx : ι → OpenPartialHomeomorph X ℂ) (cy : κ → OpenPartialHomeomorph Y ℂ) :
    ι ⊕ κ → OpenPartialHomeomorph M ℂ
  | .inl i => (cx i).lift_openEmbedding hf
  | .inr j => (cy j).lift_openEmbedding hg

/-- A global metric on a two-piece covering atlas, from the two local metrics
and their verified tensor law on the actual overlap. -/
def glueAtlasMetric {f : X → M} {g : Y → M} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (cx : ι → OpenPartialHomeomorph X ℂ) (cy : κ → OpenPartialHomeomorph Y ℂ)
    (AX : AtlasMetric cx) (AY : AtlasMetric cy)
    (hcover : ∀ p : M, (∃ x, f x = p) ∨ ∃ y, g y = p)
    (hhol : ∀ i j, transition (liftedChart hf hg cx cy) i j ∈ complexGroupoid)
    (hcross : ∀ i j z, z ∈ (transition (liftedChart hf hg cx cy) (Sum.inl i) (Sum.inr j)).source →
      AX.weight i z = Complex.normSq
        (deriv (transition (liftedChart hf hg cx cy) (Sum.inl i) (Sum.inr j)) z) *
          AY.weight j (transition (liftedChart hf hg cx cy) (Sum.inl i) (Sum.inr j) z)) :
    AtlasMetric (liftedChart hf hg cx cy) where
  cover p := by
    rcases hcover p with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · obtain ⟨i, hi⟩ := AX.cover x
      exact ⟨Sum.inl i, ⟨x, hi, rfl⟩⟩
    · obtain ⟨j, hj⟩ := AY.cover y
      exact ⟨Sum.inr j, ⟨y, hj, rfl⟩⟩
  holomorphic := hhol
  weight := Sum.elim AX.weight AY.weight
  smooth := by
    intro i
    cases i with
    | inl i => exact AX.smooth i
    | inr j => exact AY.smooth j
  positive := by
    intro i z hz
    cases i with
    | inl i => exact AX.positive i z hz
    | inr j => exact AY.positive j z hz
  transform := by
    intro a b z hz
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [transition, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
        exact AX.transform i j z hz
      | inr j => exact hcross i j z hz
    | inr j =>
      cases b with
      | inr k =>
        simp only [transition, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
        exact AY.transform j k z hz
      | inl i =>
        let C := liftedChart hf hg cx cy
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
        change AX.weight i (transition C (Sum.inr j) (Sum.inl i) z) =
          Complex.normSq (deriv (transition C (Sum.inl i) (Sum.inr j))
            (transition C (Sum.inr j) (Sum.inl i) z)) *
              AY.weight j (transition C (Sum.inl i) (Sum.inr j)
                (transition C (Sum.inr j) (Sum.inl i) z)) at hh
        rw [hback] at hh
        have hj := congrArg Complex.normSq (transition_deriv_inverse C hhol (Sum.inr j) (Sum.inl i) hz)
        rw [Complex.normSq_mul, Complex.normSq_one] at hj
        change AY.weight j z = Complex.normSq (deriv (transition C (Sum.inr j) (Sum.inl i)) z) *
          AX.weight i (transition C (Sum.inr j) (Sum.inl i) z)
        linear_combination
          -Complex.normSq (deriv (transition C (Sum.inr j) (Sum.inl i)) z) * hh - AY.weight j z * hj

end ArithCoh.Jorgenson.Degeneration.Conformal
