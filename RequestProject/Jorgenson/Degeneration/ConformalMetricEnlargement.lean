module
public import RequestProject.Jorgenson.Degeneration.ConformalMetricRechart

/-! An enlarged holomorphic atlas reads the SAME original conformal metric.
Old coefficients agree on their whole original targets; every new coefficient
is the literal previously produced rechart coefficient. -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open Plumbing
variable {M ι κ : Type*} [TopologicalSpace M]
variable {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
variable (d : κ → OpenPartialHomeomorph M ℂ)
variable (hhol : ∀ i j, transition (Sum.elim c d) i j ∈ complexGroupoid)

include hhol

theorem enlargement_holomorphic : ∀ i j,
    transition (Sum.elim c (Sum.elim c d)) i j ∈ complexGroupoid := by
  rintro (i | i) (j | j)
  · exact hhol (Sum.inl i) (Sum.inl j)
  · exact hhol (Sum.inl i) j
  · exact hhol i (Sum.inl j)
  · exact hhol i j

def AtlasMetric.enlarged : AtlasMetric (Sum.elim c d) :=
  A.rechart (Sum.elim c d)
    (enlargement_holomorphic d hhol)
    (fun p => let ⟨i,hi⟩ := A.cover p; ⟨Sum.inl i,hi⟩)

theorem AtlasMetric.enlarged_weight_old (i : ι) {z : ℂ} (hz : z ∈ (c i).target) :
    (A.enlarged d hhol).weight (Sum.inl i) z = A.weight i z := by
  have hh := A.readWeight_eq (Sum.elim c d)
    (enlargement_holomorphic d hhol)
    (Sum.inl i) hz i ((c i).map_target hz)
  have hd : deriv (transition (Sum.elim c (Sum.elim c d))
      (Sum.inr (Sum.inl i)) (Sum.inl i)) z = 1 :=
    transition_deriv_self c i hz
  change (A.enlarged d hhol).weight (Sum.inl i) z = _ at hh
  rw [hd] at hh
  change (A.enlarged d hhol).weight (Sum.inl i) z =
    Complex.normSq 1 * A.weight i ((c i) ((c i).symm z)) at hh
  rw [(c i).right_inv hz,Complex.normSq_one,one_mul] at hh
  exact hh

theorem AtlasMetric.enlarged_weight_new (i : κ) (z : ℂ) :
    (A.enlarged d hhol).weight (Sum.inr i) z = A.readWeight d i z := rfl

end ArithCoh.Jorgenson.Degeneration.Conformal
