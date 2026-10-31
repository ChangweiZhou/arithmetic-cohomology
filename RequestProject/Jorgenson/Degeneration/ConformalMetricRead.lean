module
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Read the SAME conformal metric in any compatible holomorphic chart.
The pointwise choice of an original chart is eliminated on every true overlap
by the actual derivative cocycle and original metric tensor law. -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open Plumbing
variable {M ι κ : Type*} [TopologicalSpace M]
variable {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
variable (d : κ → OpenPartialHomeomorph M ℂ)
variable (hhol : ∀ i j, transition (Sum.elim c d) i j ∈ complexGroupoid)

def AtlasMetric.readWeight (i : κ) (z : ℂ) : ℝ :=
  let p := (d i).symm z
  let k := (A.cover p).choose
  Complex.normSq (deriv (transition (Sum.elim c d) (.inr i) (.inl k)) z) *
    A.weight k ((c k) p)

include hhol in
theorem AtlasMetric.readWeight_eq (i : κ) {z : ℂ} (hz : z ∈ (d i).target)
    (j : ι) (hj : (d i).symm z ∈ (c j).source) :
    A.readWeight d i z =
      Complex.normSq (deriv (transition (Sum.elim c d) (.inr i) (.inl j)) z) *
        A.weight j ((c j) ((d i).symm z)) := by
  let C := Sum.elim c d
  let p := (d i).symm z
  let k := (A.cover p).choose
  have hk : p ∈ (c k).source := (A.cover p).choose_spec
  have hzj : z ∈ (transition C (.inr i) (.inl j)).source := ⟨hz,hj⟩
  have hzk : z ∈ (transition C (.inr i) (.inl k)).source := ⟨hz,hk⟩
  have hcoc := transition_deriv_cocycle C hhol (.inr i) (.inl k) (.inl j) hzk hzj
  have hkj : (c k) p ∈ (transition c k j).source := by
    refine ⟨(c k).map_source hk,?_⟩
    change (c k).symm ((c k) p) ∈ (c j).source
    rw [(c k).left_inv hk]
    exact hj
  have ha := A.transform k j ((c k) p) hkj
  have hv : transition c k j ((c k) p) = (c j) p := by
    change (c j) ((c k).symm ((c k) p)) = _
    rw [(c k).left_inv hk]
  rw [hv] at ha
  change deriv (transition C (.inr i) (.inl j)) z =
    deriv (transition c k j) ((c k) p) * deriv (transition C (.inr i) (.inl k)) z at hcoc
  change Complex.normSq (deriv (transition C (.inr i) (.inl k)) z) * A.weight k ((c k) p) = _
  rw [hcoc,Complex.normSq_mul,ha]
  ring

include hhol in
theorem AtlasMetric.readWeight_positive (i : κ) {z : ℂ} (hz : z ∈ (d i).target) :
    0 < A.readWeight d i z := by
  let p := (d i).symm z
  let k := (A.cover p).choose
  have hk : p ∈ (c k).source := (A.cover p).choose_spec
  have hzk : z ∈ (transition (Sum.elim c d) (.inr i) (.inl k)).source := ⟨hz,hk⟩
  rw [A.readWeight_eq d hhol i hz k hk]
  apply mul_pos _ (A.positive k _ ((c k).map_source hk))
  rw [Complex.normSq_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (transition_deriv_ne_zero _ hhol _ _ hzk))

end ArithCoh.Jorgenson.Degeneration.Conformal
