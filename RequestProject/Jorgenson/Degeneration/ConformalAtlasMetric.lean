module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth conformal metrics in holomorphic atlas coordinates

This is the coordinate-density definition used by the repository's compact
complex-fiber heat theory, generalized to the constructed analytic surfaces.
The transition law is the tensor law. Norm and speed invariance below show
that it defines a chart-independent metric on tangent coordinates.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Conformal

open ArithCoh.Jorgenson.Degeneration.Plumbing

variable {M ι : Type*} [TopologicalSpace M]

/-- The actual change of coordinates between two charts. -/
def transition (c : ι → OpenPartialHomeomorph M ℂ) (i j : ι) := (c i).symm.trans (c j)

theorem groupoid_contDiff {e : OpenPartialHomeomorph ℂ ℂ} (he : e ∈ complexGroupoid) :
    ContDiffOn ℂ ∞ e e.source := by
  rw [complexGroupoid, contDiffGroupoid, mem_groupoid_of_pregroupoid] at he
  simpa only [contDiffPregroupoid, complexModel, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_def, Set.preimage_id,
    Set.range_id, Set.inter_univ] using he.1

theorem transition_hasDerivAt (c : ι → OpenPartialHomeomorph M ℂ)
    (hc : ∀ i j, transition c i j ∈ complexGroupoid) (i j : ι) {z : ℂ}
    (hz : z ∈ (transition c i j).source) :
    HasDerivAt (transition c i j) (deriv (transition c i j) z) z :=
  ((groupoid_contDiff (hc i j)).contDiffAt ((transition c i j).open_source.mem_nhds hz)).differentiableAt
    (by simp) |>.hasDerivAt

theorem transition_deriv_self (c : ι → OpenPartialHomeomorph M ℂ) (i : ι) {z : ℂ}
    (hz : z ∈ (c i).target) : deriv (transition c i i) z = 1 := by
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ (c i).target := (c i).open_target.mem_nhds hz
  have heq : (transition c i i : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    hmem.mono fun w hw => (c i).right_inv hw
  exact ((hasDerivAt_id z).congr_of_eventuallyEq heq).deriv

theorem transition_deriv_cocycle (c : ι → OpenPartialHomeomorph M ℂ)
    (hc : ∀ i j, transition c i j ∈ complexGroupoid) (i j k : ι) {z : ℂ}
    (hij : z ∈ (transition c i j).source) (hik : z ∈ (transition c i k).source) :
    deriv (transition c i k) z = deriv (transition c j k) (transition c i j z) *
      deriv (transition c i j) z := by
  have hpj : (c i).symm z ∈ (c j).source := hij.2
  have hpk : (c i).symm z ∈ (c k).source := hik.2
  have hjk : transition c i j z ∈ (transition c j k).source := by
    refine ⟨(c j).map_source hpj, ?_⟩
    change (c j).symm ((c j) ((c i).symm z)) ∈ (c k).source
    rw [(c j).left_inv hpj]
    exact hpk
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ (transition c i j).source ∩ (transition c i k).source :=
    ((transition c i j).open_source.inter (transition c i k).open_source).mem_nhds ⟨hij,hik⟩
  have heq : (transition c i k : ℂ → ℂ) =ᶠ[𝓝 z] (transition c j k ∘ transition c i j) := by
    filter_upwards [hmem] with w hw
    have hpjw : (c i).symm w ∈ (c j).source := hw.1.2
    change (c k) ((c i).symm w) = (c k) ((c j).symm ((c j) ((c i).symm w)))
    rw [(c j).left_inv hpjw]
  exact (((transition_hasDerivAt c hc j k hjk).comp z
    (transition_hasDerivAt c hc i j hij)).congr_of_eventuallyEq heq).deriv

theorem transition_deriv_inverse (c : ι → OpenPartialHomeomorph M ℂ)
    (hc : ∀ i j, transition c i j ∈ complexGroupoid) (i j : ι) {z : ℂ}
    (hz : z ∈ (transition c i j).source) :
    deriv (transition c j i) (transition c i j z) * deriv (transition c i j) z = 1 := by
  have h := transition_deriv_cocycle c hc i j i hz ⟨hz.1, (c i).map_target hz.1⟩
  rw [transition_deriv_self c i hz.1] at h
  exact h.symm

theorem transition_deriv_ne_zero (c : ι → OpenPartialHomeomorph M ℂ)
    (hc : ∀ i j, transition c i j ∈ complexGroupoid) (i j : ι) {z : ℂ}
    (hz : z ∈ (transition c i j).source) : deriv (transition c i j) z ≠ 0 := by
  intro hzero
  have h := transition_deriv_inverse c hc i j hz
  rw [hzero, mul_zero] at h
  exact zero_ne_one h

/-- A smooth positive conformal metric on an actual covering holomorphic
atlas. The weight in each chart is the coefficient of |dz|². -/
structure AtlasMetric (c : ι → OpenPartialHomeomorph M ℂ) where
  cover : ∀ p : M, ∃ i, p ∈ (c i).source
  holomorphic : ∀ i j, transition c i j ∈ complexGroupoid
  weight : ι → ℂ → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (weight i) (c i).target
  positive : ∀ i z, z ∈ (c i).target → 0 < weight i z
  transform : ∀ i j z, z ∈ (transition c i j).source →
    weight i z = Complex.normSq (deriv (transition c i j) z) * weight j (transition c i j z)

/-- Chartwise squared norm of a tangent-coordinate vector. -/
def AtlasMetric.normSq {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (i : ι) (z v : ℂ) : ℝ := A.weight i z * Complex.normSq v

theorem AtlasMetric.normSq_invariant {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (i j : ι) {z : ℂ} (hz : z ∈ (transition c i j).source) (v : ℂ) :
    A.normSq i z v = A.normSq j (transition c i j z) (deriv (transition c i j) z * v) := by
  rw [AtlasMetric.normSq, AtlasMetric.normSq, A.transform i j z hz, Complex.normSq_mul]
  ring

def AtlasMetric.speed {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (i : ι) (z v : ℂ) : ℝ := Real.sqrt (A.weight i z) * ‖v‖

theorem AtlasMetric.speed_invariant {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (i j : ι) {z : ℂ} (hz : z ∈ (transition c i j).source) (v : ℂ) :
    A.speed i z v = A.speed j (transition c i j z) (deriv (transition c i j) z * v) := by
  unfold AtlasMetric.speed
  rw [A.transform i j z hz, Real.sqrt_mul (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), norm_mul]
  ring

end ArithCoh.Jorgenson.Degeneration.Conformal
