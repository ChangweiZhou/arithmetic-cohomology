import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Uniformity checks for covering arguments

These are unconditional logical and linear-algebraic checks on proposed
covering strategies.  The indexed families below are explicit infinite real
fibers, and the maps are actual continuous linear endomorphisms of a
one-dimensional real normed space.  They are not asserted to be moduli
families or Prym multiplication maps.

Likewise, degree scaling is a calculation on supplied real numbers.  A
geometric use must separately identify the stable Hodge and boundary degrees
with their pullbacks, counting node thickness and retaining local correction
terms.  None of the statements constructs a curve or an arithmetic model.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymCanonicalCover

section FamilyConstants

/-- A real-valued excess with one constant value on each infinite fiber. -/
def indexedExcess (p : ℕ × ℝ) : ℝ := p.1

def indexedFamily (n : ℕ) : Set (ℕ × ℝ) := {p | p.1 = n}

/-- Each family has a bound, allowed to depend on its index. -/
theorem indexedFamily_bounded (n : ℕ) :
    ∃ C : ℝ, ∀ p ∈ indexedFamily n, indexedExcess p ≤ C := by
  refine ⟨n, ?_⟩
  intro p hp
  change p.1 = n at hp
  simp [indexedExcess, hp]

/-- The families cover every point, and every point belongs to exactly one. -/
theorem indexedFamily_partition (p : ℕ × ℝ) :
    ∃! n : ℕ, p ∈ indexedFamily n := by
  refine ⟨p.1, rfl, ?_⟩
  intro n hn
  exact hn.symm

/-- The counterexample does not rely on finite parameter sets. -/
theorem indexedFamily_infinite (n : ℕ) : (indexedFamily n).Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun x : ℝ => (n, x))
  · intro x y h
    exact congrArg Prod.snd h
  · intro x
    rfl

/-- Even a partition into infinite bounded families has no global bound. -/
theorem indexedExcess_not_uniform :
    ¬ ∃ C : ℝ, ∀ p : ℕ × ℝ, indexedExcess p ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC (n, 0)
  change (n : ℝ) ≤ C at h
  exact (not_le_of_gt hn) h

/-- All quantifiers of the explicit partition counterexample in one result. -/
theorem familywise_does_not_imply_uniform :
    (∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ indexedFamily n, indexedExcess p ≤ C) ∧
    (∀ p : ℕ × ℝ, ∃! n : ℕ, p ∈ indexedFamily n) ∧
    (∀ n : ℕ, (indexedFamily n).Infinite) ∧
    ¬ (∃ C : ℝ, ∀ p : ℕ × ℝ, indexedExcess p ≤ C) :=
  ⟨indexedFamily_bounded, indexedFamily_partition,
    indexedFamily_infinite, indexedExcess_not_uniform⟩

/-- Any real-valued excess is bounded on a finite parameter set; no
geometric or arithmetic estimate is required for this conclusion. -/
theorem bound_on_finite_parameters {X : Type*} (S : Set X)
    (hS : S.Finite) (excess : X → ℝ) :
    ∃ C : ℝ, ∀ x ∈ S, excess x ≤ C := by
  obtain ⟨C, hC⟩ := (hS.image excess).bddAbove
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

theorem finite_families_have_familywise_bounds {I X : Type*}
    (families : I → Set X) (hFinite : ∀ i, (families i).Finite)
    (excess : X → ℝ) :
    ∀ i, ∃ C : ℝ, ∀ x ∈ families i, excess x ≤ C :=
  fun i => bound_on_finite_parameters (families i) (hFinite i) excess

/-- Finitely many covering families do permit a common bound.  This
identifies the finite-index hypothesis missing from the counterexample. -/
theorem uniform_bound_of_finitely_many_families {I X : Type*} [Finite I]
    (families : I → Set X) (excess : X → ℝ)
    (hCover : ∀ x, ∃ i, x ∈ families i)
    (hBounds : ∀ i, ∃ C : ℝ, ∀ x ∈ families i, excess x ≤ C) :
    ∃ C : ℝ, ∀ x, excess x ≤ C := by
  classical
  choose C hC using hBounds
  obtain ⟨U, hU⟩ := (Set.finite_range C).bddAbove
  refine ⟨U, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hCover x
  exact (hC i x hi).trans (hU ⟨i, rfl⟩)

end FamilyConstants

section MetricConstants

/-- Scalar multiplication as an actual continuous linear map. -/
def rankOneScaling (r : ℝ) : ℝ →L[ℝ] ℝ :=
  r • ContinuousLinearMap.id ℝ ℝ

theorem rankOneScaling_apply (r x : ℝ) : rankOneScaling r x = r * x := by
  simp [rankOneScaling, smul_eq_mul]

theorem rankOneScaling_bijective {r : ℝ} (hr : r ≠ 0) :
    Function.Bijective (rankOneScaling r) := by
  constructor
  · intro x y h
    apply mul_left_cancel₀ hr
    simpa only [rankOneScaling_apply] using h
  · intro y
    refine ⟨y / r, ?_⟩
    rw [rankOneScaling_apply]
    field_simp

theorem rankOneScaling_det (r : ℝ) :
    LinearMap.det (rankOneScaling r).toLinearMap = r := by
  change LinearMap.det (r • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = r
  simp

theorem rankOneScaling_norm (r : ℝ) : ‖rankOneScaling r‖ = |r| := by
  simp [rankOneScaling, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]

/-- Bijective rank-one maps can simultaneously have arbitrarily small
operator norm and determinant norm.  Nonvanishing alone is not quantitative. -/
theorem arbitrarily_small_bijective_rank_one (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ →L[ℝ] ℝ, Function.Bijective f ∧
      0 < ‖f‖ ∧ ‖f‖ < ε ∧
      LinearMap.det f.toLinearMap ≠ 0 ∧
      ‖LinearMap.det f.toLinearMap‖ = ‖f‖ := by
  have hr : 0 < ε / 2 := by positivity
  refine ⟨rankOneScaling (ε / 2), rankOneScaling_bijective hr.ne', ?_⟩
  rw [rankOneScaling_norm, rankOneScaling_det, abs_of_pos hr, Real.norm_eq_abs,
    abs_of_pos hr]
  exact ⟨hr, by linarith, hr.ne', rfl⟩

/-- No positive determinant lower bound follows from surjectivity of
continuous linear maps of this fixed one-dimensional normed space. -/
theorem no_uniform_det_bound_from_surjectivity :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ →L[ℝ] ℝ,
      Function.Surjective f → c ≤ ‖LinearMap.det f.toLinearMap‖ := by
  rintro ⟨c, hc, hBound⟩
  obtain ⟨f, hBij, _, hSmall, _, hNorm⟩ :=
    arbitrarily_small_bijective_rank_one c hc
  have h := hBound f hBij.2
  rw [hNorm] at h
  exact (not_le_of_gt hSmall) h

/-- The same obstruction already applies to the operator norm. -/
theorem no_uniform_operator_bound_from_surjectivity :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ →L[ℝ] ℝ,
      Function.Surjective f → c ≤ ‖f‖ := by
  rintro ⟨c, hc, hBound⟩
  obtain ⟨f, hBij, _, hSmall, _, _⟩ :=
    arbitrarily_small_bijective_rank_one c hc
  exact (not_le_of_gt hSmall) (hBound f hBij.2)

end MetricConstants

section DegreeScaling

/-- Geometric Noether slope computed from supplied Hodge and boundary degrees. -/
def geometricSlope (hodge boundary : ℝ) : ℝ :=
  (12 * hodge - boundary) / boundary

/-- Once both degrees scale by the same nonzero cover degree, the slope
is unchanged.  The geometric pullback statements are not assumptions hidden
inside the definition of the slope. -/
theorem geometricSlope_scaling (m hodge boundary : ℝ) (hm : m ≠ 0) :
    geometricSlope (m * hodge) (m * boundary) = geometricSlope hodge boundary := by
  unfold geometricSlope
  have h : 12 * (m * hodge) - m * boundary = m * (12 * hodge - boundary) := by
    ring
  rw [h]
  exact mul_div_mul_left _ _ hm

theorem degree_scaling_excess (m hodge boundary c : ℝ) :
    12 * (m * hodge) - m * boundary - c * (m * boundary) =
      m * (12 * hodge - boundary - c * boundary) := by ring

/-- Positive degree scaling preserves the sign of every linear slope
defect, so reparameterization alone cannot create a saving. -/
theorem degree_scaling_preserves_budget (m hodge boundary c : ℝ) (hm : 0 < m) :
    12 * (m * hodge) - m * boundary ≤ c * (m * boundary) ↔
      12 * hodge - boundary ≤ c * boundary := by
  have h := degree_scaling_excess m hodge boundary c
  constructor <;> intro hBound
  · have hh : m * (12 * hodge - boundary - c * boundary) ≤ 0 := by linarith
    have hx : 12 * hodge - boundary - c * boundary ≤ 0 := by
      nlinarith
    linarith
  · have hx : 12 * hodge - boundary - c * boundary ≤ 0 := by linarith
    have hh := mul_nonpos_of_nonneg_of_nonpos hm.le hx
    linarith

end DegreeScaling

end ArithCoh.Parshin.PrymCanonicalCover
