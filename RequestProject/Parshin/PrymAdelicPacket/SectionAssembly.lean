import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import RequestProject.Parshin.Atlas.Reference

/-!
# One rational section versus independent local frames

The product formula applies to one element of the number field. Independent
archimedean frames leave an explicit transition term. This is proved for
actual metrized fractional ideals. A concrete family over Q shows why bounded
local frame norms and a zero finite degree do not remove that term. It is an
arithmetic-line counterexample to the abstract inference, not a counterexample
to the geometric Prym inequality.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymAdelicPacket

variable {K : Type*} [Field K] [NumberField K]

/-- The local log norms in frames that may vary with the infinite place. -/
def framedLogNorm (L : MetrizedFractionalLine K)
    (frames : InfinitePlace K → K) : ℝ :=
  ∑ w, (w.mult:ℝ)*(Real.log (w (frames w)) + L.logMetric w)

/-- The cost of comparing all local frames with one common rational section. -/
def frameTransition (c : K) (frames : InfinitePlace K → K) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult:ℝ)*Real.log (w (c / frames w))

theorem common_section_log_norm (L : MetrizedFractionalLine K) {c : K}
    (hc : c ≠ 0) (frames : InfinitePlace K → K)
    (hframes : ∀ w, frames w ≠ 0) :
    L.infiniteSectionLogNorm c = framedLogNorm L frames + frameTransition c frames := by
  unfold MetrizedFractionalLine.infiniteSectionLogNorm framedLogNorm frameTransition
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_div₀, Real.log_div ((map_ne_zero w).mpr hc) ((map_ne_zero w).mpr (hframes w))]
  ring

/-- Arithmetic degree is computed from a common section; a choice of locally
favorable frames does not erase their transition cost. -/
theorem degree_eq_framed (L : MetrizedFractionalLine K) {c : K}
    (hc : c ≠ 0) (frames : InfinitePlace K → K)
    (hframes : ∀ w, frames w ≠ 0) :
    L.degree = L.finiteSectionDegree c - framedLogNorm L frames - frameTransition c frames := by
  rw [L.degree_eq_section hc, common_section_log_norm L hc frames hframes]
  ring

/-- With the same section at every place, the transition term vanishes. -/
theorem frameTransition_constant {c : K} (hc : c ≠ 0) :
    frameTransition c (fun _ => c) = 0 := by
  simp [frameTransition, div_self hc]

/-- Local and finite estimates assemble only after accounting for gluing.
This is a conditional consumer of explicit section estimates, not a producer
of a geometric section or of an adelic Prym inequality. -/
theorem degree_upper_from_common_section (L : MetrizedFractionalLine K)
    {c : K} (hc : c ≠ 0) (frames : InfinitePlace K → K)
    (hframes : ∀ w, frames w ≠ 0) (F A T : ℝ)
    (hfinite : L.finiteSectionDegree c ≤ F)
    (harch : -framedLogNorm L frames ≤ A)
    (htransition : -frameTransition c frames ≤ T) :
    L.degree ≤ F+A+T := by
  rw [degree_eq_framed L hc frames hframes]
  linarith

/-- Equivalent form of the missing global estimate, retaining the global
section-divisor and frame-transition terms. -/
theorem degree_upper_iff (L : MetrizedFractionalLine K) {c : K}
    (hc : c ≠ 0) (frames : InfinitePlace K → K)
    (hframes : ∀ w, frames w ≠ 0) (U : ℝ) :
    L.degree ≤ U ↔
      L.finiteSectionDegree c - frameTransition c frames ≤ U + framedLogNorm L frames := by
  rw [degree_eq_framed L hc frames hframes]
  constructor <;> intro h <;> linarith

/-- A unit lattice with the explicit inverse Euclidean norm of the vector
(1,n). We do not assert a geometric Prym interpretation of this test line. -/
def projectiveTestLine (n : ℕ) : MetrizedFractionalLine ℚ where
  lattice := 1
  lattice_ne_zero := one_ne_zero
  logMetric _ := -(1/2:ℝ)*Real.log (1+(n:ℝ)^2)

private theorem rational_weight_sum :
    (∑ w : InfinitePlace ℚ, (w.mult:ℝ)) = 1 := by
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  simp

theorem projectiveTestLine_degree (n : ℕ) :
    (projectiveTestLine n).degree = (1/2:ℝ)*Real.log (1+(n:ℝ)^2) := by
  unfold MetrizedFractionalLine.degree projectiveTestLine
  simp only [map_one, Rat.cast_one, Real.log_one, neg_zero, zero_sub]
  rw [← Finset.sum_mul, rational_weight_sum]
  ring

theorem projectiveTestLine_finite_degree (n : ℕ) :
    (projectiveTestLine n).finiteSectionDegree 1 = 0 := by
  simp [MetrizedFractionalLine.finiteSectionDegree, projectiveTestLine]

theorem projectiveTestLine_local_norm (n : ℕ) :
    framedLogNorm (projectiveTestLine n) (fun _ => (n:ℚ)) =
      Real.log (n:ℝ) - (1/2:ℝ)*Real.log (1+(n:ℝ)^2) := by
  unfold framedLogNorm projectiveTestLine
  simp_rw [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, rational_weight_sum, one_mul]
  ring

theorem projectiveTestLine_local_norm_bounds {n : ℕ} (hn : 0 < n) :
    -(1/2:ℝ)*Real.log 2 ≤ framedLogNorm (projectiveTestLine n) (fun _ => (n:ℚ)) ∧
      framedLogNorm (projectiveTestLine n) (fun _ => (n:ℚ)) ≤ 0 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Atlas.reference_height_bounds (u := (n:ℝ)) (v := 1) (by norm_num)
  rw [abs_of_nonneg (by positivity), max_eq_left hn1] at h
  unfold Atlas.referenceHeight at h
  norm_num at h
  rw [add_comm ((n:ℝ)^2) 1] at h
  rw [projectiveTestLine_local_norm]
  constructor <;> nlinarith [h.1, h.2]

theorem projectiveTestLine_transition (n : ℕ) :
    frameTransition (1:ℚ) (fun _ => (n:ℚ)) = -Real.log (n:ℝ) := by
  unfold frameTransition
  simp_rw [one_div, map_inv₀, InfinitePlace.map_natCast, Real.log_inv]
  rw [← Finset.sum_mul, rational_weight_sum, one_mul]

/-- Choosing the favorable frame as the common section transfers the same
growth to its finite degree, by the actual number field product formula. -/
theorem projectiveTestLine_finite_frame {n : ℕ} (hn : 0 < n) :
    (projectiveTestLine n).finiteSectionDegree (n:ℚ) = Real.log (n:ℝ) := by
  have hnc : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold MetrizedFractionalLine.finiteSectionDegree projectiveTestLine
  simp only [map_one, Rat.cast_one, Real.log_one, sub_zero]
  rw [log_norm_eq_infinite_sum hnc]
  simp_rw [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, rational_weight_sum, one_mul]

theorem projectiveTestLine_degree_unbounded (A : ℝ) :
    ∃ n : ℕ, 0 < n ∧ A < (projectiveTestLine n).degree := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.exp A))
  have hn1 : (1:ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn1)
  have hlog : A < Real.log (n:ℝ) := by
    have hexp : Real.exp A < (n:ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have h := Real.log_lt_log (Real.exp_pos A) hexp
    simpa using h
  have hbound := (projectiveTestLine_local_norm_bounds hnpos).2
  rw [projectiveTestLine_local_norm, ← projectiveTestLine_degree] at hbound
  exact ⟨n, hnpos, lt_of_lt_of_le hlog (by linarith)⟩

/-- Even uniformly bounded local frame norms and zero finite common-section
cost do not bound arithmetic degree unless the transition cost is controlled. -/
theorem local_frame_bounds_insufficient (A : ℝ) :
    ∃ (L : MetrizedFractionalLine ℚ) (frames : InfinitePlace ℚ → ℚ),
      (∀ w, frames w ≠ 0) ∧ L.finiteSectionDegree 1 = 0 ∧
      (-(1/2:ℝ)*Real.log 2 ≤ framedLogNorm L frames ∧ framedLogNorm L frames ≤ 0) ∧
      A < L.degree := by
  obtain ⟨n, hn, hA⟩ := projectiveTestLine_degree_unbounded A
  refine ⟨projectiveTestLine n, fun _ => (n:ℚ), ?_,
    projectiveTestLine_finite_degree n, projectiveTestLine_local_norm_bounds hn, hA⟩
  intro w
  change (n:ℚ) ≠ 0
  exact_mod_cast (Nat.ne_of_gt hn)

end ArithCoh.Parshin.PrymAdelicPacket
