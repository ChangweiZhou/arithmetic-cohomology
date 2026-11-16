import RequestProject.Faltings.IntersectionMatrix
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

/-!
# Zhang (1992), §§6–9: the intersection-theoretic deductions

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992). This module proves the parts of §§6–9 which are deductions from
the intersection pairing, once the deep inputs are supplied:

* §8, first paragraph: `L'·L' ≥ 0` for a relatively and horizontally
  semipositive `L'`, from the effectivity consequence of Theorem 2.1
  (Faltings–Gillet–Soulé) — `selfIntersection_nonneg_of_twists`.
* Theorem 6.3: the bounds `2 e'_L ≥ L²/deg L_ℚ ≥ e_L + e'_L` for the
  absolute minimum `e_L` and the essential minimum `e'_L` of the height,
  from the two section-existence inputs used in §8 —
  `zhang_successive_minima`.
* The step `6.5 + 6.3 ⇒ 6.2`: positive self-intersection forces the
  essential minimum to be positive, hence small points are finite —
  `finite_small_points_of_selfIntersection_pos`.
* The algebraic core of the proof of Theorem 6.5 (§9) —
  `pairwise_zero_of_sum_square_zero`, `sq_sub_eq_zero_of_sum_square_zero`.
* The sign argument in the proof of Theorem 7.1 (Faltings–Hriljac), with
  the vertical term given by Faltings's fibre intersection matrices, reused
  from the Faltings branch — `faltingsHriljac_nonpos`,
  `faltingsHriljac_eq_zero_iff`.

The intersection pairing is an arbitrary symmetric real bilinear form on
`P` (thought of as `\widehat{Pic}(X) ⊗ ℝ`). The deep geometric inputs
appear as explicit hypotheses named after the result of the paper they
come from; none of them is proved here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

/-! ## §8: `L'·L' ≥ 0` -/

section Hodge

variable {P : Type*} [AddCommGroup P] [Module ℝ P]
variable (B : LinearMap.BilinForm ℝ P)

theorem bilin_twist_self (hB : B.IsSymm) (L M : P) (a b : ℝ) :
    B (b • L + a • M) (b • L + a • M) =
      b ^ 2 * B L L + 2 * a * b * B L M + a ^ 2 * B M M := by
  have hML : B M L = B L M := by rw [← hB.eq L M]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hML]
  ring

theorem bilin_left_twist (L M : P) (a b : ℝ) :
    B L (b • L + a • M) = b * B L L + a * B L M := by
  simp [map_add, map_smul, smul_eq_mul]

/-- **The numerical core of Zhang, §8.** Let `A = L·L`, `C = L·M`,
`D = M·M` with `D > 0` and `C ≥ 0`. If for all positive integers `a, b`
the positivity `(bL + aM)² = b²A + 2abC + a²D > 0` forces
`L·(bL + aM) = bA + aC ≥ 0`, then `A ≥ 0`. Only `a, b > 0` are used. -/
theorem quadratic_twist_nonneg (A C D : ℝ) (hMM : 0 < D) (hLM : 0 ≤ C)
    (h21 : ∀ a b : ℕ, 0 < a → 0 < b →
      0 < (b : ℝ) ^ 2 * A + 2 * a * b * C + (a : ℝ) ^ 2 * D →
      0 ≤ (b : ℝ) * A + a * C) :
    0 ≤ A := by
  by_contra hneg
  push_neg at hneg
  rcases hLM.lt_or_eq with hCpos | hC0
  · -- `t₁ = -A/C` satisfies `A + t₁ C = 0` and `p(t₁) > 0`
    set t₁ := -A / C with ht₁
    have ht₁pos : 0 < t₁ := div_pos (by linarith) hCpos
    have hAt : A + t₁ * C = 0 := by rw [ht₁]; field_simp; ring
    set p : ℝ → ℝ := fun t => A + 2 * C * t + D * t ^ 2 with hp
    have hpt₁ : 0 < p t₁ := by
      simp only [hp]
      have : A + 2 * C * t₁ = -A := by linarith
      rw [this]; nlinarith [sq_nonneg t₁]
    set K := 2 * C + 2 * D * t₁ + 1 with hK
    have hKpos : 0 < K := by positivity
    set δ := min t₁ (p t₁ / K) with hδ
    have hδpos : 0 < δ := lt_min ht₁pos (div_pos hpt₁ hKpos)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t₁ - δ < t₁ by linarith)
    have hqpos : (0 : ℝ) < q := by
      have := min_le_left t₁ (p t₁ / K); linarith
    have hpq : 0 < p q := by
      have hdiff : p q = p t₁ - (t₁ - q) * (2 * C + D * (q + t₁)) := by
        simp only [hp]; ring
      have h1 : (t₁ - q) * (2 * C + D * (q + t₁)) ≤ (t₁ - q) * (K - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        simp only [hK]; nlinarith
      have h2 : (t₁ - q) * K < p t₁ := by
        have hlt : t₁ - q < p t₁ / K :=
          lt_of_lt_of_le (by linarith) (min_le_right t₁ (p t₁ / K))
        rwa [lt_div_iff₀ hKpos] at hlt
      nlinarith
    -- write `q = a / b`
    have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hqpos)
    set a : ℕ := q.num.toNat with ha
    set b : ℕ := q.den with hb
    have hbpos : 0 < b := q.den_pos
    have hapos : 0 < a := by rw [ha]; omega
    have hqab : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      rw [ha, hb]
      have : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum.le
      rw [this]; exact_mod_cast (Rat.num_div_den q).symm
    have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
    have haR : (a : ℝ) = q * b := by rw [hqab]; field_simp
    have key := h21 a b hapos hbpos (by
      rw [haR]
      have : (b : ℝ) ^ 2 * A + 2 * (q * b) * b * C + (q * b) ^ 2 * D =
          (b : ℝ) ^ 2 * p q := by simp only [hp]; ring
      rw [this]; positivity)
    rw [haR] at key
    have : A + q * C < 0 := by nlinarith
    nlinarith
  · -- `C = 0`: take `b = 1` and `a` large
    obtain ⟨a, ha⟩ := exists_nat_gt (-A / D + 1)
    have haR : (1 : ℝ) ≤ a := by
      have : 0 ≤ -A / D := div_nonneg (by linarith) hMM.le
      linarith
    have hapos : 0 < a := by exact_mod_cast (lt_of_lt_of_le one_pos haR)
    have key := h21 a 1 hapos one_pos (by
      push_cast
      rw [← hC0]
      have h1 : -A / D < a := by linarith
      rw [div_lt_iff₀ hMM] at h1
      nlinarith)
    push_cast at key
    rw [← hC0] at key
    linarith

/-- **Zhang, §8, lower bound `L'·L' ≥ 0`.** Let `M` be ample, so
`M·M > 0`, and `L'·M ≥ 0`. Theorem 2.1 (Faltings–Gillet–Soulé) applied to
`L'' = L'^{⊗ b} ⊗ M^{⊗ a}` makes a power of `L''` effective whenever
`L''·L'' > 0`; since `L'` is relatively and horizontally semipositive,
this gives `L'·L'' ≥ 0`. That consequence is the hypothesis `h21`. -/
theorem selfIntersection_nonneg_of_twists (hB : B.IsSymm) (L M : P)
    (hMM : 0 < B M M) (hLM : 0 ≤ B L M)
    (h21 : ∀ a b : ℕ, 0 < b →
      0 < B ((b : ℝ) • L + (a : ℝ) • M) ((b : ℝ) • L + (a : ℝ) • M) →
      0 ≤ B L ((b : ℝ) • L + (a : ℝ) • M)) :
    0 ≤ B L L := by
  refine quadratic_twist_nonneg (B L L) (B L M) (B M M) hMM hLM fun a b _ hb hpos => ?_
  have key := h21 a b hb (by rw [bilin_twist_self B hB]; linarith)
  rw [bilin_left_twist] at key
  exact key

end Hodge

/-! ## Essential minima and Theorem 6.3 -/

section Minima

variable {X : Type*} (h : X → ℝ)

/-- Zhang's `e'_L(X_ℚ) = lim inf_{x ∈ X(ℚ̄)} h_L(x)`, written as the
supremum of the `c` for which only finitely many points have height `< c`. -/
def essentialMinimum : ℝ := sSup {c : ℝ | {x | h x < c}.Finite}

/-- Zhang's `e_L(X_ℚ) = inf_{x ∈ X(ℚ̄)} h_L(x)`. -/
def absoluteMinimum : ℝ := sInf (Set.range h)

variable {h}

theorem le_essentialMinimum {c : ℝ}
    (hbdd : BddAbove {c : ℝ | {x | h x < c}.Finite})
    (hc : ∀ ε > 0, {x | h x < c - ε}.Finite) :
    c ≤ essentialMinimum h := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have : c - ε ≤ essentialMinimum h := le_csSup hbdd (hc ε hε)
  linarith

theorem essentialMinimum_le {c : ℝ}
    (hne : {c : ℝ | {x | h x < c}.Finite}.Nonempty)
    (hc : ∀ ε > 0, {x | h x < c + ε}.Infinite) :
    essentialMinimum h ≤ c := by
  refine csSup_le hne fun c' hc' => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_contra hlt
  push_neg at hlt
  exact hc ε hε (Set.Finite.subset hc' fun x hx => lt_trans hx hlt)

theorem absoluteMinimum_le_essentialMinimum
    (hbdd : BddBelow (Set.range h))
    (hbdd' : BddAbove {c : ℝ | {x | h x < c}.Finite}) :
    absoluteMinimum h ≤ essentialMinimum h := by
  have hfin : {x | h x < absoluteMinimum h}.Finite := by
    convert Set.finite_empty
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact csInf_le hbdd ⟨x, rfl⟩
  exact le_csSup hbdd' hfin

/-- Finiteness of small points from a positive essential minimum. -/
theorem finite_small_of_lt_essentialMinimum
    (hne : {c : ℝ | {x | h x < c}.Finite}.Nonempty) {ε : ℝ}
    (hε : ε < essentialMinimum h) :
    {x | h x ≤ ε}.Finite := by
  obtain ⟨c, hc, hεc⟩ := exists_lt_of_lt_csSup hne hε
  exact Set.Finite.subset hc fun x hx => lt_of_le_of_lt hx hεc

/-- **Zhang, Theorem 6.3.** Let `L2 = L̄·L̄` and `δ = deg L_ℚ > 0`.
`hUpper` is the input of the upper bound in §8 (Theorem 2.1 applied to
`L̄(-L2/(2δ) + ε)`: outside the support of a strictly effective section,
all but finitely many points have height `> L2/(2δ) - ε`); `hLower` is
the input of the lower bound (Theorem 1.5 applied to `L̄(-e_L + ε)`: for
every finite set of points there is a point outside it of height at most
`L2/δ - e_L + ε`). Then `2 e'_L ≥ L2/δ ≥ e_L + e'_L`. -/
theorem zhang_successive_minima (L2 δ : ℝ)
    (hbdd : BddAbove {c : ℝ | {x | h x < c}.Finite})
    (hne : {c : ℝ | {x | h x < c}.Finite}.Nonempty)
    (hUpper : ∀ ε > 0, {x | h x ≤ L2 / (2 * δ) - ε}.Finite)
    (hLower : ∀ ε > 0, {x | h x < L2 / δ - absoluteMinimum h + ε}.Infinite)
    (hδ : 0 < δ) :
    L2 / δ ≤ 2 * essentialMinimum h ∧
      absoluteMinimum h + essentialMinimum h ≤ L2 / δ := by
  constructor
  · have : L2 / (2 * δ) ≤ essentialMinimum h :=
      le_essentialMinimum hbdd fun ε hε =>
        Set.Finite.subset (hUpper ε hε) fun x hx => by
          simp only [Set.mem_setOf_eq] at hx ⊢; exact hx.le
    have h2 : L2 / δ = 2 * (L2 / (2 * δ)) := by field_simp
    linarith
  · have := essentialMinimum_le hne hLower
    linarith

/-- **Zhang, proof of `6.5 + 6.3 ⇒ 6.2`.** If `L̄·L̄ > 0` (Theorem 6.5)
and the upper-bound input of Theorem 6.3 holds, then for some `ε > 0`
only finitely many points have height `≤ ε`. Applied to the height
`q ↦ d_∞(p, q)` this is the discreteness of `C(K̄)`. -/
theorem finite_small_points_of_selfIntersection_pos (L2 δ : ℝ)
    (hbdd : BddAbove {c : ℝ | {x | h x < c}.Finite})
    (hne : {c : ℝ | {x | h x < c}.Finite}.Nonempty)
    (hUpper : ∀ ε > 0, {x | h x ≤ L2 / (2 * δ) - ε}.Finite)
    (hδ : 0 < δ) (hL2 : 0 < L2) :
    ∃ ε > 0, {x | h x ≤ ε}.Finite := by
  have hup : L2 / (2 * δ) ≤ essentialMinimum h :=
    le_essentialMinimum hbdd fun ε hε =>
      Set.Finite.subset (hUpper ε hε) fun x hx => by
          simp only [Set.mem_setOf_eq] at hx ⊢; exact hx.le
  have hpos : 0 < L2 / (2 * δ) := by positivity
  refine ⟨L2 / (4 * δ), by positivity,
    finite_small_of_lt_essentialMinimum hne ?_⟩
  have : L2 / (4 * δ) < L2 / (2 * δ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

end Minima

/-! ## §9: the algebraic core of Theorem 6.5 -/

section Theorem65

variable {P : Type*} [AddCommGroup P] [Module ℝ P]
variable (B : LinearMap.BilinForm ℝ P)
variable {ι : Type*} [Fintype ι]

theorem sum_square_eq (L : ι → P) :
    B (∑ i, L i) (∑ i, L i) = ∑ i, ∑ j, B (L i) (L j) := by
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- `L̄_∞² ≥ 0` in the proof of Theorem 6.5: each `L̄ᵢ` is semipositive,
so all `L̄ᵢ·L̄ⱼ ≥ 0`. -/
theorem sum_square_nonneg (L : ι → P) (hnn : ∀ i j, 0 ≤ B (L i) (L j)) :
    0 ≤ B (∑ i, L i) (∑ i, L i) := by
  rw [sum_square_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j

theorem pairwise_zero_of_sum_square_zero (L : ι → P)
    (hnn : ∀ i j, 0 ≤ B (L i) (L j))
    (h0 : B (∑ i, L i) (∑ i, L i) = 0) (i j : ι) :
    B (L i) (L j) = 0 := by
  rw [sum_square_eq] at h0
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hnn i j).mp h0 i (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).mp hrow j
    (Finset.mem_univ j)

/-- **Zhang, proof of Theorem 6.5.** If `L̄_∞² = 0` then
`(d_j L̄ᵢ - dᵢ L̄ⱼ)² = 0` for all `i, j`. -/
theorem sq_sub_eq_zero_of_sum_square_zero (L : ι → P)
    (hnn : ∀ i j, 0 ≤ B (L i) (L j))
    (h0 : B (∑ i, L i) (∑ i, L i) = 0) (d : ι → ℝ) (i j : ι) :
    B (d j • L i - d i • L j) (d j • L i - d i • L j) = 0 := by
  have z := pairwise_zero_of_sum_square_zero B L hnn h0
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, z]
  ring

/-- **Zhang, proof of Theorem 6.5, conclusion.** Let `S` be the points of
`C` having a torsion coordinate (an infinite set) and `T` the torsion
points of `C` (finite by Theorem 9.1, Ihara–Serre–Tate, since `C` is not a
translate of a subgroup). The argument of §9 via Theorem 7.1 shows that
`L̄_∞² = 0` would force `S ⊆ T` (hypothesis `h71`). Hence `L̄_∞² > 0`. -/
theorem sum_square_pos_of_torsion {X : Type*} (L : ι → P)
    (hnn : ∀ i j, 0 ≤ B (L i) (L j)) (S T : Set X)
    (hS : S.Infinite) (hT : T.Finite)
    (h71 : B (∑ i, L i) (∑ i, L i) = 0 → S ⊆ T) :
    0 < B (∑ i, L i) (∑ i, L i) := by
  rcases (sum_square_nonneg B L hnn).lt_or_eq with h | h
  · exact h
  · exact absurd (hT.subset (h71 h.symm)) hS

end Theorem65

/-! ## §7: the sign argument of Theorem 7.1 (Faltings–Hriljac) -/

section Theorem71

open ArithCoh.Faltings.Arithmetic

variable {F : Type*} [Fintype F] {Comp : F → Type*} [∀ p, Fintype (Comp p)]

/-- **Zhang, Theorem 7.1, sign part.** Suppose
`L̄·L̄ = -[K:ℚ] h(L_K) + φ₀² + ∫ φ_∞ ∂∂̄φ_∞/πi` where the Néron–Tate
height `h ≥ 0`, the archimedean term is `≤ 0`, and the vertical term `φ₀²`
is a sum over the bad fibres of component intersections with respect to
Faltings's fibre matrices (symmetric, zero row sums, nonnegative off
the diagonal). Then `L̄·L̄ ≤ 0`. -/
theorem faltingsHriljac_nonpos (L2 degK hNT arch : ℝ)
    (Mat : ∀ p, Comp p → Comp p → ℝ) (u : ∀ p, Comp p → ℝ)
    (hSym : ∀ p i j, Mat p i j = Mat p j i)
    (hRow : ∀ p i, ∑ j, Mat p i j = 0)
    (hOff : ∀ p i j, i ≠ j → 0 ≤ Mat p i j)
    (hdeg : 0 < degK) (hh : 0 ≤ hNT) (harch : arch ≤ 0)
    (hformula : L2 = -degK * hNT + ∑ p, componentIntersection (Mat p) (u p) (u p)
      + arch) :
    L2 ≤ 0 := by
  have hv : ∑ p, componentIntersection (Mat p) (u p) (u p) ≤ 0 :=
    Finset.sum_nonpos fun p _ =>
      componentIntersection_nonpos (Mat p) (u p) (hSym p) (hRow p) (hOff p)
  nlinarith

/-- **Zhang, Theorem 7.1, equality case.** `L̄·L̄ = 0` iff the height
vanishes, every vertical term vanishes and the archimedean term vanishes.
(With Faltings's connected-fibre radical theorem, vanishing of a vertical
term means `φ₀` is a combination of full fibres.) -/
theorem faltingsHriljac_eq_zero_iff (L2 degK hNT arch : ℝ)
    (Mat : ∀ p, Comp p → Comp p → ℝ) (u : ∀ p, Comp p → ℝ)
    (hSym : ∀ p i j, Mat p i j = Mat p j i)
    (hRow : ∀ p i, ∑ j, Mat p i j = 0)
    (hOff : ∀ p i j, i ≠ j → 0 ≤ Mat p i j)
    (hdeg : 0 < degK) (hh : 0 ≤ hNT) (harch : arch ≤ 0)
    (hformula : L2 = -degK * hNT + ∑ p, componentIntersection (Mat p) (u p) (u p)
      + arch) :
    L2 = 0 ↔ hNT = 0 ∧
      (∀ p, componentIntersection (Mat p) (u p) (u p) = 0) ∧ arch = 0 := by
  have hp : ∀ p, componentIntersection (Mat p) (u p) (u p) ≤ 0 := fun p =>
    componentIntersection_nonpos (Mat p) (u p) (hSym p) (hRow p) (hOff p)
  have hv : ∑ p, componentIntersection (Mat p) (u p) (u p) ≤ 0 :=
    Finset.sum_nonpos fun p _ => hp p
  constructor
  · intro h0
    have hdh : degK * hNT = 0 := by nlinarith [mul_nonneg hdeg.le hh]
    have hNT0 : hNT = 0 := by
      rcases mul_eq_zero.mp hdh with h | h
      · exact absurd h hdeg.ne'
      · exact h
    have hsum0 : ∑ p, componentIntersection (Mat p) (u p) (u p) = 0 := by
      nlinarith [mul_nonneg hdeg.le hh]
    refine ⟨hNT0, fun p => ?_, by nlinarith [mul_nonneg hdeg.le hh]⟩
    have hneg : ∀ q ∈ Finset.univ,
        0 ≤ -componentIntersection (Mat q) (u q) (u q) := fun q _ => by
      linarith [hp q]
    have := (Finset.sum_eq_zero_iff_of_nonneg hneg).mp (by
      rw [Finset.sum_neg_distrib, hsum0, neg_zero]) p (Finset.mem_univ p)
    linarith
  · rintro ⟨h1, h2, h3⟩
    rw [hformula, h1, h3, Finset.sum_eq_zero fun p _ => h2 p]
    ring

end Theorem71

end ArithCoh.Zhang
