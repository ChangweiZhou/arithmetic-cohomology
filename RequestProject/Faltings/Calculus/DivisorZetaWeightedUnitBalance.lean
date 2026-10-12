import RequestProject.Faltings.Calculus.DivisorZetaDirichletUnitRadius
import Mathlib.Tactic

/-!
# Faltings 1984, p.421: true number-field unit balance at ALL places

The branch already proved `numberField_unitLog_exists_balanced` from the
genuine Dirichlet unit lattice in Mathlib. However Mathlib's
`logSpace K` omits ONE distinguished infinite place. Faltings's
section-norm balance (and his K-unit quotient) must hold at EVERY
archimedean place, with multiplicity 1 at real places and 2 at complex
places.

This module constructs the weighted correction from the actual
number-field units and product formula; NO arbitrary unit log vectors,
unit-balancing axiom, or zeta majorant is introduced.

For an arbitrary real array of logarithmic local norms a(w) and its
weighted mean \bar a, we produce an ACTUAL unit u in O_K^× such that
  a(w) + log |u|_w <= \bar a + C_K
for every infinite place w, with C_K depending only on the
Dirichlet unit lattice basis and #infinite places.

The exponent weights are real/complex multiplicities exactly as in
Faltings's printed p.421 normalization.

Geometric work still needed: produce the local section norm
`a(w)=log‖f‖_{L²,w}` and prove it transforms under multiplication by
an integral unit by `a(w) -> a(w)+log |u|_w`. This numerical theorem
has no spectral zeta or theta inputs. Compiler/kernel checking pending.
-/

set_option autoImplicit false
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped BigOperators Classical

namespace ArithCoh.Faltings.Calculus

variable (K : Type*) [Field K] [NumberField K]

/-- The weighted sum of local logarithms in the source's convention. -/
noncomputable def weightedInfiniteLogMass
    (a : InfinitePlace K → ℝ) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * a w

/-- Multiplying by a genuine integral K-unit does not change the
weighted archimedean logarithmic mean, by the ACTUAL product formula.
The invariance is DERIVED, not stipulated for orbit weights. -/
theorem weightedInfiniteLogMass_unit_invariant
    (a : InfinitePlace K → ℝ) (u : (𝓞 K)ˣ) :
    weightedInfiniteLogMass K (fun w =>
      a w + Real.log (w (u : K))) =
    weightedInfiniteLogMass K a := by
  unfold weightedInfiniteLogMass
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [NumberField.Units.sum_mult_mul_log u]
  ring

/-- The original field-degree normalization of the weighted mean. -/
noncomputable def weightedInfiniteLogMean
    (a : InfinitePlace K → ℝ) : ℝ :=
  weightedInfiniteLogMass K a / (Module.finrank ℚ K : ℝ)

/-- Removing the weighted mean gives a zero-sum vector across ALL
infinite places, including the one discarded by Mathlib's logSpace. -/
theorem weightedInfiniteLogMean_centered_sum_zero
    (a : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K,
      (w.mult : ℝ) * (a w - weightedInfiniteLogMean K a) = 0 := by
  have hDegree : (∑ w : InfinitePlace K, (w.mult : ℝ)) =
        (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
  have hk : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  unfold weightedInfiniteLogMean weightedInfiniteLogMass
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hDegree]
  field_simp [ne_of_gt hk]
  ring

/-- A **genuine** Dirichlet covering radius, computed from the
already-constructed basis of the ACTUAL unit log lattice. -/
noncomputable def numberFieldUnitLogRadius : ℝ :=
  ∑ i : Fin (Units.rank K),
    ‖(Module.Basis.ofZLatticeBasis ℝ (unitLattice K)
      (basisUnitLattice K) : Module.Basis (Fin (Units.rank K)) ℝ (logSpace K)) i‖

theorem numberFieldUnitLogRadius_nonneg :
    0 ≤ numberFieldUnitLogRadius K := by
  unfold numberFieldUnitLogRadius
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- The source's all-place unit-balancing producer.
No premise asserts a balancing unit, or the desired upper bound.
The unit is produced from the earlier actual `unitLattice K` rounding
theorem. The omitted distinguished place is restored using the
weighted zero-sum condition and number-field product formula.

We deliberately use the safe factor `#places+1` instead of
optimizing the constant. This does not alter any convergence exponent
and depends only on K. -/
theorem numberField_exists_weighted_all_place_balancing_unit
    (a : InfinitePlace K → ℝ) :
    ∃ u : (𝓞 K)ˣ,
      ∀ w : InfinitePlace K,
        a w + Real.log (w (u : K)) ≤
          weightedInfiniteLogMean K a +
            (Fintype.card (InfinitePlace K) + 1 : ℕ) *
              numberFieldUnitLogRadius K := by
  classical
  let bar : ℝ := weightedInfiniteLogMean K a
  let b : InfinitePlace K → ℝ :=
    fun w => (w.mult : ℝ) * (a w - bar)
  have hb : (∑ w : InfinitePlace K, b w) = 0 :=
    weightedInfiniteLogMean_centered_sum_zero K a
  let x : logSpace K :=
    fun v => -b v.val
  let R : ℝ := numberFieldUnitLogRadius K
  have hR : 0 ≤ R := numberFieldUnitLogRadius_nonneg K
  obtain ⟨u, hu⟩ := numberField_unitLog_exists_balanced K x
  have huR : ‖x - logEmbedding K (Additive.ofMul u)‖ ≤ R := by
    simpa only [R, numberFieldUnitLogRadius] using hu
  have hcoord (v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
      |(x - logEmbedding K (Additive.ofMul u)) v| ≤ R := by
    have h := norm_le_pi_norm
      (x - logEmbedding K (Additive.ofMul u)) v
    rw [Real.norm_eq_abs] at h
    exact h.trans huR
  let C : ℝ := ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ) * R
  have hC : 0 ≤ C := mul_nonneg (by positivity) hR
  have hb0 : b NumberField.Units.dirichletUnitTheorem.w₀ =
      -(∑ v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}, b v.val) := by
    have h := hb
    rw [Fintype.sum_eq_add_sum_subtype_ne _ NumberField.Units.dirichletUnitTheorem.w₀] at h
    linarith
  have hUnit0 :
      (NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K).mult *
        Real.log ((NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K) (u : K)) =
      -(∑ v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
        logEmbedding K (Additive.ofMul u) v) := by
    have h := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component u
    linarith
  have hSpecial :
      b NumberField.Units.dirichletUnitTheorem.w₀ +
        (NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K).mult *
          Real.log ((NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K) (u : K)) =
        ∑ v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
          (x - logEmbedding K (Additive.ofMul u)) v := by
    rw [hb0, hUnit0]
    simp only [Pi.sub_apply]
    dsimp [x]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hspecialBound :
      b NumberField.Units.dirichletUnitTheorem.w₀ +
        (NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K).mult *
          Real.log ((NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K) (u : K)) ≤ C := by
    rw [hSpecial]
    have hsum :
      (∑ v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
        (x - logEmbedding K (Additive.ofMul u)) v) ≤
      (Fintype.card {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} : ℝ)*R := by
      calc
        _ ≤ ∑ _v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}, R := by
          apply Finset.sum_le_sum
          intro v _
          exact le_trans (le_abs_self _)
            (hcoord v)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Fintype.card
      {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} : ℝ) ≤
      (Fintype.card (InfinitePlace K) + 1 : ℕ) := by
      exact_mod_cast
        (Nat.le_trans (Fintype.card_subtype_le _) (Nat.le_add_right _ 1))
    exact hsum.trans <|
      mul_le_mul_of_nonneg_right hcard hR
  have hAllWeighted (w : InfinitePlace K) :
      b w + (w.mult : ℝ) * Real.log (w (u : K)) ≤ C := by
    by_cases hw : w = NumberField.Units.dirichletUnitTheorem.w₀
    · subst w
      exact hspecialBound
    · let v : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} := ⟨w, hw⟩
      have h := hcoord v
      have hExpression :
          (x - logEmbedding K (Additive.ofMul u)) v =
            -(b w + (w.mult : ℝ)*Real.log (w (u : K))) := by
        simp only [Pi.sub_apply, logEmbedding_component]
        dsimp [x]
        ring
      rw [hExpression] at h
      have hc : b w + (w.mult : ℝ)*Real.log (w (u : K)) ≤ R := by
        have ha := (abs_le.mp h).1
        linarith
      have hle : R ≤ C := by
        dsimp [C]
        have hOne : (1 : ℝ) ≤
          ((Fintype.card (InfinitePlace K) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        nlinarith [mul_nonneg (sub_nonneg.mpr hOne) hR]
      exact hc.trans hle
  refine ⟨u, ?_⟩
  intro w
  have hw := hAllWeighted w
  change (w.mult : ℝ) * (a w - bar) +
    (w.mult : ℝ) * Real.log (w (u : K)) ≤ C at hw
  have hmult : (1 : ℝ) ≤ (w.mult : ℝ) :=
    InfinitePlace.one_le_mult
  have hfinal : a w - bar + Real.log (w (u : K)) ≤ C := by
    let z : ℝ := a w - bar + Real.log (w (u : K))
    have hwz : (w.mult : ℝ)*z ≤ C := by
      dsimp [z]
      linarith [hw]
    by_cases hz : 0 ≤ z
    · have hzz := mul_le_mul_of_nonneg_right hmult hz
      dsimp [z] at *
      nlinarith [hwz]
    · dsimp [z] at *
      linarith
  change a w + Real.log (w (u : K)) ≤ bar + C
  linarith

end ArithCoh.Faltings.Calculus
