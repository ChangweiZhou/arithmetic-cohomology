module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421–422: every integral section has one dyadic shell

The uniform zeta argument previously took for granted that all
nonzero integral sections could be partitioned into dyadic shells.
We derive that assertion, not just a numerical geometric-series bound.

Fix a true Z-submodule L of a real normed vector space and a
positive lower bound m on the norm of EACH nonzero section.
Mathlib's Archimedean theorem gives for every nonzero z ∈ L a
unique integer j≥0 such that

        m*2^j ≤ ‖z‖ < m*2^(j+1).

This determines the shell index. We then CONSTRUCT an equivalence
between the subtype of nonzero sections and the sigma disjoint union
of all chosen-index fibres. Tonelli for nonnegative extended-real
series yields an exact infinite-series partition, without assuming
summability or uniqueness of a class's K-unit representative.

Original geometry still has to choose exactly one section per K-unit
orbit and prove that the resulting effective arithmetic divisors,
including the (-2)-curve quotient, correspond to those representatives.
A chosen-representative selection is not silently inferred from this
nonzero SECTION partition. Source-level WIP: no pinned Lean typecheck.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace ArithCoh.Faltings.Calculus

/-- Existence and uniqueness of the source's dyadic annulus index.
This is a real inequality theorem, not an assumed partition. -/
theorem existsUnique_dyadic_interval
    (m x : ℝ) (hm : 0 < m) (hMx : m ≤ x) :
    ∃! j : ℕ,
      m*(2:ℝ)^j ≤ x ∧ x < m*(2:ℝ)^(j+1) := by
  have hOne : (1:ℝ) ≤ x/m := by
    apply (le_div_iff₀ hm).2
    nlinarith
  obtain ⟨j, hjLower, hjUpper⟩ :=
    exists_nat_pow_near hOne (by norm_num : (1:ℝ) < 2)
  have hLower : m*(2:ℝ)^j ≤ x := by
    have h := (le_div_iff₀ hm).mp hjLower
    nlinarith
  have hUpper : x < m*(2:ℝ)^(j+1) := by
    have h := (div_lt_iff₀ hm).mp hjUpper
    nlinarith
  refine ⟨j, ⟨hLower, hUpper⟩, ?_⟩
  intro k hk
  have hjle : j ≤ k := by
    by_contra h
    have hkj : k+1 ≤ j := by omega
    have hpow : (2:ℝ)^(k+1) ≤ (2:ℝ)^j :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkj
    have hmul := mul_le_mul_of_nonneg_left hpow hm.le
    linarith [hk.2, hLower]
  have hkle : k ≤ j := by
    by_contra h
    have hjk : j+1 ≤ k := by omega
    have hpow : (2:ℝ)^(j+1) ≤ (2:ℝ)^k :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hjk
    have hmul := mul_le_mul_of_nonneg_left hpow hm.le
    linarith [hUpper, hk.1]
  exact Nat.le_antisymm hkle hjle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Submodule ℤ V)
    (m : ℝ) (hm : 0 < m)
    (hLower : ∀ z : L, z ≠ 0 → m ≤ ‖z‖)

/-- Each nonzero integral section has a canonical chosen dyadic index,
constructed from the unique Archimedean interval. -/
noncomputable def integralSectionDyadicIndex
    (z : {f : L // f ≠ 0}) : ℕ :=
  Classical.choose (existsUnique_dyadic_interval
    m ‖z.val‖ hm (hLower z.val z.property))

theorem integralSectionDyadicIndex_spec
    (z : {f : L // f ≠ 0}) :
    m*(2:ℝ)^(integralSectionDyadicIndex L m hm hLower z) ≤ ‖z.val‖ ∧
      ‖z.val‖ <
        m*(2:ℝ)^(integralSectionDyadicIndex L m hm hLower z+1) :=
  (Classical.choose_spec (existsUnique_dyadic_interval
    m ‖z.val‖ hm (hLower z.val z.property))).1

/-- The actual norm-annulus characterization: shell membership is
not defined by an arbitrary classification function. -/
theorem integralSectionDyadicIndex_eq_iff
    (z : {f : L // f ≠ 0}) (j : ℕ) :
    integralSectionDyadicIndex L m hm hLower z = j ↔
      m*(2:ℝ)^j ≤ ‖z.val‖ ∧ ‖z.val‖ < m*(2:ℝ)^(j+1) := by
  constructor
  · rintro rfl
    exact integralSectionDyadicIndex_spec L m hm hLower z
  · intro hj
    exact (existsUnique_dyadic_interval
      m ‖z.val‖ hm (hLower z.val z.property)).unique
      (integralSectionDyadicIndex_spec L m hm hLower z) hj

/-- Realize nonzero sections as a disjoint union of their norm dyadic
shells. Any two chosen indices of the same section coincide. -/
noncomputable def integralSectionDyadicSigmaEquiv :
    {f : L // f ≠ 0} ≃
      (Σ j : ℕ,
        {z : {f : L // f ≠ 0} //
          integralSectionDyadicIndex L m hm hLower z = j}) where
  toFun z :=
    ⟨integralSectionDyadicIndex L m hm hLower z, ⟨z,rfl⟩⟩
  invFun p := p.2.val
  left_inv := by intro z; rfl
  right_inv := by
    rintro ⟨j,⟨z,hz⟩⟩
    cases hz
    rfl

/-- Exact infinite section-series equality, valid even when BOTH
sides diverge: nonnegative extended-real Tonelli plus the derived
dyadic partition. No 'hClassByShells' numerical equality assumed. -/
theorem nonzero_integral_sections_tsum_eq_dyadic_shells
    (weight : {f : L // f ≠ 0} → ℝ≥0∞) :
    (∑' z : {f : L // f ≠ 0}, weight z) =
      ∑' j : ℕ,
        ∑' z : {f : {x : L // x ≠ 0} //
          integralSectionDyadicIndex L m hm hLower f = j},
          weight z.val := by
  let e := integralSectionDyadicSigmaEquiv L m hm hLower
  calc
    (∑' z : {f : L // f ≠ 0}, weight z) =
      ∑' p : (Σ j : ℕ,
        {z : {f : L // f ≠ 0} //
          integralSectionDyadicIndex L m hm hLower z = j}),
        weight (e.symm p) := by
          simpa using (e.symm.tsum_eq weight).symm
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      rfl

end ArithCoh.Faltings.Calculus
