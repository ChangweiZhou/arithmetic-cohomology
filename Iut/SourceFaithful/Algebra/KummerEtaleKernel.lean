import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Gate A, kernel K3: generic-node units and a finite étale Kummer cover

Isolated local kernel in namespace `GateAKernels.Task3`.

* Milestone 1: units in `R[1/ρ]` (`Localization.Away ρ`) when `x * y = ρ`,
  and the fraction `τ/ξ ∈ S[1/ξ]`.
* Milestone 2: the Kummer algebra `B = R[X]/(X^N - c)` (`AdjoinRoot`), its power basis,
  étaleness when `(N : R)` and `c` are units (via an explicit `StandardEtalePair`,
  i.e. `f` monic with `f'` invertible modulo `f`), and `B[1/ξ] ≃ B`.
-/

open Polynomial

namespace GateAKernels.Task3

/-! ## Milestone 1 -/

section Milestone1

variable {R : Type*} [CommRing R]

/-- In `R[1/ρ]`, the image of `x` is a unit when `x * y = ρ`. -/
theorem isUnit_algebraMap_left {x y ρ : R} (h : x * y = ρ) :
    IsUnit (algebraMap R (Localization.Away ρ) x) := by
  have hρ : IsUnit (algebraMap R (Localization.Away ρ) ρ) :=
    IsLocalization.Away.algebraMap_isUnit ρ
  subst h
  rw [map_mul] at hρ
  exact isUnit_of_mul_isUnit_left hρ

/-- In `R[1/ρ]`, the image of `y` is a unit when `x * y = ρ`. -/
theorem isUnit_algebraMap_right {x y ρ : R} (h : x * y = ρ) :
    IsUnit (algebraMap R (Localization.Away ρ) y) :=
  isUnit_algebraMap_left (x := y) (y := x) (by rw [mul_comm]; exact h)

/-- In `R[1/ρ]`, the image of `u * ρ^a * x^b * y^c` is a unit for a unit `u`
and natural exponents `a b c`, when `x * y = ρ`. -/
theorem isUnit_algebraMap_monomial {x y ρ u : R} (h : x * y = ρ) (hu : IsUnit u)
    (a b c : ℕ) :
    IsUnit (algebraMap R (Localization.Away ρ) (u * ρ ^ a * x ^ b * y ^ c)) := by
  simp only [map_mul, map_pow]
  exact (((hu.map _).mul ((IsLocalization.Away.algebraMap_isUnit ρ).pow a)).mul
    ((isUnit_algebraMap_left h).pow b)).mul ((isUnit_algebraMap_right h).pow c)

variable {S : Type*} [CommRing S]

/-- The fraction `τ / ξ` in `S[1/ξ]`, built from the universal-property inverse
`IsLocalization.Away.invSelf ξ`. -/
noncomputable def awayDiv (τ ξ : S) : Localization.Away ξ :=
  algebraMap S (Localization.Away ξ) τ * IsLocalization.Away.invSelf ξ

theorem awayDiv_mul (τ ξ : S) :
    awayDiv τ ξ * algebraMap S (Localization.Away ξ) ξ =
      algebraMap S (Localization.Away ξ) τ := by
  unfold awayDiv
  rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf ξ), IsLocalization.Away.mul_invSelf,
    mul_one]

theorem isUnit_awayDiv {τ ξ : S} (hτ : IsUnit (algebraMap S (Localization.Away ξ) τ)) :
    IsUnit (awayDiv τ ξ) := by
  have hinv : IsUnit (IsLocalization.Away.invSelf (S := Localization.Away ξ) ξ) := by
    exact IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf ξ)
  exact hτ.mul hinv

end Milestone1

/-! ## Milestone 2 -/

section Milestone2

variable (R : Type*) [CommRing R]

/-- The Kummer polynomial `X^N - c`. -/
noncomputable def kummerPoly (N : ℕ) (c : R) : R[X] := X ^ N - C c

/-- The Kummer algebra `B = R[X]/(X^N - c)`. -/
abbrev KummerAlg (N : ℕ) (c : R) : Type _ := AdjoinRoot (kummerPoly R N c)

variable {R}

/-- The root `ξ` of `X^N - c` in `B`. -/
noncomputable abbrev kummerRoot (N : ℕ) (c : R) : KummerAlg R N c := AdjoinRoot.root _

theorem kummerPoly_monic {N : ℕ} (hN : 0 < N) (c : R) : (kummerPoly R N c).Monic :=
  monic_X_pow_sub_C c hN.ne'

theorem kummerPoly_natDegree [Nontrivial R] (N : ℕ) (c : R) :
    (kummerPoly R N c).natDegree = N := natDegree_X_pow_sub_C

/-- `B` is a free `R`-module (power basis of the monic polynomial `X^N - c`). -/
instance kummer_free {N : ℕ} [NeZero N] (c : R) : Module.Free R (KummerAlg R N c) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (kummerPoly_monic (Nat.pos_of_neZero N) c)).basis

/-- `B` is a finite `R`-module. -/
instance kummer_finite {N : ℕ} [NeZero N] (c : R) : Module.Finite R (KummerAlg R N c) :=
  (AdjoinRoot.powerBasis' (kummerPoly_monic (Nat.pos_of_neZero N) c)).finite

/-- The explicit basis `1, ξ, …, ξ^(N-1)` of `B` (for nontrivial `R`). -/
noncomputable def kummerBasis [Nontrivial R] {N : ℕ} (hN : 0 < N) (c : R) :
    Module.Basis (Fin N) R (KummerAlg R N c) :=
  (AdjoinRoot.powerBasis' (kummerPoly_monic hN c)).basis.reindex
    (finCongr (kummerPoly_natDegree N c))

theorem kummerBasis_apply [Nontrivial R] {N : ℕ} (hN : 0 < N) (c : R) (i : Fin N) :
    kummerBasis hN c i = kummerRoot N c ^ (i : ℕ) := by
  rw [kummerBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- For every commutative ring `R` (including the zero ring), `B` has an `R`-basis indexed by
`Fin N` whose `i`-th vector is `ξ^i`. -/
theorem exists_kummerBasis {N : ℕ} (hN : 0 < N) (c : R) :
    ∃ b : Module.Basis (Fin N) R (KummerAlg R N c), ∀ i, b i = kummerRoot N c ^ (i : ℕ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · haveI : Subsingleton (KummerAlg R N c) := Module.subsingleton R _
    refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _), fun i => ?_⟩
    exact Subsingleton.elim _ _
  · exact ⟨kummerBasis hN c, kummerBasis_apply hN c⟩

/-- Rank `N` (the rank is only meaningful over a nontrivial ring). -/
theorem kummer_finrank [Nontrivial R] {N : ℕ} (hN : 0 < N) (c : R) :
    Module.finrank R (KummerAlg R N c) = N := by
  rw [Module.finrank_eq_card_basis (kummerBasis hN c), Fintype.card_fin]

theorem kummerRoot_pow (N : ℕ) (c : R) :
    kummerRoot N c ^ N = algebraMap R (KummerAlg R N c) c := by
  have h := AdjoinRoot.eval₂_root (kummerPoly R N c)
  change (X ^ N - C c).eval₂ (algebraMap R (KummerAlg R N c)) (kummerRoot N c) = 0 at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

/-- If `c` is a unit then `ξ` is a unit. -/
theorem isUnit_kummerRoot {N : ℕ} (hN : 0 < N) {c : R} (hc : IsUnit c) :
    IsUnit (kummerRoot N c) := by
  rw [← isUnit_pow_iff hN.ne', kummerRoot_pow]
  exact hc.map _

/-- The standard étale pair `(f, g) = (X^N - c, 1)`: `f` is monic and
`f' * (N⁻¹ c⁻¹ X) + f * (-c⁻¹) = 1`, so `f'` is invertible modulo `f`. -/
noncomputable def kummerEtalePair {N : ℕ} (hN : 0 < N) {c : R} (hNu : IsUnit (N : R))
    (hc : IsUnit c) : StandardEtalePair R where
  f := kummerPoly R N c
  monic_f := kummerPoly_monic hN c
  g := 1
  cond := by
    refine ⟨C ((hNu.unit⁻¹ : Rˣ) * (hc.unit⁻¹ : Rˣ) : R) * X, -C ((hc.unit⁻¹ : Rˣ) : R), 0, ?_⟩
    have h1 : C (N : R) * C ((hNu.unit⁻¹ : Rˣ) : R) = 1 := by
      rw [← C_mul, IsUnit.mul_val_inv, C_1]
    have h2 : C c * C ((hc.unit⁻¹ : Rˣ) : R) = 1 := by
      rw [← C_mul, IsUnit.mul_val_inv, C_1]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [kummerPoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      Nat.add_sub_cancel, pow_zero, C_mul]
    linear_combination (C ((hc.unit⁻¹ : Rˣ) : R) * X ^ (M + 1)) * h1 + h2

/-- `B ≃ₐ[R]` the standard étale algebra of `kummerEtalePair`. -/
noncomputable def kummerEquivStandardEtale {N : ℕ} (hN : 0 < N) {c : R} (hNu : IsUnit (N : R))
    (hc : IsUnit c) : (kummerEtalePair hN hNu hc).Ring ≃ₐ[R] KummerAlg R N c :=
  let P := kummerEtalePair hN hNu hc
  have H : Submonoid.powers (AdjoinRoot.mk P.f P.g) ≤ IsUnit.submonoid (AdjoinRoot P.f) := by
    rw [Submonoid.powers_le, IsUnit.mem_submonoid_iff]
    change IsUnit (AdjoinRoot.mk (kummerPoly R N c) 1)
    rw [map_one]
    exact isUnit_one
  P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (AdjoinRoot P.f) _
      (S := Localization.Away (AdjoinRoot.mk P.f P.g)) H).symm.restrictScalars R)

/-- **Étaleness.** If `N > 0`, `(N : R)` and `c` are units, then `B = R[X]/(X^N - c)` is étale
over `R`. Proved from the derivative criterion (standard étale pair), not assumed. -/
theorem kummer_etale {N : ℕ} (hN : 0 < N) {c : R} (hNu : IsUnit (N : R)) (hc : IsUnit c) :
    Algebra.Etale R (KummerAlg R N c) :=
  Algebra.Etale.of_equiv (kummerEquivStandardEtale hN hNu hc)

/-- **`B[1/ξ] ≃ B`** when `c` is a unit (and `N > 0`), as `B`-algebras: the inverse of the
canonical map `B → B[1/ξ]`. -/
noncomputable def kummerAwayRootEquiv {N : ℕ} (hN : 0 < N) {c : R} (hc : IsUnit c) :
    Localization.Away (kummerRoot N c) ≃ₐ[KummerAlg R N c] KummerAlg R N c :=
  (IsLocalization.atUnits (KummerAlg R N c) (Submonoid.powers (kummerRoot N c))
    (S := Localization.Away (kummerRoot N c))
    (by rw [Submonoid.powers_le, IsUnit.mem_submonoid_iff]; exact isUnit_kummerRoot hN hc)).symm

theorem kummerAwayRootEquiv_algebraMap {N : ℕ} (hN : 0 < N) {c : R} (hc : IsUnit c)
    (b : KummerAlg R N c) :
    kummerAwayRootEquiv hN hc (algebraMap _ (Localization.Away (kummerRoot N c)) b) = b :=
  (kummerAwayRootEquiv hN hc).commutes b

/-- The same isomorphism `B[1/ξ] ≃ B`, viewed as an `R`-algebra isomorphism. -/
noncomputable def kummerAwayRootEquivR {N : ℕ} (hN : 0 < N) {c : R} (hc : IsUnit c) :
    Localization.Away (kummerRoot N c) ≃ₐ[R] KummerAlg R N c :=
  (kummerAwayRootEquiv hN hc).restrictScalars R

/-- The canonical localization map `B → B[1/ξ]` is bijective when `c` is a unit. -/
theorem kummer_algebraMap_away_bijective {N : ℕ} (hN : 0 < N) {c : R} (hc : IsUnit c) :
    Function.Bijective (algebraMap (KummerAlg R N c) (Localization.Away (kummerRoot N c))) :=
  (kummerAwayRootEquiv hN hc).symm.bijective

end Milestone2

end GateAKernels.Task3
