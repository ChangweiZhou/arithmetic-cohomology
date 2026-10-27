import Mathlib
import Iut.SourceFaithful.Algebra.NodeChartFlatness

/-!
# Contraction of a subdivided nodal chain: bounded algebraic kernels

Companion to `GateA_NodalChainContraction.md`.  Only polynomial-level (uncompleted) chart
algebra is formalized here; completion, formal gluing, properness and quotients are
treated in the written derivation only.

`A` is an arbitrary commutative ring and `r ∈ A` a nonzerodivisor.  No domain, normality,
regularity, noetherian or uniformizer hypothesis is used in this file.

* `nodeChart_mul_eq_zero` : `r` is a nonzerodivisor on `A[x,y]/(xy - c)` for every
  nonzerodivisor `c`.
* Blow-up charts with `r`-torsion cancellation.  For `n : ℕ`, on
  `A[X,Y]/(XY - r^(n+1))` blow up `(X, r)`:
  - `xChart` = `A[X,Y,w]/(XY - r^(n+1), Xw - r)` ; `xChartToFine` onto `A[x,y]/(xy - r)`
    (`X ↦ x`, `Y ↦ r^n y`, `w ↦ y`) is surjective with kernel exactly the `r`-torsion
    (`xChartToFine_surjective`, `xChartToFine_eq_zero_iff`, `xChartToFine_eq_zero_iff_pow`);
  - `rChart` = `A[X,Y,u]/(XY - r^(n+1), r u - X)` ; `rChartToCoarse` onto
    `A[x,y]/(xy - r^n)` (`X ↦ r x`, `Y ↦ y`, `u ↦ x`) is surjective with kernel exactly the
    `r`-torsion (`rChartToCoarse_surjective`, `rChartToCoarse_eq_zero_iff`,
    `rChartToCoarse_eq_zero_iff_pow`).
* `blockMap j l : A[X,Y]/(XY - r^(j+l+1)) → A[x,y]/(xy - r)`, `X ↦ r^j x`, `Y ↦ r^l y`
  (the chart map `U_i → V_k`, `i = e k + j`, `e = j + l + 1`).
* Cross-block overlap: `crossBlock_left`, `crossBlock_right` (the last fine chart of a block
  and the first fine chart of the next block, compared through the coarse transition).
* `nodeIndex_descends_iff`, `nodeIndex_descends_unique` : the fine node shift `i ↦ i + m`
  descends along `i ↦ ⌊i/e⌋` iff `e ∣ m`, and then only to `k ↦ k + m/e`.
-/

noncomputable section

namespace GateAKernels.NodalContraction

open MvPolynomial GateAKernels.NodeThickness
open LaurentPolynomial (T)
open scoped LaurentPolynomial

variable {A : Type*} [CommRing A]

/-! ## `r`-torsion-freeness of node charts -/

/-- `r` is a nonzerodivisor on `A[x,y]/(xy - c)` whenever `r` and `c` are nonzerodivisors. -/
theorem nodeChart_mul_eq_zero {c r : A} (hc : c ∈ nonZeroDivisors A)
    (hr : r ∈ nonZeroDivisors A) {a : NodeChart c}
    (h : algebraMap A (NodeChart c) r * a = 0) : a = 0 := by
  apply nodeChart_injective hc
  have h1 : r • a = 0 := by rw [Algebra.smul_def]; exact h
  have h2 : r • nodeChartToLaurent c a = 0 := by rw [← map_smul, h1, map_zero]
  rw [map_zero]
  ext m
  have := congrArg (fun F : A[T;T⁻¹] => F.coeff m) h2
  change r * (nodeChartToLaurent c a).coeff m = 0 at this
  simpa using (mul_left_mem_nonZeroDivisors_eq_zero_iff hr).mp this

/-! ## The `X`-chart of the blow-up of `(X, r)` -/

section XChart

variable (r : A) (n : ℕ)

/-- Relations of the `X`-chart: `XY = r^(n+1)`, `Xw = r` (variables `X = X 0`, `Y = X 1`,
`w = X 2`, where `w` stands for `r/X`). -/
noncomputable abbrev xChartIdeal : Ideal (MvPolynomial (Fin 3) A) :=
  Ideal.span {X 0 * X 1 - C (r ^ (n + 1)), X 0 * X 2 - C r}

/-- The `X`-chart algebra *before* removing `r`-torsion. -/
abbrev XChart := MvPolynomial (Fin 3) A ⧸ xChartIdeal r n

/-- `X ↦ x`, `Y ↦ r^n y`, `w ↦ y`, on polynomials. -/
noncomputable def xChartPoly : MvPolynomial (Fin 3) A →ₐ[A] NodeChart r :=
  aeval ![Ideal.Quotient.mk _ (X 0), algebraMap A _ (r ^ n) * Ideal.Quotient.mk _ (X 1),
    Ideal.Quotient.mk _ (X 1)]

lemma nodeChart_rel (c : A) :
    (Ideal.Quotient.mk (nodeIdeal c) (X 0)) * Ideal.Quotient.mk (nodeIdeal c) (X 1)
      = algebraMap A (NodeChart c) c := by
  rw [← map_mul, ← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.algebraMap_eq]
  exact Ideal.subset_span rfl

lemma xChartPoly_ideal_le : xChartIdeal r n ≤ RingHom.ker (xChartPoly r n) := by
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl <;>
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, xChartPoly, aeval_X,
      aeval_C, Matrix.cons_val] <;>
    rw [sub_eq_zero]
  · rw [mul_left_comm, nodeChart_rel, ← map_mul, pow_succ]
  · rw [nodeChart_rel]

/-- The torsion-cancelling map from the `X`-chart onto the fine chart `A[x,y]/(xy - r)`. -/
noncomputable def xChartToFine : XChart r n →ₐ[A] NodeChart r :=
  Ideal.Quotient.liftₐ _ (xChartPoly r n) (fun _ h => xChartPoly_ideal_le r n h)

theorem xChartToFine_surjective : Function.Surjective (xChartToFine r n) := by
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨Ideal.Quotient.mk _ (rename ![0, 2] p), ?_⟩
  change xChartPoly r n (rename ![0, 2] p) = _
  rw [xChartPoly, aeval_rename]
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    fin_cases i <;> rfl

/-- The torsion relation `Y - r^n w`, which is killed by `r` in the `X`-chart. -/
lemma xChart_torsion_rel :
    C r * (X 1 - C (r ^ n) * X 2) ∈ xChartIdeal r n := by
  have : C r * (X 1 - C (r ^ n) * X 2) =
      (-X 1) * (X 0 * X 2 - C r) + X 2 * (X 0 * X 1 - C (r ^ (n + 1)) : MvPolynomial (Fin 3) A)
    := by rw [pow_succ, map_mul]; ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem xChartToFine_eq_zero_iff (hr : r ∈ nonZeroDivisors A) (p : XChart r n) :
    xChartToFine r n p = 0 ↔ algebraMap A (XChart r n) r * p = 0 := by
  constructor
  · intro hp
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    -- `J = I ⊔ (Y - r^n w)` and a section of the polynomial map modulo `J`
    set J : Ideal (MvPolynomial (Fin 3) A) :=
      xChartIdeal r n ⊔ Ideal.span {X 1 - C (r ^ n) * X 2} with hJ
    have hsec : ∀ q : MvPolynomial (Fin 2) A, q ∈ nodeIdeal r →
        rename ![0, 2] q ∈ J := by
      intro q hq
      have hle : nodeIdeal r ≤ (xChartIdeal r n).comap (rename ![0, 2]) := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        subst hz
        simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul, rename_X, rename_C]
        exact Ideal.subset_span (by simp)
      exact Ideal.mem_sup_left (hle hq)
    have hgen : ∀ q : MvPolynomial (Fin 3) A,
        q - rename ![0, 2] (aeval ![X 0, C (r ^ n) * X 1, X 1] q :
          MvPolynomial (Fin 2) A) ∈ J := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        have := Ideal.add_mem _ hp hq
        simpa [map_add, sub_add_sub_comm] using this
      | mul_X p i hp =>
        have key : X i - rename ![0, 2]
            (aeval ![X 0, C (r ^ n) * X 1, X 1] (X i : MvPolynomial (Fin 3) A) :
              MvPolynomial (Fin 2) A) ∈ J := by
          fin_cases i
          · simp
          · simp only [aeval_X]
            simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
              rename_C, rename_X]
            exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
          · simp
        have : p * X i - rename ![0, 2] (aeval ![X 0, C (r ^ n) * X 1, X 1] (p * X i) :
            MvPolynomial (Fin 2) A) =
            (p - rename ![0, 2] (aeval ![X 0, C (r ^ n) * X 1, X 1] p :
              MvPolynomial (Fin 2) A)) * X i +
            rename ![0, 2] (aeval ![X 0, C (r ^ n) * X 1, X 1] p :
              MvPolynomial (Fin 2) A) * (X i - rename ![0, 2]
                (aeval ![X 0, C (r ^ n) * X 1, X 1] (X i : MvPolynomial (Fin 3) A) :
                  MvPolynomial (Fin 2) A)) := by
          simp only [map_mul]; ring
        rw [this]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ key)
    -- the polynomial-level map agrees with `xChartPoly`
    have hcomp : xChartPoly r n p = Ideal.Quotient.mk (nodeIdeal r)
        (aeval ![X 0, C (r ^ n) * X 1, X 1] p) := by
      rw [xChartPoly, ← Ideal.Quotient.mkₐ_eq_mk A, ← AlgHom.comp_apply,
        MvPolynomial.comp_aeval]
      congr 1
      ext i
      fin_cases i <;> simp
      rfl
    have hpJ : p ∈ J := by
      have h0 : xChartPoly r n p = 0 := hp
      rw [hcomp, Ideal.Quotient.eq_zero_iff_mem] at h0
      have := Ideal.add_mem _ (hgen p) (hsec _ h0)
      rwa [sub_add_cancel] at this
    -- `r * J ⊆ I`
    have hrJ : ∀ q ∈ J, C r * q ∈ xChartIdeal r n := by
      intro q hq
      rw [hJ, Submodule.mem_sup] at hq
      obtain ⟨a, ha, b, hb, rfl⟩ := hq
      rw [mul_add]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (xChart_torsion_rel r n)
    rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      MvPolynomial.algebraMap_eq]
    exact hrJ p hpJ
  · intro hp
    have h1 : algebraMap A (NodeChart r) r * xChartToFine r n p = 0 := by
      rw [← AlgHom.commutes (xChartToFine r n), ← map_mul, hp, map_zero]
    exact nodeChart_mul_eq_zero hr hr h1

theorem xChartToFine_eq_zero_iff_pow (hr : r ∈ nonZeroDivisors A) (p : XChart r n) :
    xChartToFine r n p = 0 ↔ ∃ k : ℕ, algebraMap A (XChart r n) r ^ k * p = 0 := by
  constructor
  · intro h
    exact ⟨1, by rw [pow_one]; exact (xChartToFine_eq_zero_iff r n hr p).mp h⟩
  · rintro ⟨k, hk⟩
    have h1 : algebraMap A (NodeChart r) (r ^ k) * xChartToFine r n p = 0 := by
      rw [← AlgHom.commutes (xChartToFine r n), ← map_mul, map_pow, hk, map_zero]
    exact nodeChart_mul_eq_zero hr (pow_mem hr k) h1

end XChart

/-! ## The `r`-chart of the blow-up of `(X, r)` -/

section RChart

variable (r : A) (n : ℕ)

/-- Relations of the `r`-chart: `XY = r^(n+1)`, `r u = X` (variables `X = X 0`, `Y = X 1`,
`u = X 2`, where `u` stands for `X/r`). -/
noncomputable abbrev rChartIdeal : Ideal (MvPolynomial (Fin 3) A) :=
  Ideal.span {X 0 * X 1 - C (r ^ (n + 1)), C r * X 2 - X 0}

/-- The `r`-chart algebra *before* removing `r`-torsion. -/
abbrev RChart := MvPolynomial (Fin 3) A ⧸ rChartIdeal r n

/-- `X ↦ r x`, `Y ↦ y`, `u ↦ x`, on polynomials, into `A[x,y]/(xy - r^n)`. -/
noncomputable def rChartPoly : MvPolynomial (Fin 3) A →ₐ[A] NodeChart (r ^ n) :=
  aeval ![algebraMap A _ r * Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1),
    Ideal.Quotient.mk _ (X 0)]

lemma rChartPoly_ideal_le : rChartIdeal r n ≤ RingHom.ker (rChartPoly r n) := by
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl <;>
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, rChartPoly, aeval_X,
      aeval_C, Matrix.cons_val] <;>
    rw [sub_eq_zero]
  · rw [mul_assoc, nodeChart_rel, ← map_mul, pow_succ, mul_comm]

/-- The torsion-cancelling map from the `r`-chart onto the coarser chart `A[x,y]/(xy - r^n)`. -/
noncomputable def rChartToCoarse : RChart r n →ₐ[A] NodeChart (r ^ n) :=
  Ideal.Quotient.liftₐ _ (rChartPoly r n) (fun _ h => rChartPoly_ideal_le r n h)

theorem rChartToCoarse_surjective : Function.Surjective (rChartToCoarse r n) := by
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨Ideal.Quotient.mk _ (rename ![2, 1] p), ?_⟩
  change rChartPoly r n (rename ![2, 1] p) = _
  rw [rChartPoly, aeval_rename]
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    fin_cases i <;> rfl

/-- The torsion relation `uY - r^n`, which is killed by `r` in the `r`-chart. -/
lemma rChart_torsion_rel :
    C r * (X 2 * X 1 - C (r ^ n)) ∈ rChartIdeal r n := by
  have : C r * (X 2 * X 1 - C (r ^ n)) =
      X 1 * (C r * X 2 - X 0) + (X 0 * X 1 - C (r ^ (n + 1)) : MvPolynomial (Fin 3) A) := by
    rw [pow_succ, map_mul]; ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp))

theorem rChartToCoarse_eq_zero_iff (hr : r ∈ nonZeroDivisors A) (p : RChart r n) :
    rChartToCoarse r n p = 0 ↔ algebraMap A (RChart r n) r * p = 0 := by
  constructor
  · intro hp
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    set J : Ideal (MvPolynomial (Fin 3) A) :=
      rChartIdeal r n ⊔ Ideal.span {X 2 * X 1 - C (r ^ n)} with hJ
    have hsec : ∀ q : MvPolynomial (Fin 2) A, q ∈ nodeIdeal (r ^ n) →
        rename ![2, 1] q ∈ J := by
      intro q hq
      have hle : nodeIdeal (r ^ n) ≤ J.comap (rename ![2, 1]) := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        subst hz
        simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul, rename_X, rename_C]
        exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
      exact hle hq
    have hgen : ∀ q : MvPolynomial (Fin 3) A,
        q - rename ![2, 1] (aeval ![C r * X 0, X 1, X 0] q :
          MvPolynomial (Fin 2) A) ∈ J := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        have := Ideal.add_mem _ hp hq
        simpa [map_add, sub_add_sub_comm] using this
      | mul_X p i hp =>
        have key : X i - rename ![2, 1]
            (aeval ![C r * X 0, X 1, X 0] (X i : MvPolynomial (Fin 3) A) :
              MvPolynomial (Fin 2) A) ∈ J := by
          fin_cases i
          · have hmem : C r * X 2 - X 0 ∈ J := Ideal.mem_sup_left (Ideal.subset_span (by simp))
            have := neg_mem hmem
            convert this using 1
            simp [neg_sub]
          · simp
          · simp
        have : p * X i - rename ![2, 1] (aeval ![C r * X 0, X 1, X 0] (p * X i) :
            MvPolynomial (Fin 2) A) =
            (p - rename ![2, 1] (aeval ![C r * X 0, X 1, X 0] p :
              MvPolynomial (Fin 2) A)) * X i +
            rename ![2, 1] (aeval ![C r * X 0, X 1, X 0] p :
              MvPolynomial (Fin 2) A) * (X i - rename ![2, 1]
                (aeval ![C r * X 0, X 1, X 0] (X i : MvPolynomial (Fin 3) A) :
                  MvPolynomial (Fin 2) A)) := by
          simp only [map_mul]; ring
        rw [this]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ key)
    have hcomp : rChartPoly r n p = Ideal.Quotient.mk (nodeIdeal (r ^ n))
        (aeval ![C r * X 0, X 1, X 0] p) := by
      rw [rChartPoly, ← Ideal.Quotient.mkₐ_eq_mk A, ← AlgHom.comp_apply,
        MvPolynomial.comp_aeval]
      congr 1
      ext i
      fin_cases i <;> simp
      rfl
    have hpJ : p ∈ J := by
      have h0 : rChartPoly r n p = 0 := hp
      rw [hcomp, Ideal.Quotient.eq_zero_iff_mem] at h0
      have := Ideal.add_mem _ (hgen p) (hsec _ h0)
      rwa [sub_add_cancel] at this
    have hrJ : ∀ q ∈ J, C r * q ∈ rChartIdeal r n := by
      intro q hq
      rw [hJ, Submodule.mem_sup] at hq
      obtain ⟨a, ha, b, hb, rfl⟩ := hq
      rw [mul_add]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (rChart_torsion_rel r n)
    rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      MvPolynomial.algebraMap_eq]
    exact hrJ p hpJ
  · intro hp
    have h1 : algebraMap A (NodeChart (r ^ n)) r * rChartToCoarse r n p = 0 := by
      rw [← AlgHom.commutes (rChartToCoarse r n), ← map_mul, hp, map_zero]
    exact nodeChart_mul_eq_zero (pow_mem hr n) hr h1

theorem rChartToCoarse_eq_zero_iff_pow (hr : r ∈ nonZeroDivisors A) (p : RChart r n) :
    rChartToCoarse r n p = 0 ↔ ∃ k : ℕ, algebraMap A (RChart r n) r ^ k * p = 0 := by
  constructor
  · intro h
    exact ⟨1, by rw [pow_one]; exact (rChartToCoarse_eq_zero_iff r n hr p).mp h⟩
  · rintro ⟨k, hk⟩
    have h1 : algebraMap A (NodeChart (r ^ n)) (r ^ k) * rChartToCoarse r n p = 0 := by
      rw [← AlgHom.commutes (rChartToCoarse r n), ← map_mul, map_pow, hk, map_zero]
    exact nodeChart_mul_eq_zero (pow_mem hr n) (pow_mem hr k) h1

end RChart

/-! ## Block maps and the cross-block overlap -/

section Block

variable (r : A)

/-- Restriction of `A[x,y]/(xy - c)` to the unit-open `y` invertible, with coordinate `T = y`:
`x ↦ c T⁻¹`, `y ↦ T`. -/
noncomputable def restrY (c : A) : NodeChart c →ₐ[A] A[T;T⁻¹] :=
  Ideal.Quotient.liftₐ _ (aeval ![LaurentPolynomial.C c * T (-1), T 1]) (by
    intro p hp
    have hle : nodeIdeal c ≤ RingHom.ker (aeval
        ![LaurentPolynomial.C c * T (-1), T 1] : MvPolynomial (Fin 2) A →ₐ[A] A[T;T⁻¹]).toRingHom := by
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_assoc, ← LaurentPolynomial.T_add]
      simp [LaurentPolynomial.algebraMap_apply]
    exact hle hp)

/-- Restriction of `A[x,y]/(xy - c)` to the unit-open `x` invertible, written in the
coordinate `T` of the *previous* chart: `x ↦ T⁻¹`, `y ↦ c T`. -/
noncomputable def restrX (c : A) : NodeChart c →ₐ[A] A[T;T⁻¹] :=
  Ideal.Quotient.liftₐ _ (aeval ![T (-1), LaurentPolynomial.C c * T 1]) (by
    intro p hp
    have hle : nodeIdeal c ≤ RingHom.ker (aeval
        ![T (-1), LaurentPolynomial.C c * T 1] : MvPolynomial (Fin 2) A →ₐ[A] A[T;T⁻¹]).toRingHom := by
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_left_comm, ← LaurentPolynomial.T_add]
      simp [LaurentPolynomial.algebraMap_apply]
    exact hle hp)

/-- The chart map `A[X,Y]/(XY - r^(j+l+1)) → A[x,y]/(xy - r)`, `X ↦ r^j x`, `Y ↦ r^l y`.
With `e = j + l + 1` and `i = e k + j` this is the map `U_i → V_k` (`l = e - j - 1`). -/
noncomputable def blockMap (j l : ℕ) : NodeChart (r ^ (j + l + 1)) →ₐ[A] NodeChart r :=
  Ideal.Quotient.liftₐ _ (aeval ![algebraMap A _ (r ^ j) * Ideal.Quotient.mk _ (X 0),
      algebraMap A _ (r ^ l) * Ideal.Quotient.mk _ (X 1)]) (by
    intro p hp
    have hle : nodeIdeal (r ^ (j + l + 1)) ≤ RingHom.ker (aeval (R := A)
        ![algebraMap A (NodeChart r) (r ^ j) * Ideal.Quotient.mk _ (X 0),
          algebraMap A _ (r ^ l) * Ideal.Quotient.mk _ (X 1)]).toRingHom := by
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sub_eq_zero, mul_mul_mul_comm, nodeChart_rel, ← map_mul, ← map_mul, ← pow_add,
        ← pow_succ]
    exact hle hp)

lemma blockMap_x (j l : ℕ) : blockMap r j l (Ideal.Quotient.mk _ (X 0)) =
    algebraMap A _ (r ^ j) * Ideal.Quotient.mk _ (X 0) := by
  simp [blockMap]

lemma blockMap_y (j l : ℕ) : blockMap r j l (Ideal.Quotient.mk _ (X 1)) =
    algebraMap A _ (r ^ l) * Ideal.Quotient.mk _ (X 1) := by
  simp [blockMap]

/-- Two algebra maps out of a node chart agree once they agree on `x` and `y`. -/
lemma nodeChart_algHom_ext {c : A} {B : Type*} [CommRing B] [Algebra A B]
    {f g : NodeChart c →ₐ[A] B}
    (hx : f (Ideal.Quotient.mk _ (X 0)) = g (Ideal.Quotient.mk _ (X 0)))
    (hy : f (Ideal.Quotient.mk _ (X 1)) = g (Ideal.Quotient.mk _ (X 1))) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- **Cross-block overlap, left side.**  The last fine chart `j = e-1` of block `k` (so
`l = 0`), restricted to its unit-open `y` invertible, agrees with the coarse chart `V_k`
restricted to its unit-open `Y` invertible: both send `X ↦ r^e T⁻¹`, `Y ↦ T`. -/
theorem crossBlock_left (j : ℕ) :
    (restrY r).comp (blockMap r j 0) = restrY (r ^ (j + 0 + 1)) := by
  apply nodeChart_algHom_ext
  · rw [AlgHom.comp_apply, blockMap_x, map_mul, AlgHom.commutes]
    simp only [restrY, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk,
      RingHom.coe_coe, aeval_X, Matrix.cons_val_zero]
    rw [← mul_assoc, LaurentPolynomial.algebraMap_apply, ← map_mul]
    simp [pow_succ]
  · rw [AlgHom.comp_apply, blockMap_y, map_mul, AlgHom.commutes]
    simp [restrY]

/-- **Cross-block overlap, right side.**  The first fine chart `j = 0` of block `k+1`,
restricted to its unit-open `x` invertible (coordinate `T = y` of the previous fine chart),
agrees with the coarse chart `V_(k+1)` restricted to its unit-open `X` invertible in the
coarse transition coordinate `T = Y_k`: both send `X ↦ T⁻¹`, `Y ↦ r^e T`. -/
theorem crossBlock_right (l : ℕ) :
    (restrX r).comp (blockMap r 0 l) = restrX (r ^ (0 + l + 1)) := by
  apply nodeChart_algHom_ext
  · rw [AlgHom.comp_apply, blockMap_x, map_mul, AlgHom.commutes]
    simp [restrX]
  · rw [AlgHom.comp_apply, blockMap_y, map_mul, AlgHom.commutes]
    simp only [restrX, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk,
      RingHom.coe_coe, aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [← mul_assoc, LaurentPolynomial.algebraMap_apply, ← map_mul]
    simp [pow_succ]

end Block

/-! ## Which fine node shifts descend -/

/-- The fine node shift `i ↦ i + m` descends along the block index `i ↦ ⌊i/e⌋` (to some map
of coarse node indices) iff `e ∣ m`. -/
theorem nodeIndex_descends_iff (e : ℤ) (he : 0 < e) (m : ℤ) :
    (∃ g : ℤ → ℤ, ∀ i : ℤ, (i + m) / e = g (i / e)) ↔ e ∣ m := by
  constructor
  · rintro ⟨g, hg⟩
    by_contra hdvd
    -- compare the first and the last fine node of block `0`
    have h0 := hg 0
    have h1 := hg (e - 1)
    have hz : (0 : ℤ) / e = 0 := by simp
    have he1 : (e - 1) / e = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hz] at h0; rw [he1] at h1
    have hm : (0 + m) / e = (e - 1 + m) / e := h0.trans h1.symm
    have hmod : m % e ≠ 0 := fun h => hdvd (Int.dvd_of_emod_eq_zero h)
    have hlt : 0 ≤ m % e := Int.emod_nonneg _ (by omega)
    have hlt' : m % e < e := Int.emod_lt_of_pos _ he
    have hdecomp := Int.emod_add_mul_ediv m e
    have : (e - 1 + m) / e = m / e + 1 := by
      have : e - 1 + m = (m % e - 1) + e * (m / e + 1) := by linarith
      rw [this, Int.add_mul_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    rw [zero_add, this] at hm
    omega
  · rintro ⟨d, rfl⟩
    refine ⟨fun k => k + d, fun i => ?_⟩
    show (i + e * d) / e = i / e + d
    rw [Int.add_mul_ediv_left _ _ (by omega)]

/-- When `e ∣ m`, the descended map of coarse node indices is forced to be `k ↦ k + m/e`. -/
theorem nodeIndex_descends_unique (e : ℤ) (he : 0 < e) (d : ℤ) (g : ℤ → ℤ)
    (hg : ∀ i : ℤ, (i + e * d) / e = g (i / e)) (k : ℤ) : g k = k + d := by
  have := hg (e * k)
  rw [Int.mul_ediv_cancel_left _ (by omega), ← mul_add,
    Int.mul_ediv_cancel_left _ (by omega)] at this
  exact this.symm

end GateAKernels.NodalContraction

#print axioms GateAKernels.NodalContraction.nodeChart_mul_eq_zero
#print axioms GateAKernels.NodalContraction.xChartIdeal
#print axioms GateAKernels.NodalContraction.XChart
#print axioms GateAKernels.NodalContraction.xChartPoly
#print axioms GateAKernels.NodalContraction.nodeChart_rel
#print axioms GateAKernels.NodalContraction.xChartPoly_ideal_le
#print axioms GateAKernels.NodalContraction.xChartToFine
#print axioms GateAKernels.NodalContraction.xChartToFine_surjective
#print axioms GateAKernels.NodalContraction.xChart_torsion_rel
#print axioms GateAKernels.NodalContraction.xChartToFine_eq_zero_iff
#print axioms GateAKernels.NodalContraction.xChartToFine_eq_zero_iff_pow
#print axioms GateAKernels.NodalContraction.rChartIdeal
#print axioms GateAKernels.NodalContraction.RChart
#print axioms GateAKernels.NodalContraction.rChartPoly
#print axioms GateAKernels.NodalContraction.rChartPoly_ideal_le
#print axioms GateAKernels.NodalContraction.rChartToCoarse
#print axioms GateAKernels.NodalContraction.rChartToCoarse_surjective
#print axioms GateAKernels.NodalContraction.rChart_torsion_rel
#print axioms GateAKernels.NodalContraction.rChartToCoarse_eq_zero_iff
#print axioms GateAKernels.NodalContraction.rChartToCoarse_eq_zero_iff_pow
#print axioms GateAKernels.NodalContraction.restrY
#print axioms GateAKernels.NodalContraction.restrX
#print axioms GateAKernels.NodalContraction.blockMap
#print axioms GateAKernels.NodalContraction.blockMap_x
#print axioms GateAKernels.NodalContraction.blockMap_y
#print axioms GateAKernels.NodalContraction.nodeChart_algHom_ext
#print axioms GateAKernels.NodalContraction.crossBlock_left
#print axioms GateAKernels.NodalContraction.crossBlock_right
#print axioms GateAKernels.NodalContraction.nodeIndex_descends_iff
#print axioms GateAKernels.NodalContraction.nodeIndex_descends_unique
