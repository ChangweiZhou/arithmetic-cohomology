module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

/-!
# Faltings (1984), p.421: positive fixed-class residue, number-field ideal model

We do NOT reprove Poisson summation or the Dirichlet unit theorem.
They, together with the unit fundamental cone, counting asymptotics,
and the class number formula, are ALREADY in pinned Mathlib:
  * NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem
  * NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop
  * LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg

Instead we derive a genuine classwise zeta residue for EVERY ideal
class of EVERY number field, not just the earlier K=Q rank-one model.

The coefficients count ACTUAL nonzero integral ideals of norm n in
one ideal class C. They are finite, and their cumulative sum is
shown equal to the already-proved original classwise ideal counting
function. The Abelian (nonnegative coefficient) L-series theorem then
gives a STRICTLY POSITIVE residue, with the explicit archimedean
regulator/discriminant/torsion constant:

    lim_{s -> 1+} (s-1)*zeta_{K,C}(s)
      = 2^r1 (2*pi)^r2 R_K / (w_K sqrt(|disc K|)) > 0.

This is a real mathematical special case of the residue/units mechanism
and reuses pinned Mathlib rather than rebuilding its analytic kernel.

It is NOT Faltings's original rank-h0 Arakelov Green fixed-class
series: the remaining producer must identify its arithmetic-divisor
orbits and metric with the relevant ideal-class/section-counting
object, which generally requires higher-rank adelic lattice methods.
We do not claim meromorphic continuation from this right-hand limit.

Source WIP: this file has not been typechecked by the pinned Lean kernel.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology NumberField NumberField.Ideal
open scoped nonZeroDivisors Real

namespace ArithCoh.Faltings.Calculus

variable (K : Type*) [Field K] [NumberField K]

/-- Actual nonzero ideals representing one integral ideal class. -/
abbrev nonzeroIdealsInClass (C : ClassGroup (𝓞 K)) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}

/-- Number of nonzero integral ideals in class C of exact norm n. -/
noncomputable def idealClassNormCount (C : ClassGroup (𝓞 K)) (n : ℕ) : ℕ :=
  Nat.card {I : nonzeroIdealsInClass K C //
    Ideal.absNorm (I.val : Ideal (𝓞 K)) = n}

/-- The classwise ideal Dirichlet series, independently of its pole. -/
noncomputable def idealClassDirichletZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ => idealClassNormCount K C n) s

/-- The exact classwise coefficient-counting identity.
There is no hCount or finite-index cutoff supplied as a hypothesis:
the coefficient fibres are finite because Mathlib has already
proved finiteness of integral ideals of fixed norm. -/
theorem idealClassNormCount_sum_eq_bound
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, idealClassNormCount K C k) =
      Nat.card {I : (Ideal (𝓞 K))⁰ //
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n ∧
        ClassGroup.mk0 I = C} := by
  classical
  let X := nonzeroIdealsInClass K C
  let f : X → ℕ := fun I => Ideal.absNorm (I.val : Ideal (𝓞 K))
  have hfin : ∀ k : ℕ, Set.Finite {x : X | f x = k} := by
    intro k
    apply Set.Finite.of_finite_image
      (f := fun x : X => (x.val : Ideal (𝓞 K)))
    · apply (Ideal.finite_setOf_absNorm_eq k).subset
      intro I hI
      obtain ⟨x, hx, rfl⟩ := hI
      exact hx
    · intro x hx y hy h
      apply Subtype.ext
      apply Subtype.ext
      exact h
  have hFibre := Finset.card_preimage_eq_sum_card_image_eq
    (f := f) (s := Finset.Icc 1 n) (fun k _ => hfin k)
  have hEquiv :
      (f ⁻¹' (Finset.Icc 1 n : Set ℕ)) ≃
        {I : (Ideal (𝓞 K))⁰ //
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n ∧
          ClassGroup.mk0 I = C} := {
    toFun x := ⟨x.val.val,
      ⟨(Finset.mem_Icc.mp x.property).2, x.val.property⟩⟩
    invFun x := ⟨⟨x.val, x.property.2⟩,
      Finset.mem_Icc.mpr
        ⟨Ideal.absNorm_pos_of_nonZeroDivisors x.val,
          x.property.1⟩⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }
  calc
    (∑ k ∈ Finset.Icc 1 n, idealClassNormCount K C k) =
        Nat.card (f ⁻¹' (Finset.Icc 1 n : Set ℕ)) := by
      simpa only [idealClassNormCount, f, X,
        nonzeroIdealsInClass] using hFibre.symm
    _ = _ := Nat.card_congr hEquiv

/-- The positive residue is exactly the *classwise* constant
(already obtained for fixed ideal classes by number-field
geometry of numbers, including the unit fundamental cone). -/
noncomputable def idealClassResidue : ℝ :=
  (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
     (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
       NumberField.Units.regulator K) /
    (NumberField.Units.torsionOrder K *
      Real.sqrt |NumberField.discr K|)

theorem idealClassResidue_pos : 0 < idealClassResidue K := by
  unfold idealClassResidue
  apply div_pos
  · exact mul_pos
      (mul_pos (by positivity) (by positivity))
      (NumberField.Units.regulator_pos K)
  · exact mul_pos
      (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K))
      (Real.sqrt_pos_of_pos
        (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))))

/-- Nonzero ideals in a fixed class have a GENUINE positive pole
at s=1, derived from existing fixed-class ideal asymptotics and
nonnegative-coefficient Abelian L-series machinery.
No assumption of a classwise pole or residue is passed in. -/
theorem idealClassDirichletZeta_positive_residue
    (C : ClassGroup (𝓞 K)) :
    Tendsto
      (fun s : ℝ => (s-1)*idealClassDirichletZeta K C s)
      (𝓝[>] (1:ℝ)) (𝓝 (idealClassResidue K)) ∧
      0 < idealClassResidue K := by
  have hCoeffNonneg (n : ℕ) :
      (0:ℝ) ≤ (idealClassNormCount K C n : ℝ) :=
    Nat.cast_nonneg _
  have hCount :
      Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.Icc 1 n,
          (idealClassNormCount K C k : ℝ)) / (n:ℝ))
        atTop (𝓝 (idealClassResidue K)) := by
    have hOrig := (NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C).comp
      tendsto_natCast_atTop_atTop
    have hsum (n : ℕ) :
        (∑ k ∈ Finset.Icc 1 n, (idealClassNormCount K C k : ℝ)) =
          (Nat.card {I : (Ideal (𝓞 K))⁰ //
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n ∧ ClassGroup.mk0 I = C} : ℝ) := by
      exact_mod_cast idealClassNormCount_sum_eq_bound K C n
    simp_rw [hsum]
    simpa only [Function.comp_def, Nat.cast_le, idealClassResidue] using hOrig
  exact ⟨LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
      (fun n => (idealClassNormCount K C n : ℝ))
      hCount hCoeffNonneg,
    idealClassResidue_pos K⟩

end ArithCoh.Faltings.Calculus
