import Mathlib

/-! # FRR M5b, global half: index of an order = finite mass of the relative norm

FRR (`ArakelovPrincipalFiniteNormFormula`, rr/FaltingsArakelovAlgebraicMeromorphicDim.lean:149)
lists "order vs norm on possibly non-normal orders" and "index vs norm for projective
`𝒪_K`-modules" as obstacles. Both are avoided here by going down to `ℤ`. A domain `A` finite over
`𝒪_K` is finite free over `ℤ`, so `Submodule.natAbs_det_equiv` gives `#(A/aA) = |N_{A/ℤ}(a)|`.
This needs no normality (`natCard_quot_span_singleton_eq_natAbs_norm`).
`Algebra.norm_localization` and `Algebra.norm_norm` turn this into `|N_{K/ℚ}(N_{L/K} a)|`.
The product formula then gives `− log ∏_{v finite} |N_{L/K} a|_v`
(`log_card_quot_eq_neg_log_finiteMass_norm`).

The finite product `∏ᶠ w : FinitePlace K, w x` is the body of FRR's
`ArithCoh.Faltings.Calculus.principalFiniteMass x`.
-/

set_option autoImplicit false
noncomputable section

open NumberField

namespace ArithCoh.Deligne.FRR

variable {A : Type*} [CommRing A] [IsDomain A] [Module.Free ℤ A] [Module.Finite ℤ A]

/-- **Index = norm for an order.** For a domain `A` that is finite free over `ℤ` (no
normality), `#(A/aA) = |N_{A/ℤ}(a)|`. -/
theorem natCard_quot_span_singleton_eq_natAbs_norm (a : A) (ha : a ≠ 0) :
    Nat.card (A ⧸ Ideal.span ({a} : Set A)) = (Algebra.norm ℤ a).natAbs := by
  classical
  let b := Module.Free.chooseBasis ℤ A
  rw [Algebra.norm_apply]
  have h := Submodule.natAbs_det_equiv ((Ideal.span ({a} : Set A)).restrictScalars ℤ)
    (b.equiv (Ideal.basisSpanSingleton b ha) (Equiv.refl _))
  rw [← Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv ℤ
    (Ideal.span ({a} : Set A))).toEquiv, ← h]
  congr 2
  refine b.ext fun i => ?_
  show ((b.equiv (Ideal.basisSpanSingleton b ha) (Equiv.refl _)) (b i) : A) = a * b i
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, Ideal.basisSpanSingleton_apply]

omit [IsDomain A] [Module.Finite ℤ A] in
/-- `ℤ → A` is injective for a nonzero free `ℤ`-module. -/
theorem algebraMap_int_injective_of_free [Nontrivial A] :
    Function.Injective (algebraMap ℤ A) := by
  intro u v huv
  have h : algebraMap ℤ A (u - v) = 0 := by rw [map_sub, huv, sub_self]
  rw [Algebra.algebraMap_eq_smul_one] at h
  rcases smul_eq_zero.mp h with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 one_ne_zero

variable (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]

/-- The fraction field of an order is its localization at `ℤ ∖ 0`. -/
theorem isLocalization_int_of_isFractionRing :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) L := by
  have hinjA : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hint0 : ∀ m : ℤ, m ≠ 0 → algebraMap ℤ A m ≠ 0 := by
    intro m hm h
    rw [Algebra.algebraMap_eq_smul_one] at h
    rcases smul_eq_zero.mp h with h' | h'
    · exact hm h'
    · exact one_ne_zero h'
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, by rw [hinjA h]⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [isUnit_iff_ne_zero, map_ne_zero_iff _ hinjA]
    exact hint0 m (mem_nonZeroDivisors_iff_ne_zero.mp hm)
  · obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hs0 : (s : A) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hsI : (s : A) ∈ Ideal.span ({(s : A)} : Set A) := Ideal.subset_span rfl
    have hcomap := Ideal.comap_ne_bot_of_integral_mem hs0 hsI
      (Algebra.IsIntegral.isIntegral (R := ℤ) (s : A))
    obtain ⟨m, hmI, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hmI)
    refine ⟨⟨x * t, ⟨algebraMap ℤ A m, m, mem_nonZeroDivisors_of_ne_zero hm0, rfl⟩⟩, ?_⟩
    show z * algebraMap A L (algebraMap ℤ A m) = algebraMap A L (x * t)
    have hxs' : z * algebraMap A L (s : A) = algebraMap A L x := hxs
    rw [← ht, map_mul, map_mul]
    linear_combination (algebraMap A L t) * hxs'

/-- **Index of an order = finite mass of the relative norm.** Let `A` be a domain, finite free
over `ℤ` (no normality), `L = Frac A`, and `K ⊆ L` a number field. For `a ≠ 0` in `A`,
`log #(A/aA) = − log ∏_{v finite} |N_{L/K}(a)|_v`. -/
theorem log_card_quot_eq_neg_log_finiteMass_norm (K : Type*) [Field K] [NumberField K]
    [Algebra K L] (a : A) (ha : a ≠ 0) :
    Real.log (Nat.card (A ⧸ Ideal.span ({a} : Set A)) : ℝ) =
      -Real.log (∏ᶠ w : FinitePlace K, w (Algebra.norm K (algebraMap A L a))) := by
  haveI := isLocalization_int_of_isFractionRing (A := A) L
  haveI : CharZero L := by
    have hinj : Function.Injective (algebraMap ℤ L) := by
      rw [IsScalarTower.algebraMap_eq ℤ A L]
      exact (IsFractionRing.injective A L).comp algebraMap_int_injective_of_free
    exact charZero_of_injective_algebraMap hinj
  haveI : Module.Finite ℚ L :=
    Module.Finite.of_isLocalization ℤ A (Rₚ := ℚ) (Sₚ := L) (nonZeroDivisors ℤ)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  set y : L := algebraMap A L a
  have hy : y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr ha
  set x : K := Algebra.norm K y
  have hx : x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  -- index = |N_{A/ℤ} a| = |N_{L/ℚ} y| = |N_{K/ℚ} x|
  have h1 : ((Nat.card (A ⧸ Ideal.span ({a} : Set A)) : ℕ) : ℚ) = |Algebra.norm ℚ x| := by
    rw [natCard_quot_span_singleton_eq_natAbs_norm a ha, Nat.cast_natAbs,
      Algebra.norm_norm (R := ℚ) (S := K) (a := y)]
    have h2 := Algebra.norm_localization (R := ℤ) (Rₘ := ℚ) (S := A) (Sₘ := L)
      (nonZeroDivisors ℤ) a
    rw [h2]
    simp
  have hprod := NumberField.prod_abs_eq_one hx
  rw [NumberField.InfinitePlace.prod_eq_abs_norm] at hprod
  have hN : (0 : ℝ) < ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
    have : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    exact_mod_cast abs_pos.mpr this
  have hfin : ∏ᶠ w : FinitePlace K, w x = (((|Algebra.norm ℚ x| : ℚ) : ℝ))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  rw [hfin, Real.log_inv, neg_neg]
  congr 1
  exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) h1

end ArithCoh.Deligne.FRR
