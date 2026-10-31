import RequestProject.Deligne.FRR.ZGenericFibreResidue
import Mathlib.RingTheory.Algebraic.Basic

/-! # Row Z15 `hdual` (R1'): a transcendental element of `K(X)` from a non-field stalk (worker wF1)

* **`frrZK_transcendental_of_local_hom`**: a local ring `S` that is not a field, embedded in a field
  `F ⊇ K` with `K ⊆ S` (inside `F`), gives an element of `F` transcendental over `K` (a nonzero `π ∈ 𝔪_S`;
  an algebraic `π` would have `π⁻¹ ∈ K[π] ⊆ S`);
* **`frrZK_exists_transcendental_of_stalk`**: `X` integral over a domain `R`, `K = Frac R` acting on `K(X)` by
  `IsFractionRing.lift` of constants `c` factoring through the stalks (`hcb`; FRR's `frrZConstAlgebraK` with
  `RR.actualRRConst_eq_algebraMap`), `y` over the generic point of `Spec R` with `O_{X,y}` not a field
  (e.g. a DVR at a closed point of `X_K`, Z15F `frrZ_genericFibre_closedPoint_isDVR`): `K(X)` has an element
  transcendental over `K` (the input `htr` of `ZKChartField`/`ZKChartGeneric`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry

namespace ArithCoh.Deligne.FRR
universe u

theorem frrZK_transcendental_of_local_hom {K F S : Type u} [Field K] [Field F] [Algebra K F]
    [CommRing S] [IsLocalRing S] (hS : ¬ IsField S) (j : S →+* F) (hj : Function.Injective j)
    (hK : ∀ k : K, algebraMap K F k ∈ j.range) : ∃ g : F, Transcendental K g := by
  obtain ⟨π, hπm, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hS ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h))
  let O : Subalgebra K F :=
    { j.range with algebraMap_mem' := hK }
  refine ⟨j π, fun halg => ?_⟩
  have hinv := O.inv_mem_of_algebraic (x := ⟨j π, π, rfl⟩) halg
  obtain ⟨s, hs⟩ : (j π)⁻¹ ∈ j.range := hinv
  have hjπ : j π ≠ 0 := fun h => hπ0 (hj (h.trans (map_zero j).symm))
  have hu : π * s = 1 := hj (by rw [map_mul, hs, mul_inv_cancel₀ hjπ, map_one])
  exact (IsLocalRing.mem_maximalIdeal π).mp hπm (IsUnit.of_mul_eq_one s hu)

variable {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of R))

/-- **`htr` from a stalk over the generic point of `Spec R` that is not a field.** -/
theorem frrZK_exists_transcendental_of_stalk (c : R →+* X.functionField) (hc : Function.Injective c)
    (hcb : ∀ y r, c r = algebraMap (X.presheaf.stalk y) X.functionField (frrZBaseGerm f y r))
    (y : X) (hy : (f y).asIdeal = ⊥) (hO : ¬ IsField (X.presheaf.stalk y)) :
    letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
    ∃ g : X.functionField, Transcendental K g := by
  letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
  have hext : algebraMap K X.functionField =
      (algebraMap (X.presheaf.stalk y) X.functionField).comp (frrZStalkK f K y hy) :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, frrZStalkK_algebraMap, ← hcb]
      exact IsFractionRing.lift_algebraMap hc r)
  exact frrZK_transcendental_of_local_hom hO _
    (IsFractionRing.injective (X.presheaf.stalk y) X.functionField)
    fun k => ⟨frrZStalkK f K y hy k, by rw [hext]; rfl⟩

end ArithCoh.Deligne.FRR
