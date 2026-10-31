import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Order.KrullDimension

/-! # Lengths along a surjection of local rings (N13 / semistability, local algebra)

* `length_compHom_of_surjective`: for `φ : A ↠ R` and an `R`-module `M`, `ℓ_A(M) = ℓ_R(M)`.
* `map_maximalIdeal_of_surjective`: `φ(𝔪_A) = 𝔪_R`.
* `length_quot_maximalIdeal_pow_of_surjective`: `ℓ_R(R/𝔪_R^k) = ℓ_A(A/(𝔪_A^k + ker φ))`.

Used to read the Hilbert–Samuel data of a fibre local ring `R = A/(π)` on the surface stalk `A`.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

section Transfer

variable {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (hφ : Function.Surjective φ)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- `R`-submodules and `A`-submodules (scalars through a surjection `φ : A → R`) coincide. -/
def submoduleOrderIsoOfSurjective :
    letI : Module A M := Module.compHom M φ
    Submodule R M ≃o Submodule A M :=
  letI : Module A M := Module.compHom M φ
  { toFun := fun N =>
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun a m hm => N.smul_mem (φ a) hm }
    invFun := fun N =>
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun r m hm => by
          obtain ⟨a, rfl⟩ := hφ r
          exact N.smul_mem a hm }
    left_inv := fun N => rfl
    right_inv := fun N => rfl
    map_rel_iff' := Iff.rfl }

include hφ in
/-- Length is unchanged by restricting scalars along a surjective ring hom. -/
theorem length_compHom_of_surjective :
    letI : Module A M := Module.compHom M φ
    Module.length A M = Module.length R M := by
  letI : Module A M := Module.compHom M φ
  rw [Module.length_eq_height, Module.length_eq_height,
    ← Order.height_orderIso (submoduleOrderIsoOfSurjective φ hφ M) ⊤]
  rfl

end Transfer

section QuotTransfer

variable {A R : Type*} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]

/-- For a surjective ring hom of local rings, the maximal ideal maps onto the maximal ideal. -/
theorem map_maximalIdeal_of_surjective (φ : A →+* R) (hφ : Function.Surjective φ) :
    (maximalIdeal A).map φ = maximalIdeal R := by
  have := IsLocalHom.of_surjective φ hφ
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun hu => ha (isUnit_of_map_unit φ a hu)
  · intro r hr
    obtain ⟨a, rfl⟩ := hφ r
    refine Ideal.mem_map_of_mem φ ?_
    simp only [mem_maximalIdeal, mem_nonunits_iff] at hr ⊢
    exact fun hu => hr (hu.map φ)

theorem comap_maximalIdeal_pow (φ : A →+* R) (hφ : Function.Surjective φ) (k : ℕ) :
    (maximalIdeal R ^ k).comap φ = maximalIdeal A ^ k ⊔ RingHom.ker φ := by
  rw [← map_maximalIdeal_of_surjective φ hφ, ← Ideal.map_pow, Ideal.comap_map_of_surjective φ hφ]
  rfl

/-- `ℓ_R(R/𝔪_R^k) = ℓ_A(A/(𝔪_A^k + ker φ))` for a surjection of local rings `φ : A → R`. -/
theorem length_quot_maximalIdeal_pow_of_surjective (φ : A →+* R) (hφ : Function.Surjective φ)
    (k : ℕ) :
    Module.length R (R ⧸ maximalIdeal R ^ k) =
      Module.length A (A ⧸ (maximalIdeal A ^ k ⊔ RingHom.ker φ)) := by
  letI : Module A (R ⧸ maximalIdeal R ^ k) := Module.compHom _ φ
  rw [← length_compHom_of_surjective φ hφ]
  let L : A →ₗ[A] R ⧸ maximalIdeal R ^ k :=
    { toFun := fun a => Ideal.Quotient.mk _ (φ a)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by
        simp only [smul_eq_mul, map_mul, RingHom.id_apply]
        rfl }
  have hL : Function.Surjective L := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := hφ r
    exact ⟨a, rfl⟩
  have hker : LinearMap.ker L = maximalIdeal A ^ k ⊔ RingHom.ker φ := by
    rw [← comap_maximalIdeal_pow φ hφ k]
    ext a
    simp [L, Ideal.Quotient.eq_zero_iff_mem]
  rw [← (L.quotKerEquivOfSurjective hL).length_eq, hker]

end QuotTransfer

end ArithCoh.Deligne.Noether
