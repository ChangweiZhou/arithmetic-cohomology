import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Lengths over the base and over the surface stalk (N12, item 3: bridge to the pairing)

The orders of N12-ORD are `R`-lengths (`R = 𝒪_{K,v}`, a DVR); the consumer's pairing on the
regular model is `Σ_x ℓ_{𝒪_{X,x}}(·) · log #κ(x)`. This module relates the two.
* `length_restrictScalars_of_surjective`: `ℓ_R = ℓ_S` along a surjective algebra map `R ↠ S`.
* `length_quot_sup_eq`: `ℓ_B(B/(I+J)) = ℓ_{B/I}((B/I)/J̄)` — the local intersection number of
  `Y = (t)` and `D = (f)` at `x` is the multiplicity of `D|_Y` at `x`, and also the colength
  of `t` on `𝒪_{D,x}`.
* `length_eq_finrank_mul_length`: for a local hom `R → B` with finite residue extension and
  `N` of finite `B`-length, `ℓ_R(N) = [κ_B : κ_R] · ℓ_B(N)`.
* `length_mul_log_card`: `ℓ_R(N) · log #κ_R = ℓ_B(N) · log #κ_B` (finite residue fields not
  needed for the statement; `Nat.card` is `0` for infinite ones).
-/

set_option autoImplicit false
open Module IsLocalRing

namespace ArithCoh.Deligne.Noether

section Surj

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- `R`-submodules = `S`-submodules when `R → S` is surjective. -/
def submoduleOrderIsoOfSurjectiveAlg (h : Function.Surjective (algebraMap R S)) :
    Submodule S M ≃o Submodule R M where
  toFun N := N.restrictScalars R
  invFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun s m hm => by
        obtain ⟨r, rfl⟩ := h s
        rw [algebraMap_smul]
        exact N.smul_mem r hm }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Length is unchanged by restricting scalars along a surjective algebra map. -/
theorem length_restrictScalars_of_surjective (h : Function.Surjective (algebraMap R S)) :
    Module.length R M = Module.length S M := by
  rw [Module.length_eq_height, Module.length_eq_height,
    ← Order.height_orderIso (submoduleOrderIsoOfSurjectiveAlg M h) ⊤]
  rfl

/-- **Local intersection multiplicity, read on either branch**: `ℓ_B(B/(I+J)) =
ℓ_{B/I}((B/I)/J̄)`. With `I = (t)` (component `Y`) and `J = (f)` (horizontal `D`), the local term
`ℓ(𝒪_{X,x}/(t,f))` is the multiplicity of `D|_Y` at `x` on `Y` (and, with `I`, `J` swapped, the
colength of `t` on `𝒪_{D,x}`). -/
theorem length_quot_sup_eq (B : Type*) [CommRing B] (I J : Ideal B) :
    Module.length B (B ⧸ (I ⊔ J)) =
      Module.length (B ⧸ I) ((B ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  rw [← length_restrictScalars_of_surjective (R := B) (S := B ⧸ I)
    ((B ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective]
  exact (DoubleQuot.quotQuotEquivQuotSupₐ B I J).toLinearEquiv.length_eq.symm

end Surj

section Residue

variable {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [IsLocalRing B] [Algebra R B]
  [IsLocalHom (algebraMap R B)]

variable [Module.Finite (ResidueField R) (ResidueField B)]

/-- `ℓ_R(κ_B) = [κ_B : κ_R]`. -/
theorem length_residueField_eq_finrank :
    Module.length R (ResidueField B) =
      (Module.finrank (ResidueField R) (ResidueField B) : ℕ∞) := by
  rw [length_restrictScalars_of_surjective (S := ResidueField R) (ResidueField B)
    (IsLocalRing.residue_surjective), Module.length_eq_finrank]

/-- A simple `B`-module has `R`-length `[κ_B : κ_R]`. -/
theorem length_simple_eq_finrank (S : Type*) [AddCommGroup S] [Module B S] [Module R S]
    [IsScalarTower R B S] [IsSimpleModule B S] :
    Module.length R S = (Module.finrank (ResidueField R) (ResidueField B) : ℕ∞) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule B S›
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  rw [(e.restrictScalars R).length_eq]
  exact length_residueField_eq_finrank

/-- **Lengths and residue degree.** For a local homomorphism `R → B` with finite residue
extension and a `B`-module `N` of finite length, `ℓ_R(N) = [κ_B : κ_R] · ℓ_B(N)`. -/
theorem length_eq_finrank_mul_length : ∀ (N : Type*) [AddCommGroup N] [Module B N],
    IsFiniteLength B N → ∀ [Module R N] [IsScalarTower R B N],
    Module.length R N =
      (Module.finrank (ResidueField R) (ResidueField B) : ℕ∞) * Module.length B N := by
  intro N _ _ hN
  induction hN with
  | of_subsingleton => intro _ _; simp [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N' _ _ ih =>
    intro _ _
    have hB := Module.length_eq_add_of_exact N'.subtype N'.mkQ Subtype.val_injective
      N'.mkQ_surjective (LinearMap.exact_subtype_mkQ N')
    have hR := Module.length_eq_add_of_exact (N'.subtype.restrictScalars R)
      (N'.mkQ.restrictScalars R) Subtype.val_injective N'.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N')
    rw [hR, hB, ih, length_simple_eq_finrank (R := R) (B := B) (M ⧸ N'),
      Module.length_eq_one B (M ⧸ N'), mul_add, mul_one]

/-- `#κ_B = (#κ_R)^{[κ_B : κ_R]}`. -/
theorem card_residueField_eq_pow :
    Nat.card (ResidueField B) =
      Nat.card (ResidueField R) ^ Module.finrank (ResidueField R) (ResidueField B) :=
  Module.natCard_eq_pow_finrank

/-- **Orders over the base vs. local terms of the arithmetic pairing.** For `N` of finite
`B`-length: `ℓ_R(N) · log #κ_R = ℓ_B(N) · log #κ_B`. With `R = 𝒪_{K,v}`, `B = 𝒪_{X,x}` and
`N = 𝒪_{X,x}/(t, f)`, the left side is `ord_v · log q_v` and the right side is the local term
`(·,·)_x log #κ(x)` of the consumer's pairing. -/
theorem length_mul_log_card (N : Type*) [AddCommGroup N] [Module B N] [Module R N]
    [IsScalarTower R B N] (hN : IsFiniteLength B N) :
    ((Module.length R N).toNat : ℝ) * Real.log (Nat.card (ResidueField R)) =
      ((Module.length B N).toNat : ℝ) * Real.log (Nat.card (ResidueField B)) := by
  rw [length_eq_finrank_mul_length (R := R) N hN, card_residueField_eq_pow (R := R) (B := B), ENat.toNat_mul,
    ENat.toNat_coe, Nat.cast_pow, Real.log_pow]
  push_cast; ring

end Residue

end ArithCoh.Deligne.Noether
