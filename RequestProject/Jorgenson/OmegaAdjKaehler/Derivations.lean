import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Extending and comparing derivations (pure algebra)

Two extension principles and two uniqueness principles for derivations, used to move the
adjunction derivation from an arithmetic section ring to complex-fibre section rings:

* `pushoutDerivation`: along a pushout `B = K ⊗[k] S` a `k`-derivation of `S` into a
  `B`-module extends to a `K`-derivation of `B` (`Ω[B/K] ≅ B ⊗[S] Ω[S/k]`);
* `localizationDerivation`: a derivation of `A` into an `A'`-module extends to the
  localization `A'` (`Ω[A'/k] ≅ A' ⊗[A] Ω[A/k]`, localization is formally étale);
* `derivation_ext_of_pushout`, `derivation_ext_of_isLocalization`: derivations agreeing on
  the image of `S` (resp. `A`) agree.
-/

noncomputable section

open TensorProduct KaehlerDifferential

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

section Pushout

variable {k K S B M : Type*} [CommRing k] [CommRing K] [CommRing S] [CommRing B]
  [Algebra k K] [Algebra k S] [Algebra k B] [Algebra S B] [Algebra K B]
  [IsScalarTower k S B] [IsScalarTower k K B] [Algebra.IsPushout k K S B]
  [AddCommGroup M] [Module B M] [Module S M] [IsScalarTower S B M]
  [Module k M] [IsScalarTower k S M] [Module K M] [IsScalarTower K B M]

/-- The base change of a derivation along a pushout square. -/
def pushoutDerivation (d : Derivation k S M) : Derivation K B M :=
  LinearMap.compDer (R := K) ((d.liftKaehlerDifferential.liftBaseChange B).comp
    (tensorKaehlerEquiv k K S B).symm.toLinearMap) (KaehlerDifferential.D K B)

theorem pushoutDerivation_algebraMap (d : Derivation k S M) (s : S) :
    pushoutDerivation (K := K) d (algebraMap S B s) = d s := by
  have h : (tensorKaehlerEquiv k K S B).symm (KaehlerDifferential.D K B (algebraMap S B s)) =
      (1 : B) ⊗ₜ[S] KaehlerDifferential.D k S s := by
    rw [LinearEquiv.symm_apply_eq, tensorKaehlerEquiv_tmul_D, one_smul]
  change (d.liftKaehlerDifferential.liftBaseChange B)
    ((tensorKaehlerEquiv k K S B).symm (KaehlerDifferential.D K B (algebraMap S B s))) = d s
  rw [h, LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

include k in
omit [Module S M] [IsScalarTower S B M] [Module k M] [IsScalarTower k S M]
  [IsScalarTower K B M] in
/-- `K`-derivations of a pushout are determined on the image of `S`. -/
theorem derivation_ext_of_pushout {d₁ d₂ : Derivation K B M}
    (h : ∀ s : S, d₁ (algebraMap S B s) = d₂ (algebraMap S B s)) : d₁ = d₂ := by
  ext b
  induction b using (Algebra.IsPushout.out (R := k) (S := K) (R' := S) (S' := B)).inductionOn with
  | zero => simp
  | tmul s => exact h s
  | smul c b e => rw [d₁.map_smul, d₂.map_smul, e]
  | add b₁ b₂ e₁ e₂ => rw [d₁.map_add, d₂.map_add, e₁, e₂]

end Pushout

section Localization

variable {k A A' M : Type*} [CommRing k] [CommRing A] [CommRing A']
  [Algebra k A] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
  (P : Submonoid A) [IsLocalization P A']
  [AddCommGroup M] [Module A' M] [Module A M] [IsScalarTower A A' M]
  [Module k M] [IsScalarTower k A M] [IsScalarTower k A' M]

/-- The extension of a derivation to a localization. -/
def localizationDerivation (d : Derivation k A M) : Derivation k A' M :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := A') P
  LinearMap.compDer (R := k) ((d.liftKaehlerDifferential.liftBaseChange A').comp
    (tensorKaehlerEquivOfFormallyEtale k A A').symm.toLinearMap)
      (KaehlerDifferential.D k A')

theorem localizationDerivation_algebraMap (d : Derivation k A M) (a : A) :
    localizationDerivation P d (algebraMap A A' a) = d a := by
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := A') P
  change (d.liftKaehlerDifferential.liftBaseChange A')
    ((tensorKaehlerEquivOfFormallyEtale k A A').symm
      (KaehlerDifferential.D k A' (algebraMap A A' a))) = d a
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]

include P in
omit [Module A M] [IsScalarTower A A' M] [IsScalarTower k A M] in
/-- Derivations of a localization are determined on the image of the base ring. -/
theorem derivation_ext_of_isLocalization {d₁ d₂ : Derivation k A' M}
    (h : ∀ a : A, d₁ (algebraMap A A' a) = d₂ (algebraMap A A' a)) : d₁ = d₂ := by
  refine Derivation.ext fun x => ?_
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective P x
  subst hx
  have hs : IsUnit (algebraMap A A' s) := IsLocalization.map_units A' s
  have key : ∀ d : Derivation k A' M, algebraMap A A' s • d (IsLocalization.mk' A' a s) =
      d (algebraMap A A' a) - IsLocalization.mk' A' a s • d (algebraMap A A' s) := by
    intro d
    have e := d.leibniz (algebraMap A A' s) (IsLocalization.mk' A' a s)
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left] at e
    rw [e, add_sub_cancel_right]
  apply (hs.smul_left_cancel).mp
  rw [key d₁, key d₂, h a, h s]

end Localization

section Quotient

variable {k R S M : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] [Module k M]
  [IsScalarTower k S M]

/-- Derivations out of a quotient are determined on the image of the presenting ring. -/
theorem derivation_ext_of_surjective (hs : Function.Surjective (algebraMap R S))
    {d₁ d₂ : Derivation k S M}
    (h : ∀ r : R, d₁ (algebraMap R S r) = d₂ (algebraMap R S r)) : d₁ = d₂ := by
  ext x
  obtain ⟨r, rfl⟩ := hs x
  exact h r

omit [IsScalarTower k S M] in
theorem derivation_eq_of_algebraMap_eq (δ : Derivation k R M)
    (hδ : ∀ r, algebraMap R S r = 0 → δ r = 0) {r₁ r₂ : R}
    (h : algebraMap R S r₁ = algebraMap R S r₂) : δ r₁ = δ r₂ := by
  have := hδ (r₁ - r₂) (by rw [map_sub, h, sub_self])
  rwa [δ.map_sub, sub_eq_zero] at this

omit [IsScalarTower k S M] in
/-- A derivation vanishing on the kernel of a surjection descends to the quotient. -/
def quotientDerivation (hs : Function.Surjective (algebraMap R S)) (δ : Derivation k R M)
    (hδ : ∀ r, algebraMap R S r = 0 → δ r = 0) : Derivation k S M :=
  Derivation.mk'
    { toFun := fun s => δ (Function.surjInv hs s)
      map_add' := fun a b => by
        rw [← δ.map_add]
        apply derivation_eq_of_algebraMap_eq δ hδ
        rw [map_add, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← δ.map_smul]
        apply derivation_eq_of_algebraMap_eq δ hδ
        rw [Function.surjInv_eq hs, Algebra.smul_def, Algebra.smul_def, map_mul,
          Function.surjInv_eq hs, ← IsScalarTower.algebraMap_apply] }
    (fun a b => by
      change δ (Function.surjInv hs (a * b)) = a • δ (Function.surjInv hs b) +
        b • δ (Function.surjInv hs a)
      rw [derivation_eq_of_algebraMap_eq δ hδ (r₂ := Function.surjInv hs a *
        Function.surjInv hs b) (by rw [map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs,
          Function.surjInv_eq hs]), δ.leibniz,
        ← algebraMap_smul S (Function.surjInv hs a), ← algebraMap_smul S (Function.surjInv hs b),
        Function.surjInv_eq hs, Function.surjInv_eq hs])

omit [IsScalarTower k S M] in
theorem quotientDerivation_algebraMap (hs : Function.Surjective (algebraMap R S))
    (δ : Derivation k R M) (hδ : ∀ r, algebraMap R S r = 0 → δ r = 0) (r : R) :
    quotientDerivation hs δ hδ (algebraMap R S r) = δ r :=
  derivation_eq_of_algebraMap_eq δ hδ (Function.surjInv_eq hs _)

end Quotient

end ArithCoh.Jorgenson.OmegaAdjKaehler
