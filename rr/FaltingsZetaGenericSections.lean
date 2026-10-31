import FaltingsZetaDivisorSectionsReverse  -- frrZ_mem_L_iff, frrZ_ordAt_nonneg_of_stalk, frrZ_divisorCover (this worker)
import FaltingsRRFibreDivisor             -- actualRRConst(_injective), actualRRConstUnit, actualRRConstOrd_pos, _const_horizontal
import RequestProject.Deligne.FRR.ZGenericSections
import RequestProject.Deligne.FRR.ZClearVertical

/-! # Row Z15 (iii) on `X_K`: `K ⊗_{O_K} H⁰(X, O(D)) = {f : D + div f ≥ 0 at the horizontal primes}`

SOURCE ONLY / UNCOMPILED here (FRR's closure is not built on our side). Compiled core (milestone Z15G,
receipt `RECEIPT_2026-10-31_Z15G_generic_sections.txt`): `RequestProject/Deligne/FRR/ZGenericSections.lean`
(`frrZHR0Equiv_smul`, `frrZHR0LinearEquiv`, `frrZGenericH0Equiv`), `ZTensorSpan.lean`
(`frrZTensorSpanEquiv`, `frrZ_mem_span_iff`), `ZClearVertical.lean` (`frrZ_clear_vertical`).
FRR names at gifted-allen 1b7722d70 / cd00b3cce.

* `frrZConstAlgebra`, `frrZConstAlgebraK`: `O_K → K(X)` is FRR's `actualRRConst` (injective, flatness), so
  `K = Frac O_K` acts on `K(X)` (`IsFractionRing.lift`), compatibly.
* `frrZ_const_eq_germ`: `actualRRConst r = germ(baseHom C.f r)` (definitional), the `hA` of `ZGenericSections`.
* `frrZ_H0Generic`: `K ⊗_{O_K} H⁰(X, O(D)) ≃ₗ[K] K·L(φ_D)`.
* `frrZ_mem_generic_iff`: for `f ≠ 0`, `f ∈ K·L(φ_D) ↔ ∀ q horizontal ((C.f q).asIdeal = ⊥), 0 ≤ D q + ord_q f`.
  (→) `b f ∈ L(φ_D)`, `ord_q b = 0` at horizontal `q`; (←) clear the vertical poles: every vertical `q`
  has `b ∈ (C.f q).asIdeal \ 0` with `ord_q b ≥ 1` (`actualRRConstOrd_pos`), constants are effective, and
  `frrZ_clear_vertical` gives one `b` with `D + div(b f) ≥ 0`; then `frrZ_mem_L_iff`.
* **`faltingsZetaH0_eq_finrank_generic`**: `faltingsZetaH0 D = finrank_K (K·L(φ_D))`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.CanonicalCartier ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Deligne.FRR
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `O_K` acting on `K(X)` by FRR's constants. -/
abbrev frrZConstAlgebra : Algebra (𝓞 K) C.X.functionField := (RR.actualRRConst C).toAlgebra

attribute [local instance] frrZConstAlgebra

/-- `K = Frac O_K` acting on `K(X)` (the constants are injective). -/
abbrev frrZConstAlgebraK : Algebra K C.X.functionField :=
  (IsFractionRing.lift (RR.actualRRConst_injective C) : K →+* C.X.functionField).toAlgebra

attribute [local instance] frrZConstAlgebraK

instance frrZConst_tower : IsScalarTower (𝓞 K) K C.X.functionField :=
  IsScalarTower.of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap (RR.actualRRConst_injective C) r).symm

/-- `hA`: the constant `r` is the generic germ of `baseHom C.f r` (both are `germ ∘ C.f.appTop ∘ ΓSpecIso⁻¹`). -/
theorem frrZ_const_eq_germ (r : 𝓞 K) :
    algebraMap (𝓞 K) C.X.functionField r = frrZGerm ⊤ trivial (baseHom C.f r) := rfl

/-- The FRR cover data of `O(D)` (as in `frrZ_divisorSheaf_H0Equiv`). -/
abbrev frrZRepD (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :=
  frrCanonicalRep_divisorSheaf C (frrZ_cover_generic hxV) (frrZ_cover_top hxV) hregular hdim
    (includeFinite (RR.Prime C) (InfinitePlace K) d) B

/-- **`K ⊗_{O_K} H⁰(X, O(D)) ≃ₗ[K] K·L(φ_D)`.** -/
def frrZ_H0Generic (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    K ⊗[𝓞 K] FaltingsZetaH0Lattice C hregular hdim d ≃ₗ[K]
      Submodule.span K (frrZRatSubmodule (frrZ_cover_generic hxV) (baseHom C.f) (frrZ_const_eq_germ C)
        (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) :
          Set C.X.functionField) :=
  frrZGenericH0Equiv (frrZ_cover_generic hxV) (frrZRepD C hregular hdim d hxV B).choose_spec.1 (baseHom C.f)
    (frrZ_const_eq_germ C) K (frrZRepD C hregular hdim d hxV B).choose_spec.2.some (genericPoint C.X)

/-- **`h⁰(D) = finrank_K (K·L(φ_D))`** (FRR's exact `faltingsZetaH0`). -/
theorem faltingsZetaH0_eq_finrank_generic (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    faltingsZetaH0 C hregular hdim d = Module.finrank K
      (Submodule.span K (frrZRatSubmodule (frrZ_cover_generic hxV) (baseHom C.f) (frrZ_const_eq_germ C)
        (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) :
          Set C.X.functionField)) :=
  (frrZ_H0Generic C hregular hdim d hxV B).finrank_eq

/-- The nonzero constants, a submonoid of `K(X)ˣ`. -/
def frrZConstMonoid : Submonoid C.X.functionFieldˣ where
  carrier := {u | ∃ (b : 𝓞 K) (hb : b ≠ 0), u = RR.actualRRConstUnit C b hb}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, (RR.actualRRConstUnit_mul C a b ha hb).symm⟩
  one_mem' := ⟨1, one_ne_zero, Units.ext (by simp [RR.actualRRConstUnit])⟩

theorem frrZConst_effective (t : C.X.functionFieldˣ) (ht : t ∈ frrZConstMonoid C) :
    0 ≤ RR.actualRRFiniteOrdDivisor C hregular t := by
  obtain ⟨b, hb, rfl⟩ := ht
  intro q
  simp only [Finsupp.coe_zero, Pi.zero_apply, RR.actualRRFiniteOrdDivisor_apply]
  exact frrZ_ordAt_nonneg_of_stalk C hregular q _ _ (RR.actualRRConst_eq_algebraMap C q.1 b)

theorem frrZConst_vertical_zero (q : RR.Prime C) (hq : ¬ (C.f q.1).asIdeal = ⊥) :
    ∃ t ∈ frrZConstMonoid C, 1 ≤ RR.actualRRFiniteOrdDivisor C hregular t q := by
  obtain ⟨b, hbq, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  exact ⟨_, ⟨b, hb, rfl⟩, by
    rw [RR.actualRRFiniteOrdDivisor_apply]; exact RR.actualRRConstOrd_pos C hregular q b hb hbq⟩

include hdim in
/-- **(iii) on `X_K`**: `f ∈ K·L(φ_D) ↔ D + div f ≥ 0 at every horizontal prime` (`f ≠ 0`). -/
theorem frrZ_mem_generic_iff (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (f : C.X.functionFieldˣ) :
    (f : C.X.functionField) ∈ Submodule.span K (frrZRatSubmodule (frrZ_cover_generic hxV) (baseHom C.f)
        (frrZ_const_eq_germ C)
        (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) :
          Set C.X.functionField) ↔
      ∀ q : RR.Prime C, (C.f q.1).asIdeal = ⊥ → 0 ≤ d q + RR.actualRRFiniteOrdDivisor C hregular f q := by
  have hsmul : ∀ (b : 𝓞 K) (hb : b ≠ 0),
      b • (f : C.X.functionField) = ((RR.actualRRConstUnit C b hb * f : C.X.functionFieldˣ) : C.X.functionField) :=
    fun b hb => by rw [Algebra.smul_def, Units.val_mul]; rfl
  rw [frrZ_mem_span_iff]
  constructor
  · rintro ⟨b, hb, hbf⟩ q hq
    rw [hsmul b hb, mem_frrZRatSubmodule, frrZ_mem_L_iff C hregular hdim d hxV B] at hbf
    have h := hbf q
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
      RR.actualRRFiniteOrdDivisor_mul] at h
    rw [RR.actualRRFiniteOrdDivisor_const_horizontal C hregular b hb q hq, zero_add] at h
    exact h
  · intro hhor
    obtain ⟨t, ⟨b, hb, rfl⟩, ht⟩ := frrZ_clear_vertical (RR.actualRRFiniteOrdDivisor C hregular)
      (RR.actualRRFiniteOrdDivisor_mul C hregular) (RR.actualRRFiniteOrdDivisor_one C hregular)
      (frrZConstMonoid C) (frrZConst_effective C hregular) (fun q => (C.f q.1).asIdeal = ⊥)
      (frrZConst_vertical_zero C hregular) (d + RR.actualRRFiniteOrdDivisor C hregular f)
      (fun q hq => by simpa only [Finsupp.coe_add, Pi.add_apply] using hhor q hq)
    refine ⟨b, hb, ?_⟩
    rw [hsmul b hb, mem_frrZRatSubmodule, frrZ_mem_L_iff C hregular hdim d hxV B,
      RR.actualRRFiniteOrdDivisor_mul, add_comm (RR.actualRRFiniteOrdDivisor C hregular _), ← add_assoc]
    exact ht

end ArithCoh.Faltings.Zeta
