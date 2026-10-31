import RequestProject.Deligne.FRR.LocalLengthCard
import RequestProject.Deligne.Noether.LengthResidue
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # Stalk lengths are local lengths (FRR row A05, finite part)

FRR's local term uses `ℓ_{𝒪_{X,x}}(𝒪_{X,x}/(I_x ⊔ J_x))`, where `I_x`, `J_x` are the images of chart
ideals of an affine `U = Spec R ∋ x` under the germ map (`actualRRPrimeIdealAt`). Since
`𝒪_{X,x}` is a localization of `R` at `x` (`IsAffineOpen.isLocalization_stalk`) and
`I_x ⊔ J_x = (I ⊔ J)·𝒪_{X,x}` (`Ideal.map_sup`):

* **`length_quotient_map_eq_localLength`**: for any `IsLocalization.AtPrime A m`,
  `ℓ_A(A / K A) = ℓ_{R_m}((R/K)_m)`.

Together with `log_card_eq_sum_localLength` (with `N = R/(I ⊔ J)`) this identifies FRR's local
intersection sum over a chart with `log #(R/(I ⊔ J))`, once `log #κ(x) = log #(R/m_x)`.
-/

open Module

namespace ArithCoh.Deligne.FRR

variable {R : Type*} [CommRing R]

/-- **Stalk lengths are local lengths.** For any localization `A` of `R` at a prime `m` (e.g. the
stalk `𝒪_{X,x}` of a chart `Spec R`) and an ideal `K` of `R`:
`ℓ_A(A / K A) = ℓ_{R_m}((R/K)_m)`. -/
theorem length_quotient_map_eq_localLength (m : Ideal R) [m.IsPrime] (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization.AtPrime A m] (K : Ideal R) :
    Module.length A (A ⧸ K.map (algebraMap R A)) = localLength m (R ⧸ K) := by
  let p := m.primeCompl
  let B := Localization.AtPrime m
  let f : R →ₗ[R] A := Algebra.linearMap R A
  have hK : K.localized' A p f = K.map (algebraMap R A) := by
    rw [Submodule.localized'_eq_span]; rfl
  let e₀ : (A ⧸ K.localized' A p f) ≃ₗ[R] LocalizedModule p (R ⧸ K) :=
    IsLocalizedModule.linearEquiv p (K.toLocalizedQuotient' A p f) (LocalizedModule.mkLinearMap p _)
  let σ : B ≃ₐ[R] A := IsLocalization.algEquiv p B A
  letI : Algebra B A := σ.toRingHom.toAlgebra
  letI : Module B (A ⧸ K.localized' A p f) :=
    Module.compHom (A ⧸ K.localized' A p f) (algebraMap B A)
  haveI : IsScalarTower B A (A ⧸ K.localized' A p f) :=
    ⟨fun b a x => by
      show (algebraMap B A b * a) • x = algebraMap B A b • (a • x)
      rw [mul_smul]⟩
  haveI : IsScalarTower R B (A ⧸ K.localized' A p f) :=
    ⟨fun r b x => by
      show algebraMap B A (r • b) • x = r • (algebraMap B A b • x)
      have : algebraMap B A (r • b) = r • algebraMap B A b := σ.toAlgHom.toLinearMap.map_smul r b
      rw [this, smul_assoc]⟩
  have h1 := ArithCoh.Deligne.Noether.length_restrictScalars_of_surjective (R := B) (S := A)
    (A ⧸ K.localized' A p f) σ.surjective
  have e : (A ⧸ K.localized' A p f) ≃ₗ[B] LocalizedModule p (R ⧸ K) :=
    e₀.extendScalarsOfIsLocalization p B
  rw [localLength, ← e.length_eq, h1, hK]

end ArithCoh.Deligne.FRR
