module

public import RequestProject.Mumford.OriginalHeightOneFractionNativeActionCore

/-! The checked original field map, packaged for the native height-one action.
Verification status is recorded by source-bound receipts. The target algebra
is explicit and local; no competing algebra-instance equality is asserted. -/
@[expose] public section
noncomputable section
open NumberField
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalNativeFieldAlgebraPrime : v.asIdeal.IsPrime := v.isPrime

local notation "Rv" => Localization.AtPrime v.asIdeal
local notation "Fv" => FractionRing (Localization.AtPrime v.asIdeal)

local instance originalNativeFieldSourceAlgebra : Algebra Rv Fv :=
  originalHeightOneNativeFractionAlgebra v

/-- The exact target coefficient action, without using an ambient R_v action. -/
noncomputable def originalHeightOneNumberFieldAlgebra : Algebra Rv K :=
  (originalHeightOneToNumberField v).toAlgebra

attribute [local instance] originalHeightOneNumberFieldAlgebra

/-- Its coefficient ring homomorphism is the previously checked canonical map. -/
theorem originalHeightOneNumberFieldAlgebra_map :
    algebraMap Rv K = originalHeightOneToNumberField v := rfl

/-- The target action still extends the original O_K coefficient action. -/
theorem originalHeightOneNumberFieldAlgebra_base (r : 𝓞 K) :
    algebraMap Rv K (algebraMap (𝓞 K) Rv r) = algebraMap (𝓞 K) K r :=
  originalHeightOneToNumberField_base v r

/-- The arithmetic/local/number-field tower is derived from that normalization. -/
theorem originalHeightOneNumberFieldAlgebra_tower :
    IsScalarTower (𝓞 K) Rv K :=
  IsScalarTower.of_algebraMap_eq
    (fun r => (originalHeightOneToNumberField_base v r).symm)

/-- Explicit scalar action for the chosen target algebra. -/
theorem originalHeightOneNumberFieldAlgebra_smul (r : Rv) (x : K) :
    @SMul.smul Rv K (originalHeightOneNumberFieldAlgebra v).toSMul r x =
      originalHeightOneToNumberField v r * x := rfl

/-- Repackage the same original field map using its checked native coefficient
compatibility. No new field equivalence or scalar normalization is chosen. -/
noncomputable def originalHeightOneNativeFieldAlgEquiv : Fv ≃ₐ[Rv] K :=
  AlgEquiv.ofRingEquiv
    (f := (originalHeightOneFractionEquiv v).toRingEquiv)
    (originalHeightOneFractionEquiv_native_apply v)

/-- The underlying ring equivalence is literally unchanged. -/
theorem originalHeightOneNativeFieldAlgEquiv_toRingEquiv :
    (originalHeightOneNativeFieldAlgEquiv v).toRingEquiv =
      (originalHeightOneFractionEquiv v).toRingEquiv := rfl

/-- Pointwise access to the unchanged original over-O_K field map. -/
@[simp] theorem originalHeightOneNativeFieldAlgEquiv_apply (x : Fv) :
    originalHeightOneNativeFieldAlgEquiv v x =
      originalHeightOneFractionEquiv v x := rfl

/-- Exact normalization on native local coefficients. -/
theorem originalHeightOneNativeFieldAlgEquiv_coeff (r : Rv) :
    originalHeightOneNativeFieldAlgEquiv v (algebraMap Rv Fv r) =
      originalHeightOneToNumberField v r :=
  originalHeightOneFractionEquiv_native_apply v r

/-- The original arithmetic normalization is retained by the packaged map. -/
theorem originalHeightOneNativeFieldAlgEquiv_base (r : 𝓞 K) :
    originalHeightOneNativeFieldAlgEquiv v (algebraMap (𝓞 K) Fv r) =
      algebraMap (𝓞 K) K r :=
  originalHeightOneFractionEquiv_base v r

end ArithCoh.Mumford.OriginalS6Divisor
