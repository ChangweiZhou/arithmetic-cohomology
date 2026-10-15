module

public import RequestProject.Mumford.OriginalHeightOneFractionFieldCore

/-! Compatibility of the original number-field identification with the native
height-one localization action. Verification status is recorded by source-bound receipts.
No equality between competing algebra instances or global descent is asserted. -/
@[expose] public section
noncomputable section
open NumberField
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalNativeActionPrime : v.asIdeal.IsPrime := v.isPrime

local notation "Rv" => Localization.AtPrime v.asIdeal
local notation "Fv" => FractionRing (Localization.AtPrime v.asIdeal)
local notation "F0" => FractionRing (𝓞 K)

/-- Pin exactly the native algebra used by the accepted local S6 receiver. -/
local instance originalHeightOneNativeFractionAlgebra : Algebra Rv Fv :=
  OreLocalization.instAlgebra

/-- The canonical target coefficient map, through the fraction field of O_K.
This does not use or identify any ambient R_v-algebra instance on K. -/
noncomputable def originalHeightOneToNumberField : Rv →+* K :=
  (FractionRing.algEquiv (𝓞 K) K).toRingEquiv.toRingHom.comp
    (algebraMap Rv F0)

/-- The native R_v-to-F_v map extends the fixed original O_K coefficient map. -/
theorem originalHeightOneNativeFractionMap_base (r : 𝓞 K) :
    algebraMap Rv Fv (algebraMap (𝓞 K) Rv r) =
      algebraMap (𝓞 K) Fv r := rfl

/-- The target coefficient map has the same exact O_K normalization. -/
theorem originalHeightOneToNumberField_base (r : 𝓞 K) :
    originalHeightOneToNumberField v (algebraMap (𝓞 K) Rv r) =
      algebraMap (𝓞 K) K r := by
  change (FractionRing.algEquiv (𝓞 K) K)
    (algebraMap Rv F0 (algebraMap (𝓞 K) Rv r)) = _
  rw [← IsScalarTower.algebraMap_apply (𝓞 K) Rv F0]
  exact (FractionRing.algEquiv (𝓞 K) K).commutes r

/-- Equality of the actual coefficient ring maps on R_v, obtained from
localization uniqueness and their common O_K normalization. -/
theorem originalHeightOneFractionEquiv_native_map :
    (originalHeightOneFractionEquiv v).toRingEquiv.toRingHom.comp
        (algebraMap Rv Fv) =
      originalHeightOneToNumberField v := by
  apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
  apply RingHom.ext
  intro r
  change originalHeightOneFractionEquiv v
      (algebraMap Rv Fv (algebraMap (𝓞 K) Rv r)) =
    originalHeightOneToNumberField v (algebraMap (𝓞 K) Rv r)
  rw [originalHeightOneNativeFractionMap_base,
    originalHeightOneFractionEquiv_base, originalHeightOneToNumberField_base]

/-- Pointwise form of the native coefficient-map compatibility. -/
theorem originalHeightOneFractionEquiv_native_apply (r : Rv) :
    originalHeightOneFractionEquiv v (algebraMap Rv Fv r) =
      originalHeightOneToNumberField v r :=
  RingHom.congr_fun (originalHeightOneFractionEquiv_native_map v) r

/-- The original field equivalence preserves the native R_v action, with
target action expressed through the explicit canonical coefficient map.
The source SMul argument is explicit to avoid re-synthesizing a competing action. -/
theorem originalHeightOneFractionEquiv_native_smul (r : Rv) (x : Fv) :
    originalHeightOneFractionEquiv v
        (@SMul.smul Rv Fv (originalHeightOneNativeFractionAlgebra v).toSMul r x) =
      originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x := by
  calc
    originalHeightOneFractionEquiv v
        (@SMul.smul Rv Fv (originalHeightOneNativeFractionAlgebra v).toSMul r x) =
      originalHeightOneFractionEquiv v (algebraMap Rv Fv r * x) :=
        congrArg (originalHeightOneFractionEquiv v)
          ((originalHeightOneNativeFractionAlgebra v).smul_def' r x)
    _ = originalHeightOneFractionEquiv v (algebraMap Rv Fv r) *
        originalHeightOneFractionEquiv v x :=
      (originalHeightOneFractionEquiv v).map_mul _ _
    _ = originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x :=
      congrArg (fun y : K => y * originalHeightOneFractionEquiv v x)
        (originalHeightOneFractionEquiv_native_apply v r)

end ArithCoh.Mumford.OriginalS6Divisor
