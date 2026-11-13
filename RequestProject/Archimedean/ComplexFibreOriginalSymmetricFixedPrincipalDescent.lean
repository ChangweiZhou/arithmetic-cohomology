import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricOriginalFixedLocalization
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNormalizedLocalizationAgreement
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Original symmetric quotient: EVERY fixed principal open comes from orbit norms

The previous original quotient/sheaf comparison works on real orbit-norm
opens D(a τ(a)), with its original restricted swap, actual sheaf
localization, and agreement of the genuine q_U geometric ring map with
the invariant localized section map.

To extend to an arbitrary fixed principal open D(s) of
  Q_U = Spec(Γ(B_U,O)^τ_U)
where B_U=U×_ℂU is the actual original affine ordered-pair curve chart,
choose the ORIGINAL section a=(s:A_U), with τ(a)=a. Its genuine
orbit norm is s², and D(s²)=D(s), including arbitrary nonclosed scheme
points and nilpotents.

This gives the SAME original source and target Zariski opens,
the SAME CARTESIAN restricted scheme-quotient square, and an
actual fixed-ring sheaf localization at s (not merely at s²).
The last step uses the explicit denominator-clearing proof that
localization away from s² is also localization away from s.

This is a concrete original-scheme principal-open descent producer.
Global arbitrary-open sheafification and compatibility across different
original U,V affine quotient charts remain separate geometric gates.
Source-only U, no Lean/Lake/CI/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- Pure denominator-clearing lemma, used ONLY to move the actual original
fixed-ring localization from the previously constructed genuine orbit
norm s² to the requested arbitrary original fixed coefficient s.

No domain, reducedness or invertibility-of-two assumptions. -/
theorem originalLocalizationAway_of_square
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (s : R) [IsLocalization.Away (s ^ 2) T] :
    IsLocalization.Away s T := by
  have hSq : IsUnit (algebraMap R T (s ^ 2)) :=
    IsLocalization.Away.algebraMap_isUnit (s ^ 2)
  have hdvd : s ∣ s ^ 2 := ⟨s, by ring⟩
  have hUnit : IsUnit (algebraMap R T s) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R T) hdvd) hSq
  apply IsLocalization.Away.mk s hUnit
  · intro t
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (s ^ 2) t
    refine ⟨2 * n, a, ?_⟩
    simpa only [map_pow, pow_mul] using ha
  · intro a b hab
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (s ^ 2) hab
    refine ⟨2 * n, ?_⟩
    simpa only [pow_mul] using hn

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- For EVERY genuine original fixed regular section s of B_U, the
actual orbit norm of the SAME section is precisely s² inside the
real involution-fixed coordinate SUBALGEBRA S_U. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_norm_square
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricChartOrbitNorm C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) =
      s ^ 2 := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  apply Subtype.ext
  change (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) *
    τ (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) =
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) ^ 2
  rw [s.property]
  ring

/-- The TRUE original affine symmetric quotient Q_U has no missing
principal opens outside the existing orbit-norm atlas: every
D_{S_U}(s) is LITERALLY the existing norm-open D(n) with a=(s:A_U).
This is equality of SCHEME ZARISKI opens. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_quotientNormOpen
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) =
    PrimeSpectrum.basicOpen s := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  change PrimeSpectrum.basicOpen
    (complexFibreOriginalSymmetricChartOrbitNorm C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)) =
    PrimeSpectrum.basicOpen s
  rw [complexFibreOriginalSymmetricFixedPrincipal_norm_square C σ U s]
  exact PrimeSpectrum.basicOpen_pow s 2 (by norm_num)

/-- The source of that very same quotient norm-open is the ORIGINAL
principal open D_B(s), not merely D_B(s²): equality follows from
the actual original Γ(B_U) fixed section and nilpotent-safe
basic-open power identity. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_sourceNormOpen
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) =
      (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  change B.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
          complexFibreOriginalSymmetricOrderedChartRing C σ U) =
      B.basicOpen
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  rw [complexFibreOriginalSymmetricFixedPrincipal_norm_square C σ U s]
  exact B.basicOpen_pow
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    (by norm_num : 0 < (2 : ℕ))

/-- The REAL original scheme quotient q_U pulls back EVERY invariant
principal target open to the corresponding source open, with no
independently supplied saturation. The proof reduces to the SAME
constructed original orbit-norm cartesian comparison. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_preimage
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricPairQuotientChart C σ U) ⁻¹ᵁ
      PrimeSpectrum.basicOpen s =
      (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  have h := complexFibreOriginalSymmetricQuotientNormBasicOpen_preimage
    C σ U (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  rw [complexFibreOriginalSymmetricFixedPrincipal_quotientNormOpen C σ U s,
      complexFibreOriginalSymmetricFixedPrincipal_sourceNormOpen C σ U s] at h
  exact h

/-- A TRUE Cartesian square of original SCHEMES for every invariant
principal-open denominator s, including nonclosed points:
 D_B(s)→D_Q(s) is the actual base change of q_U. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_isPullback
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsPullback
      (originalSchemePullbackOpenMap
        (complexFibreOriginalSymmetricPairQuotientChart C σ U)
        (PrimeSpectrum.basicOpen s)
        ((complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
          (s : complexFibreOriginalSymmetricOrderedChartRing C σ U))
        (complexFibreOriginalSymmetricFixedPrincipal_preimage C σ U s))
      ((complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)).ι
      (PrimeSpectrum.basicOpen s).ι
      (complexFibreOriginalSymmetricPairQuotientChart C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalSchemePullbackOpenMap_isPullback _ _ _
    (complexFibreOriginalSymmetricFixedPrincipal_preimage C σ U s)

/-- The SAME original sheaf localization result previously proved for
the genuine norm-open now yields a localization at every fixed
regular denominator s. The original restricted involution and the
TRUE sheaf coefficient rings, not artificial polynomial variables,
are retained on both sides.

This theorem does not yet glue these local isomorphisms over every
arbitrary open of Q or across two different original affine U,V. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_localization
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    let X := complexFibreOriginalSymmetricOrderedChart C σ U
    let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let L := Γ(O.toScheme, ⊤)
    letI : Algebra ℂ A :=
      complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI : Algebra ℂ L :=
      complexFibreOriginalSymmetricNormOpenAlgebra C σ U (s : A)
    letI : Algebra A L := O.ι.appTop.hom.toAlgebra
    letI : IsScalarTower ℂ A L :=
      complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U (s : A)
    let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
    let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U (s : A)
    let S := originalInvolutiveFixedSubalgebra τA
    let T := originalInvolutiveFixedSubalgebra τL
    letI : Algebra S T :=
      (originalInvolutiveFixedAlgebraMap τA τL
        (fun b => complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
          C σ U (s : A) b)).toRingHom.toAlgebra
    IsLocalization.Away s T := by
  dsimp only
  let X := complexFibreOriginalSymmetricOrderedChart C σ U
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let L := Γ(O.toScheme, ⊤)
  letI : Algebra ℂ A :=
    complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ L :=
    complexFibreOriginalSymmetricNormOpenAlgebra C σ U (s : A)
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ A L :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U (s : A)
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U (s : A)
  let S := originalInvolutiveFixedSubalgebra τA
  let T := originalInvolutiveFixedSubalgebra τL
  let hcompat : ∀ b : A, τL (algebraMap A L b) =
      algebraMap A L (τA b) :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ U (s : A)
  letI : Algebra S T :=
    (originalInvolutiveFixedAlgebraMap τA τL hcompat).toRingHom.toAlgebra
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U (s : A)
  letI : IsLocalization.Away (n : A) L :=
    complexFibreOriginalSymmetricNormOpen_actualIsLocalization C σ U (s : A)
  letI : IsLocalization.Away n T :=
    originalInvolutiveFixedLocalization_isLocalization
      τA τL hcompat (n : A) n.property
  have hn : n = s ^ 2 :=
    complexFibreOriginalSymmetricFixedPrincipal_norm_square C σ U s
  letI : IsLocalization.Away (s ^ 2) T := by
    simpa only [hn] using (inferInstance : IsLocalization.Away n T)
  exact originalLocalizationAway_of_square s

end ArithCoh.Archimedean
