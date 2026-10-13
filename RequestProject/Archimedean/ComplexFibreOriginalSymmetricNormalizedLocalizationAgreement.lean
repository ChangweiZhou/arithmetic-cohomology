import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNormalizedRingMap
import Mathlib.RingTheory.Localization.Basic

/-!
# The geometric original quotient restriction IS the fixed-sheaf localization map

In the original Faltings affine curve chart B_U=U×_C U, let
A_U=Γ(B_U,O), τ its actual swap, S=A_U^τ and n=aτ(a)∈S.
Set O=D_{B_U}(n) and L=Γ(O.toScheme,O_O). The previous
iterations constructed two maps with the SAME source and target:

  geometric g_Γ : S[1/n] → L
  fixed    e_Γ : S[1/n] → L^τ|O ↪ L.

The geometric map is the literal q_U restricted to O, expressed
through Mathlib's canonical Spec localization of its target
basic open. The fixed map is the canonical S-algebra equivalence
from the ACTUAL original sheaf restriction and the restricted
original scheme involution.

Iteration 33 proves their exact equality on ORIGINAL invariant
coefficients S, with no synthetic polynomial coordinates. The
pinned IsLocalization.ringHom_ext now upgrades that coefficient
equality to equality of the WHOLE localized ring maps.

This closes the actual ring-map NORMALIZATION leaf S2b-C4:
not only do both maps have the correct domain/codomain, they are
the same morphism of regular-section rings. The global quotient
still requires gluing across the different original U,V charts,
and the diagonal ramification/universal double divisor descent.

Source-level Lean candidate U, uncompiled; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (a : complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- The canonical map of the TRUE original fixed sheaf
localization into the full original regular-section ring:
an S-algebra equivalence to the localized fixed SUBALGEBRA,
followed by its actual inclusion into L=Γ(D(n),O).

This retains the exact true original O.ι.appTop action
and the locally restricted actual swap. -/
noncomputable def complexFibreOriginalSymmetricNormAwayFixedSheafRingMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    Localization.Away n →+*
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) := by
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let L := Γ(O.toScheme, ⊤)
  letI : Algebra ℂ A :=
    complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ L :=
    complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ A L :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U a
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a
  let S := originalInvolutiveFixedSubalgebra τA
  let T := originalInvolutiveFixedSubalgebra τL
  let hcompat : ∀ b : A,
      τL (algebraMap A L b) = algebraMap A L (τA b) :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ U a
  letI : Algebra S T :=
    (originalInvolutiveFixedAlgebraMap τA τL hcompat).toRingHom.toAlgebra
  exact (Subalgebra.val T).toRingHom.comp
    (complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv
      C σ U a).toRingHom

/-- On EVERY genuine invariant coefficient s∈S, the
actual fixed-sheaf localization map agrees with the
literal original section restriction O.ι.appTop. -/
theorem complexFibreOriginalSymmetricNormAwayFixedSheafRingMap_onInvariant
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    complexFibreOriginalSymmetricNormAwayFixedSheafRingMap C σ U a
      (algebraMap S (Localization.Away n) s) =
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι.appTop.hom
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let L := Γ(O.toScheme, ⊤)
  letI : Algebra ℂ A :=
    complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ L :=
    complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ A L :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U a
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a
  let S := originalInvolutiveFixedSubalgebra τA
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  let T := originalInvolutiveFixedSubalgebra τL
  let hcompat : ∀ b : A,
      τL (algebraMap A L b) = algebraMap A L (τA b) :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ U a
  letI : Algebra S T :=
    (originalInvolutiveFixedAlgebraMap τA τL hcompat).toRingHom.toAlgebra
  have h := (complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv
    C σ U a).commutes s
  change ((complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv
        C σ U a) (algebraMap S (Localization.Away n) s) : L) =
    O.ι.appTop.hom (s : A)
  rw [h]
  rfl

/-- The ACTUAL geometric q_U-induced localization ring map
and the genuine original sheaf fixed-algebra localization
are equal ON ALL ELEMENTS of S[1/n], not only S/1.

This is pinned IsLocalization.ringHom_ext applied to
the ORIGINAL fixed denominator, using both exact
invariant coefficient normalization theorems. -/
theorem complexFibreOriginalSymmetricNormAwayRingMaps_agree :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricNormAwayActualRingMap C σ U a =
      complexFibreOriginalSymmetricNormAwayFixedSheafRingMap C σ U a := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  apply IsLocalization.ringHom_ext (Submonoid.powers n)
  apply RingHom.ext
  intro s
  exact
    (complexFibreOriginalSymmetricNormAwayActualRingMap_onInvariant
      C σ U a s).trans
      (complexFibreOriginalSymmetricNormAwayFixedSheafRingMap_onInvariant
        C σ U a s).symm

end ArithCoh.Archimedean
