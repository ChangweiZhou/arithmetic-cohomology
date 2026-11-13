import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalDescent
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNormalizedLocalizationAgreement
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# TRUE original fixed-principal sheaf equalizer, with normalized Γ restriction

Iteration 82 proves that ANY original quotient principal D_S(s) is
the SAME orbit-norm open D_S(s²), that its preimage in B_U=U×U
is the ORIGINAL scheme principal open D_A(s), and that the
fixed subalgebra T=Γ(D_A(s),O)^(τ|D_A(s)) is a localization of
S=Γ(B_U,O)^τ away from s (not merely away from s²).

We now use the actual IsLocalization structure to construct its
canonical ALGEBRA EQUIVALENCE
    S[1/s] ≃ₐ[S] Γ(D_A(s),O)^τ.
The resulting normalized ring hom into Γ(D_A(s),O) has image
EXACTLY the actual invariant regular functions, not a
surrogate quadratic-polynomial ring.

Its restriction to EVERY invariant coefficient b∈S is proved to
be the literal original sheaf restriction O.ι.appTop(b).
The map is unique among ALL ring homomorphisms from S[1/s] into
the original sheaf ring agreeing on these coefficients.

This is a genuine local Γ-sheaf equalizer for EVERY fixed principal
open of the actual original quotient chart. It is not yet the global
coequalizer of sheaves for arbitrary opens across different original
affine curve U,V, and does not by itself prove the full nonaffine
scheme quotient or symmetric Cartier descent.

Uncompiled source U: no Lean/Lake/CI/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))

/-- The canonical actual fixed-Γ-sheaf isomorphism over EVERY
original quotient principal D(s), using its genuine geometric
original D_A(s)=D_A(s²) source and the already constructed
restricted original scheme swap. -/
noncomputable def complexFibreOriginalSymmetricFixedPrincipalSheafEquiv :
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
    Localization.Away s ≃ₐ[S] T := by
  dsimp only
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
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
        C σ U (s : A))).toRingHom.toAlgebra
  letI : IsLocalization.Away s T :=
    complexFibreOriginalSymmetricFixedPrincipal_localization C σ U s
  exact IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) T

/-- The canonical morphism from the TRUE quotient principal section
ring into the FULL original regular sections, via its exact original
fixed subalgebra and the actual restricted original sheaf involution. -/
noncomputable def complexFibreOriginalSymmetricFixedPrincipalSheafRingMap :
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
    Localization.Away s →+* L := by
  dsimp only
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
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
        C σ U (s : A))).toRingHom.toAlgebra
  exact (Subalgebra.val T).toRingHom.comp
    (complexFibreOriginalSymmetricFixedPrincipalSheafEquiv
      C σ U s).toRingHom

/-- Every genuine quotient-invariant ORIGINAL coefficient b is
restricted to the actual scheme D_A(s) by EXACTLY the previous
original structure sheaf restriction O.ι.appTop. Neither
equivariance nor coefficient normalization is postulated. -/
theorem complexFibreOriginalSymmetricFixedPrincipalSheafRingMap_onInvariant
    (b : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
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
        (fun x => complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
          C σ U (s : A) x)).toRingHom.toAlgebra
    complexFibreOriginalSymmetricFixedPrincipalSheafRingMap C σ U s
      (algebraMap S (Localization.Away s) b) =
    O.ι.appTop.hom (b : A) := by
  dsimp only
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
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
        C σ U (s : A))).toRingHom.toAlgebra
  have h := (complexFibreOriginalSymmetricFixedPrincipalSheafEquiv
    C σ U s).commutes b
  change
    ((complexFibreOriginalSymmetricFixedPrincipalSheafEquiv C σ U s)
      (algebraMap S (Localization.Away s) b) : L) =
        O.ι.appTop.hom (b : A)
  rw [h]
  rfl

/-- Local Γ-sheaf uniqueness: the true original principal
ring map from the fixed quotient cannot be renormalized.
Any two ring homomorphisms out of S[1/s] that agree with
the original structure sheaf on all S coefficients coincide.
This is the PINNED localization homomorphism extensionality
on the ACTUAL invariant denominator s. -/
theorem complexFibreOriginalSymmetricFixedPrincipalRingMap_unique
    (O : (complexFibreOriginalSymmetricOrderedChart C σ U).Opens)
    (L : Type*) [CommRing L]
    (φ ψ : Localization.Away s →+* L)
    (hφ : ∀ b : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U),
      φ (algebraMap _ (Localization.Away s) b) = ψ (algebraMap _ (Localization.Away s) b)) :
    φ = ψ := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro b
  exact hφ b

end ArithCoh.Archimedean
