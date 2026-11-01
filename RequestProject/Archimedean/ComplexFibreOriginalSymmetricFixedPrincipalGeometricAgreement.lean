import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalSheafEquiv
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNormalizedLocalizationAgreement
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Original quotient sheaf: geometric map = actual fixed sheaf map on D(s)

Previous original quotient geometry constructs:
* B_U=U×_ℂU and its REAL swap τ_U;
* Q_U=Spec S, S=Γ(B_U,O)^τ;
* the genuine original q_U:B_U→Q_U;
* for norm n=aτ(a), the normalized geometric map
    S[1/n]→Γ(D_B(n),O), obtained from q_U's ACTUAL restriction;
* the independent original fixed-sheaf map into
    Γ(D_B(n),O)^τ⊆Γ(D_B(n),O);
* equality of those ring maps on ALL S[1/n].

Iterations 82–83 extended the fixed-sheaf side to EVERY
principal target open D_S(s) using a=s, for which n=s².
The corresponding source and target principal schemes satisfy
D(s²)=D(s), but the geometric and fixed sheaf maps now have
DIFFERENT localization carriers S[1/s²] and S[1/s].

This module constructs the CANONICAL S-algebra equivalence
S[1/s]≃ₐ[S]S[1/s²] from the original localization universal
properties, including nilpotents. Precomposing the EXISTING
actual geometric q_U norm-localization ring map with that
equivalence yields a genuine geometric map
    S[1/s]→Γ(D_B(s),O).

We prove this map agrees on ALL coefficients with the fixed
sheaf localization of iteration 83, hence agrees as a WHOLE
ring homomorphism by the pinned localization extensionality.
No second quotient, selected normalization scalar or arbitrary
section-algebra model is introduced.

This closes the LOCAL fixed-principal geometric Γ comparison.
Naturality for all inclusions and arbitrary intersections across
different original affine quotient U,V, followed by sheaf gluing,
remain the first mathematical leaf for the full nonaffine quotient.

Uncompiled source U; no Lean/Lake/CI/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- Localizing at a fixed element s and at its square s² gives
canonically the same S-algebra, including rings with nilpotents.

The equivalence is obtained from the ACTUAL
`IsLocalization.Away` universal properties, not from
a localization cancellation axiom. -/
noncomputable def originalFixedSquareLocalizationEquiv
    {S : Type*} [CommRing S] (s : S) :
    Localization.Away s ≃ₐ[S] Localization.Away (s ^ 2) := by
  letI : IsLocalization.Away s (Localization.Away (s ^ 2)) :=
    originalLocalizationAway_of_square s
  exact IsLocalization.algEquiv (Submonoid.powers s)
    (Localization.Away s) (Localization.Away (s ^ 2))

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))

/-- Canonical equivalence from the true principal S[1/s] to
the previously normalized original quotient norm-localization
S[1/n], n=Nτ(s)=s², using the SAME original fixed-ring S.
This keeps both sides on the actual original affine-pair carrier. -/
noncomputable def complexFibreOriginalSymmetricFixedPrincipalSquareEquiv :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm
      C σ U (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    Localization.Away s ≃ₐ[S] Localization.Away n := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  have hn : n = s ^ 2 :=
    complexFibreOriginalSymmetricFixedPrincipal_norm_square C σ U s
  letI : IsLocalization.Away s (Localization.Away n) := by
    rw [hn]
    exact originalLocalizationAway_of_square s
  exact IsLocalization.algEquiv (Submonoid.powers s)
    (Localization.Away s) (Localization.Away n)

/-- Actual geometric q_U-induced map of original regular functions
on EVERY fixed principal D_S(s), not only orbit norms.

It is the PREVIOUSLY constructed normalized geometric
quotient map S[1/n]→Γ(D_B(n)) precomposed with the canonical
S[1/s]≃S[1/n] where n=s². Thus the original scheme
restriction remains the source of all coefficients. -/
noncomputable def complexFibreOriginalSymmetricFixedPrincipalActualRingMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    Localization.Away s →+*
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)).toScheme, ⊤) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact (complexFibreOriginalSymmetricNormAwayActualRingMap
    C σ U (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)).comp
    (complexFibreOriginalSymmetricFixedPrincipalSquareEquiv
      C σ U s).toRingHom

/-- Exact equality between the ACTUAL original geometric
quotient map into Γ(D_B(s),O) and the independently constructed
fixed-sheaf localization map of iteration 83, on the SAME
principal S[1/s] carrier.

We derive this by:
(1) the universal algebra equivalence S[1/s]≃S[1/s²];
(2) normalization of the earlier ACTUAL q_U-restricted map
    on ALL invariant coefficients;
(3) normalization of the earlier TRUE fixed-sheaf map;
(4) pinned `IsLocalization.ringHom_ext` on the whole S[1/s].

No equality of arbitrary *sheaves* is assumed or concluded yet.
-/
theorem complexFibreOriginalSymmetricFixedPrincipalActualRingMap_eq_sheaf :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ U s =
      complexFibreOriginalSymmetricFixedPrincipalSheafRingMap C σ U s := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  let e := complexFibreOriginalSymmetricFixedPrincipalSquareEquiv C σ U s
  let φ := complexFibreOriginalSymmetricNormAwayActualRingMap
    C σ U (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  let ψ := complexFibreOriginalSymmetricFixedPrincipalSheafRingMap
    C σ U s
  change φ.comp e.toRingHom = ψ
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro b
  have he : e (algebraMap S (Localization.Away s) b) =
      algebraMap S (Localization.Away n) b := e.commutes b
  calc
    (φ.comp e.toRingHom) (algebraMap S (Localization.Away s) b) =
        φ (e (algebraMap S (Localization.Away s) b)) := rfl
    _ = φ (algebraMap S (Localization.Away n) b) := by rw [he]
    _ = O.ι.appTop.hom
        (b : complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
      complexFibreOriginalSymmetricNormAwayActualRingMap_onInvariant
        C σ U (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) b
    _ = ψ (algebraMap S (Localization.Away s) b) :=
      (complexFibreOriginalSymmetricFixedPrincipalSheafRingMap_onInvariant
        C σ U s b).symm

end ArithCoh.Archimedean
