import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalGeometricAgreement
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalSheafEquiv
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Original symmetric quotient: REAL geometric Γ restriction on nested principals

Let B_U=U×_ℂU be the ACTUAL original affine product of an
original complex curve affine open, τ its true geometric swap
and S=Γ(B_U,O)^τ. The prior original quotient q_U has a genuine
normalized geometric ring map
  φ_s : S[1/s] → Γ(D_B(s),O)
for EVERY fixed s∈S. Iteration 88 proves this equals the
independently constructed invariant-sheaf localization map.

The next missing leaf is NATURALITY, not another isolated
localization equivalence. For any two actual invariant sections
s,t, the true nested scheme opens satisfy
  D_B(s*t) ⊆ D_B(s).
The existing localization universal property gives a canonical
ring map S[1/s]→S[1/(s*t)].

We construct the ACTUAL open-immersion section-restriction
Γ(D_B(s))→Γ(D_B(s*t)), then prove the diagram of geometric
maps COMMUTES for ALL localized coefficients:
    S[1/s] --------φ_s------> Γ(D_B(s))
       |                            |
       v                            v
    S[1/(s*t)] --φ_(s*t)--> Γ(D_B(s*t)).

The proof checks commutativity on the true original invariant
coefficients by the SAME scheme open immersion and then invokes
pinned IsLocalization.ringHom_ext, so it handles all fractions,
not just chosen generators.

This closes naturality under multiplication/refinement inside
ONE original quotient chart; different affine curve U,V chart
overlaps, arbitrary opens and full sheaf equalizer remain open.

No new regular functions or transition cocycle is stipulated.
Source U; no Lean/Lake/CI/kernel acceptance.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (s t : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))

/-- Literal containment of original scheme opens
D_B(s*t)⊆D_B(s), where both are the ACTUAL original
orbit-norm opens previously built from s and s*t.

Since s and t are FIXED, the prior original source-open
identities identify their norm opens with the ordinary
principal opens D_B(s), D_B(s*t). -/
theorem complexFibreOriginalSymmetricFixedPrincipal_productOpen_le :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      ((s*t) : complexFibreOriginalSymmetricOrderedChartRing C σ U) ≤
    complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  rw [complexFibreOriginalSymmetricFixedPrincipal_sourceNormOpen
        C σ U (s*t),
      complexFibreOriginalSymmetricFixedPrincipal_sourceNormOpen
        C σ U s]
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  change B.basicOpen
      ((s : complexFibreOriginalSymmetricOrderedChartRing C σ U) *
        (t : complexFibreOriginalSymmetricOrderedChartRing C σ U)) ≤
    B.basicOpen (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  rw [B.basicOpen_mul]
  exact inf_le_left

/-- The canonical coefficient restriction
S[1/s]→S[1/(s*t)] for the SAME original fixed ring S.
It is induced by the actual localization universal property,
not by a new transposition or a chosen quotient normalization. -/
noncomputable def complexFibreOriginalSymmetricFixedPrincipal_locRestriction :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Localization.Away s →+* Localization.Away (s*t) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact IsLocalization.Away.awayToAwayRight s t

/-- This restriction is the IDENTITY ON ALL ORIGINAL FIXED
COEFFICIENTS, in the precise algebra-map normalization.
This is the input used to compare the two geometric sheaf
restriction maps by localization extensionality. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_locRestriction_coeff
    (b : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricFixedPrincipal_locRestriction C σ U s t
      (algebraMap _ (Localization.Away s) b) =
      algebraMap _ (Localization.Away (s*t)) b := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact IsLocalization.Away.awayToAwayRight_eq s t b

/-- The genuine original sheaf restriction on original open
immersions D_B(s*t)→D_B(s). Its source and target are
Γ of the ACTUAL original scheme restrictions, not
synthetic localized polynomial algebra fixtures. -/
noncomputable def complexFibreOriginalSymmetricFixedPrincipal_sheafRestriction :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let Os := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    let Ost := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      ((s*t) : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    Γ(Os.toScheme, ⊤) →+* Γ(Ost.toScheme, ⊤) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let hO := complexFibreOriginalSymmetricFixedPrincipal_productOpen_le
    C σ U s t
  exact (B.homOfLE hO).appTop.hom

/-- ACTUAL naturality of the q_U-INDUCED geometric regular-section
map for all original invariant principal-product refinements.
No comparison only on closed complex points or only on the
unlocalized invariant coefficients is used.

The missing different-U,V common-refinement theorem is separate.
-/
theorem complexFibreOriginalSymmetricFixedPrincipal_actualMap_natural_product :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let Os := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    let Ost := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      ((s*t) : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    (complexFibreOriginalSymmetricFixedPrincipal_sheafRestriction
      C σ U s t).comp
      (complexFibreOriginalSymmetricFixedPrincipalActualRingMap
        C σ U s) =
    (complexFibreOriginalSymmetricFixedPrincipalActualRingMap
      C σ U (s*t)).comp
      (complexFibreOriginalSymmetricFixedPrincipal_locRestriction
        C σ U s t) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let Os := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U (s : A)
  let Ost := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U ((s*t) : A)
  let hO : Ost ≤ Os :=
    complexFibreOriginalSymmetricFixedPrincipal_productOpen_le C σ U s t
  let r : Γ(Os.toScheme, ⊤) →+* Γ(Ost.toScheme, ⊤) :=
    (B.homOfLE hO).appTop.hom
  let ρ : Localization.Away s →+* Localization.Away (s*t) :=
    complexFibreOriginalSymmetricFixedPrincipal_locRestriction C σ U s t
  let φs := complexFibreOriginalSymmetricFixedPrincipalActualRingMap
    C σ U s
  let φst := complexFibreOriginalSymmetricFixedPrincipalActualRingMap
    C σ U (s*t)
  have hOpen : B.homOfLE hO ≫ Os.ι = Ost.ι :=
    B.homOfLE_ι hO
  have hCoeffs (b : A) :
      r (Os.ι.appTop.hom b) = Ost.ι.appTop.hom b := by
    have happ := congrArg
      (fun m : Ost.toScheme ⟶ B => m.appTop) hOpen
    rw [Scheme.Hom.comp_appTop] at happ
    exact congrArg
      (fun m : Γ(B, ⊤) ⟶ Γ(Ost.toScheme, ⊤) => m.hom b) happ
  change r.comp φs = φst.comp ρ
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro b
  have hρ : ρ (algebraMap S (Localization.Away s) b) =
      algebraMap S (Localization.Away (s*t)) b :=
    complexFibreOriginalSymmetricFixedPrincipal_locRestriction_coeff
      C σ U s t b
  have hs : φs (algebraMap S (Localization.Away s) b) =
      Os.ι.appTop.hom (b : A) := by
    rw [complexFibreOriginalSymmetricFixedPrincipalActualRingMap_eq_sheaf
      C σ U s]
    exact complexFibreOriginalSymmetricFixedPrincipalSheafRingMap_onInvariant
      C σ U s b
  have hst : φst (algebraMap S (Localization.Away (s*t)) b) =
      Ost.ι.appTop.hom (b : A) := by
    rw [complexFibreOriginalSymmetricFixedPrincipalActualRingMap_eq_sheaf
      C σ U (s*t)]
    exact complexFibreOriginalSymmetricFixedPrincipalSheafRingMap_onInvariant
      C σ U (s*t) b
  calc
    (r.comp φs) (algebraMap S (Localization.Away s) b) =
      r (Os.ι.appTop.hom (b : A)) := by rw [RingHom.comp_apply, hs]
    _ = Ost.ι.appTop.hom (b : A) := hCoeffs b
    _ = φst (algebraMap S (Localization.Away (s*t)) b) := hst.symm
    _ = (φst.comp ρ) (algebraMap S (Localization.Away s) b) := by
      rw [RingHom.comp_apply, hρ]

end ArithCoh.Archimedean
