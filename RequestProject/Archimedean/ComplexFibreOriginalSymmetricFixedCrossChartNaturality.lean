import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalGeometricAgreement
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalNaturality
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientTransition
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Faltings original symmetric quotient: cross-chart Γ naturality at EVERY fixed principal

Let U⊆V be genuine affine opens of the original complex curve.
The earlier real quotient construction supplies its actual
ordered-pair scheme restriction r:B_U→B_V, the original
invariant coefficient restriction ρ:S_V→S_U where
S_W=Γ(B_W,O)^τ, and the commuting full quotient chart square.

Iterations 82–93 normalize the geometric ring map
φ_s:S[1/s]→Γ(D_B(s),O) for ANY fixed invariant s
and establish principal-product restriction naturality
WITHIN ONE chart. Earlier original nested-chart lemmas
had instead used special orbit norms n=aτ(a).

This module proves CROSS-CHART naturality on actual
fixed principal opens. For each s∈S_V set u=ρ(s).
First prove in the original Γ rings:
    (u:A_U) = r.appTop((s:A_V)).
Then the TRUE source opens satisfy r⁻¹(D_BV(s))=D_BU(u).
The original open-immersion universal property gives a
real restricted scheme map r_s: D_BU(u)→D_BV(s).
The pinned IsLocalization.Away.map gives ρ_s:S_V[1/s]→S_U[1/u].

The main theorem proves the WHOLE regular-section square
    (r_s)^* ∘ φ_s = φ_u ∘ ρ_s
by invoking the original scheme restriction square on
coefficients and IsLocalization.ringHom_ext on ALL fractions.
The proof reuses the ACTUAL geometrically normalized
φ_s of iteration 88; it does not posit a new sheaf map.

This is the missing cross-original-affine-chart local
presheaf compatibility. Arbitrary opens and full
invariant sheaf equalizer/categorical nonaffine quotient
still require a sheaf gluing theorem.

Source U, no Lean/Lake/CI/kernel receipt.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)

/-- Literal preservation of EVERY original invariant section
under original ordered-pair scheme Γ restriction. This is
a genuine equality in A_U, not equality only on complex points. -/
theorem complexFibreOriginalFixedCrossChart_coefficients
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
    ((ρ s :
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
      complexFibreOriginalSymmetricOrderedChartRing C σ U) =
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).appTop.hom
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ V) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
  have h := complexFibreOriginalSymmetricQuotientTransition_coefficients
    C σ hUV
  have h' := congrArg
    (fun m : CommRingCat.of SV ⟶
      CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ U) =>
      m.hom s) h
  simpa only [CommRingCat.comp_apply] using h'

/-- The PREIMAGE of an arbitrary true fixed principal open
of B_V under the actual source chart inclusion B_U→B_V
is the same fixed-principal open associated with ρ(s) on B_U.
The opens retain their actual scheme structure. -/
theorem complexFibreOriginalFixedCrossChart_open_preimage
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
    (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV) ⁻¹ᵁ
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ V
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ V)) =
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
        ((ρ s : originalInvolutiveFixedSubalgebra
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
            complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let BV := complexFibreOriginalSymmetricOrderedChart C σ V
  let BU := complexFibreOriginalSymmetricOrderedChart C σ U
  rw [complexFibreOriginalSymmetricFixedPrincipal_sourceNormOpen C σ V s,
    complexFibreOriginalSymmetricFixedPrincipal_sourceNormOpen C σ U (ρ s)]
  rw [Scheme.preimage_basicOpen_top]
  change BU.basicOpen
    (r.appTop.hom (s : complexFibreOriginalSymmetricOrderedChartRing C σ V)) =
    BU.basicOpen
      ((ρ s : originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
          complexFibreOriginalSymmetricOrderedChartRing C σ U)
  rw [← complexFibreOriginalFixedCrossChart_coefficients C σ hUV s]

/-- The canonical nested-localization map on the ACTUAL fixed
rings S_V,S_U for an arbitrary invariant denominator s.
It is the pinned localization of the real original ρ_UV. -/
noncomputable def complexFibreOriginalFixedCrossChart_localization
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
    Localization.Away s →+* Localization.Away (ρ s) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
  exact IsLocalization.Away.map
    (Localization.Away s) (Localization.Away (ρ s)) ρ.toRingHom s

/-- On every genuine original invariant coefficient, the
nested localization is the SAME original ρ restriction. -/
theorem complexFibreOriginalFixedCrossChart_localization_coefficients
    (s b : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
    complexFibreOriginalFixedCrossChart_localization C σ hUV s
      (algebraMap _ (Localization.Away s) b) =
    algebraMap _ (Localization.Away (ρ s)) (ρ b) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
  change IsLocalization.Away.map
    (Localization.Away s) (Localization.Away (ρ s)) ρ.toRingHom s
      (algebraMap _ _ b) =
    algebraMap _ _ (ρ b)
  exact RingHom.congr_fun (IsLocalization.map_comp
    (M := Submonoid.powers s) (S := Localization.Away s)
    (Q := Localization.Away (ρ s)) (g := ρ.toRingHom)
    (by rintro x ⟨i, rfl⟩; exact ⟨i, by simp⟩)) b

/-- Strong one-step CROSS-CHART naturality of the ACTUAL
geometric fixed-localization sheaf map on the original
curve quotient. This is the real missing overlap interface:
the equality holds for all fractions in S_V[1/s],
not merely original invariant sections of S_V. -/
theorem complexFibreOriginalFixedCrossChart_actualMap_natural
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
    let sU := ρ s
    let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ V)
    let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (sU : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
    let rO := originalSchemePullbackOpenMap r OV OU
      (complexFibreOriginalFixedCrossChart_open_preimage C σ hUV s)
    rO.appTop.hom.comp
      (complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ V s) =
    (complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ U sU).comp
      (complexFibreOriginalFixedCrossChart_localization C σ hUV s) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let ρ := complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let sU : SU := ρ s
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ V)
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
    (sU : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  let rO := originalSchemePullbackOpenMap r OV OU
    (complexFibreOriginalFixedCrossChart_open_preimage C σ hUV s)
  let φV := complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ V s
  let φU := complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ U sU
  let ρloc := complexFibreOriginalFixedCrossChart_localization C σ hUV s
  have hr : rO ≫ OV.ι = OU.ι ≫ r :=
    originalSchemePullbackOpenMap_fac r OV OU
      (complexFibreOriginalFixedCrossChart_open_preimage C σ hUV s)
  have hRestricted (b : complexFibreOriginalSymmetricOrderedChartRing C σ V) :
      rO.appTop.hom (OV.ι.appTop.hom b) =
        OU.ι.appTop.hom (r.appTop.hom b) := by
    have hh := congrArg
      (fun k : OU.toScheme ⟶ complexFibreOriginalSymmetricOrderedChart C σ V =>
        k.appTop) hr
    rw [Scheme.Hom.comp_appTop] at hh
    exact congrArg (fun k : Γ(complexFibreOriginalSymmetricOrderedChart C σ V, ⊤) ⟶
      Γ(OU.toScheme, ⊤) => k.hom b) hh
  change rO.appTop.hom.comp φV = φU.comp ρloc
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro b
  have hρ : ρloc (algebraMap SV (Localization.Away s) b) =
      algebraMap SU (Localization.Away sU) (ρ b) :=
    complexFibreOriginalFixedCrossChart_localization_coefficients
      C σ hUV s b
  have hV : φV (algebraMap SV (Localization.Away s) b) =
      OV.ι.appTop.hom
        (b : complexFibreOriginalSymmetricOrderedChartRing C σ V) := by
    rw [complexFibreOriginalSymmetricFixedPrincipalActualRingMap_eq_sheaf
      C σ V s]
    exact complexFibreOriginalSymmetricFixedPrincipalSheafRingMap_onInvariant
      C σ V s b
  have hU : φU (algebraMap SU (Localization.Away sU) (ρ b)) =
      OU.ι.appTop.hom
        (ρ b : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
    rw [complexFibreOriginalSymmetricFixedPrincipalActualRingMap_eq_sheaf
      C σ U sU]
    exact complexFibreOriginalSymmetricFixedPrincipalSheafRingMap_onInvariant
      C σ U sU (ρ b)
  calc
    (rO.appTop.hom.comp φV)
        (algebraMap SV (Localization.Away s) b) =
      rO.appTop.hom
        (OV.ι.appTop.hom
          (b : complexFibreOriginalSymmetricOrderedChartRing C σ V)) := by
            rw [RingHom.comp_apply, hV]
    _ = OU.ι.appTop.hom
          (r.appTop.hom
            (b : complexFibreOriginalSymmetricOrderedChartRing C σ V)) :=
      hRestricted (b : complexFibreOriginalSymmetricOrderedChartRing C σ V)
    _ = OU.ι.appTop.hom
          (ρ b : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
      rw [← complexFibreOriginalFixedCrossChart_coefficients C σ hUV b]
    _ = φU (algebraMap SU (Localization.Away sU) (ρ b)) := hU.symm
    _ = (φU.comp ρloc) (algebraMap SV (Localization.Away s) b) := by
      rw [RingHom.comp_apply, hρ]

end ArithCoh.Archimedean
