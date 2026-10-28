import FaltingsRRActualFrozenPacketAtlasMembership
import RequestProject.Archimedean.ComplexProjectiveAmbientPolynomial
import Mathlib.RingTheory.Etale.Kaehler

/-!
SOURCE ONLY / UNCOMPILED.

The ambient stalk is localized from the SAME polynomial chart i carried by
eta's principal/localized chart packet.  The packet's range condition proves
membership; no second point chart and no open immersion Spec(stalk) are used.
All scalar structures below are the named original polynomial-coordinate/germ
maps.  The differential comparison is Mathlib's canonical localization map.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean
open scoped Classical TensorProduct

local macro "packetLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "packetOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (p : (packetLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (packetLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (packetLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((packetLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (packetOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj
local notation "Poly" => MvPolynomial (Fin C.dimension) ℂ

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
variable (i : Fin (C.dimension + 1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a)
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens)
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (((packetOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j)).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "U" => complexProjectiveAmbientChartOpen C₀ w.embedding i
local notation "hU" => complexProjectiveAmbientChart_isAffine C₀ w.embedding i
local notation "ePoly" => complexProjectiveAmbientPolynomialAlgEquiv C₀ w.embedding i

/-- Ambient membership in the original eta packet's chart, not a selected
chart of the point-resolution presentation. -/
theorem actualRRFrozenPacketAmbientChart_mem : yj ∈ U := by
  have hx : xj ∈ complexFibreCurveChartOpen C₀ w.embedding i := by
    obtain ⟨z,hz⟩ := hRange (hqW ⟨_,rfl⟩)
    rw [← (complexFibreCurveChart_isAffineOpen C₀ w.embedding i).range_fromSpec]
    exact ⟨(Spec.map (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)) z, hz⟩
  change xj ∈ iσ ⁻¹ᵁ U
  rwa [complexProjectiveAmbientChart_curve_preimage]

local notation "hmem" => actualRRFrozenPacketAmbientChart_mem
  C hregular hdim w p hp j i a r W hRange hqW
local notation "germ" => (Pσ).presheaf.germ U yj hmem

/-- The prescribed polynomial-coordinate map followed by the actual germ. -/
def actualRRFrozenPacketAmbientPolynomialScalar : Poly →+* B :=
  (germ).hom.comp (ePoly).toRingEquiv.toRingHom

/-- This is the scalar structure used in every subsequent statement. -/
def actualRRFrozenPacketAmbientPolynomialAlgebra : Algebra Poly B :=
  (actualRRFrozenPacketAmbientPolynomialScalar
    C hregular hdim w p hp j i a r W hRange hqW).toAlgebra

/-- The complex action is the restriction of that SAME polynomial scalar map. -/
def actualRRFrozenPacketAmbientComplexAlgebra : Algebra ℂ B :=
  ((actualRRFrozenPacketAmbientPolynomialScalar
    C hregular hdim w p hp j i a r W hRange hqW).comp
      (algebraMap ℂ Poly)).toAlgebra

local instance : Algebra Poly B := actualRRFrozenPacketAmbientPolynomialAlgebra
  C hregular hdim w p hp j i a r W hRange hqW
local instance : Algebra ℂ B := actualRRFrozenPacketAmbientComplexAlgebra
  C hregular hdim w p hp j i a r W hRange hqW
local instance : IsScalarTower ℂ Poly B := IsScalarTower.of_algebraMap_eq' rfl

/-- Readback at every actual polynomial coefficient. -/
theorem actualRRFrozenPacketAmbientPolynomialScalar_apply (f : Poly) :
    actualRRFrozenPacketAmbientPolynomialScalar
        C hregular hdim w p hp j i a r W hRange hqW f = germ (ePoly f) := rfl

/-- In particular the map keeps the original projective coordinate section. -/
theorem actualRRFrozenPacketAmbientPolynomialScalar_X (v : Fin C.dimension) :
    actualRRFrozenPacketAmbientPolynomialScalar
        C hregular hdim w p hp j i a r W hRange hqW (MvPolynomial.X v) =
      germ ((complexProjectiveAmbientProjection C₀ w.embedding).app
        (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
        (ArithCoh.Projective.coordinateSection (𝓞 K) C.dimension i (i.succAbove v))) := by
  exact congrArg (fun s => germ s)
    (complexProjectiveAmbientPolynomialAlgEquiv_X C₀ w.embedding i v)

/-- The complex action is also exactly the original affine section action
followed by the germ, rather than an independently selected field action. -/
theorem actualRRFrozenPacketAmbientComplexAlgebra_apply (c : ℂ) :
    letI := complexFibreChartComplexAlgebra w.embedding
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(Pσ,U) := affineSectionAlgebra
      (CategoryTheory.Limits.pullback.snd
        (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K w.embedding)) U
    algebraMap ℂ B c = germ (algebraMap ℂ Γ(Pσ,U) c) := by
  letI := complexFibreChartComplexAlgebra w.embedding
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(Pσ,U) := affineSectionAlgebra
    (CategoryTheory.Limits.pullback.snd
      (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K w.embedding)) U
  change germ (ePoly (algebraMap ℂ Poly c)) = germ (algebraMap ℂ Γ(Pσ,U) c)
  exact congrArg (fun s => germ s) ((ePoly).commutes c)

/-- The actual chart prime-complement, transported by the original polynomial
coordinate equivalence.  This keeps the genuine localization denominator set. -/
def actualRRFrozenPacketAmbientPolynomialDenominators : Submonoid Poly :=
  (((hU).primeIdealOf ⟨yj,hmem⟩).asIdeal.primeCompl).map (ePoly).symm.toRingEquiv

/-- Localization is inherited from the affine chart germ.  Nothing here treats
Spec of a stalk as an open subscheme. -/
theorem actualRRFrozenPacketAmbientPolynomial_isLocalization :
    IsLocalization (actualRRFrozenPacketAmbientPolynomialDenominators
      C hregular hdim w p hp j i a r W hRange hqW) B := by
  letI : Algebra Γ(Pσ,U) B := (Pσ).presheaf.algebra_section_stalk ⟨yj,hmem⟩
  letI : IsLocalization ((hU).primeIdealOf ⟨yj,hmem⟩).asIdeal.primeCompl B :=
    (hU).isLocalization_stalk ⟨yj,hmem⟩
  exact isLocalization_of_base_ringEquiv
    ((hU).primeIdealOf ⟨yj,hmem⟩).asIdeal.primeCompl B (ePoly).symm.toRingEquiv

include hRange hqW in
/-- The polynomial-to-ambient-stalk map is formally etale because it is that
localization, not because the ambient point is an open subscheme. -/
theorem actualRRFrozenPacketAmbientPolynomial_formallyEtale :
    Algebra.FormallyEtale Poly B := by
  letI := actualRRFrozenPacketAmbientPolynomial_isLocalization
    C hregular hdim w p hp j i a r W hRange hqW
  exact Algebra.FormallyEtale.of_isLocalization
    (actualRRFrozenPacketAmbientPolynomialDenominators
      C hregular hdim w p hp j i a r W hRange hqW)

/-- Canonical ambient differential comparison for the SAME eta-packet chart.
It is precisely mapBaseChange, with no basis or determinant normalization. -/
def actualRRFrozenPacketAmbientKaehlerEquiv :
    B ⊗[Poly] KaehlerDifferential ℂ Poly ≃ₗ[B] KaehlerDifferential ℂ B := by
  letI := actualRRFrozenPacketAmbientPolynomial_formallyEtale
    C hregular hdim w p hp j i a r W hRange hqW
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ Poly B

/-- The forward comparison is the canonical differential scalar-extension map. -/
theorem actualRRFrozenPacketAmbientKaehlerEquiv_toLinearMap :
    (actualRRFrozenPacketAmbientKaehlerEquiv
      C hregular hdim w p hp j i a r W hRange hqW).toLinearMap =
      KaehlerDifferential.mapBaseChange ℂ Poly B := rfl

/-- Differential readback for every actual polynomial coefficient, with its
actual ambient coefficient retained. -/
theorem actualRRFrozenPacketAmbientKaehlerEquiv_tmul_D (b : B) (f : Poly) :
    actualRRFrozenPacketAmbientKaehlerEquiv
        C hregular hdim w p hp j i a r W hRange hqW
        (b ⊗ₜ[Poly] KaehlerDifferential.D ℂ Poly f) =
      b • KaehlerDifferential.D ℂ B
        (actualRRFrozenPacketAmbientPolynomialScalar
          C hregular hdim w p hp j i a r W hRange hqW f) := by
  change KaehlerDifferential.mapBaseChange ℂ Poly B
    (b ⊗ₜ[Poly] KaehlerDifferential.D ℂ Poly f) = _
  simpa only [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]

/-- Inverse comparison on a genuine polynomial germ differential. -/
theorem actualRRFrozenPacketAmbientKaehlerEquiv_symm_D (f : Poly) :
    (actualRRFrozenPacketAmbientKaehlerEquiv
        C hregular hdim w p hp j i a r W hRange hqW).symm
      (KaehlerDifferential.D ℂ B
        (actualRRFrozenPacketAmbientPolynomialScalar
          C hregular hdim w p hp j i a r W hRange hqW f)) =
      1 ⊗ₜ[Poly] KaehlerDifferential.D ℂ Poly f := by
  apply (actualRRFrozenPacketAmbientKaehlerEquiv
    C hregular hdim w p hp j i a r W hRange hqW).injective
  rw [LinearEquiv.apply_symm_apply,
    actualRRFrozenPacketAmbientKaehlerEquiv_tmul_D, one_smul]

/-- Readback for the coefficients as sections of the actual ambient chart.
This is the form needed for the original equations and their differentials. -/
theorem actualRRFrozenPacketAmbientKaehlerEquiv_D_section (s : Γ(Pσ,U)) :
    actualRRFrozenPacketAmbientKaehlerEquiv
        C hregular hdim w p hp j i a r W hRange hqW
        (1 ⊗ₜ[Poly] KaehlerDifferential.D ℂ Poly ((ePoly).symm s)) =
      KaehlerDifferential.D ℂ B (germ s) := by
  rw [actualRRFrozenPacketAmbientKaehlerEquiv_tmul_D, one_smul]
  change KaehlerDifferential.D ℂ B (germ (ePoly ((ePoly).symm s))) = _
  rw [AlgEquiv.apply_symm_apply]

/-- An arbitrary ambient-stalk differential is interpreted by the inverse
canonical comparison.  In particular this applies to the retained frozen
Green lift; no assertion that it is a denominator-free polynomial is made. -/
theorem actualRRFrozenPacketAmbientKaehlerEquiv_D_stalk (s : B) :
    actualRRFrozenPacketAmbientKaehlerEquiv
        C hregular hdim w p hp j i a r W hRange hqW
        ((actualRRFrozenPacketAmbientKaehlerEquiv
          C hregular hdim w p hp j i a r W hRange hqW).symm
            (KaehlerDifferential.D ℂ B s)) =
      KaehlerDifferential.D ℂ B s :=
  (actualRRFrozenPacketAmbientKaehlerEquiv
    C hregular hdim w p hp j i a r W hRange hqW).apply_symm_apply _

/- Extend the SAME ambient comparison along the actual closed embedding's
stalk map.  The left side remains the nested ambient module, so this does not
replace the ambient differential by a curve differential. -/
local notation "S" => (Xσ).presheaf.stalk xj
local instance : Algebra B S := ((iσ).stalkMap xj).hom.toAlgebra

def actualRRFrozenPacketAmbientKaehlerAtCurveEquiv :
    S ⊗[B] (B ⊗[Poly] KaehlerDifferential ℂ Poly) ≃ₗ[S]
      S ⊗[B] KaehlerDifferential ℂ B :=
  (actualRRFrozenPacketAmbientKaehlerEquiv
    C hregular hdim w p hp j i a r W hRange hqW).baseChange B S _ _

/-- Coefficient readback in the nested ambient module at the actual curve stalk. -/
theorem actualRRFrozenPacketAmbientKaehlerAtCurveEquiv_tmul_D
    (s : S) (b : B) (f : Poly) :
    actualRRFrozenPacketAmbientKaehlerAtCurveEquiv
        C hregular hdim w p hp j i a r W hRange hqW
        (s ⊗ₜ[B] (b ⊗ₜ[Poly] KaehlerDifferential.D ℂ Poly f)) =
      s ⊗ₜ[B] (b • KaehlerDifferential.D ℂ B
        (actualRRFrozenPacketAmbientPolynomialScalar
          C hregular hdim w p hp j i a r W hRange hqW f)) := by
  rw [actualRRFrozenPacketAmbientKaehlerAtCurveEquiv,
    LinearEquiv.baseChange_tmul, actualRRFrozenPacketAmbientKaehlerEquiv_tmul_D]

/-- In particular t may be the SAME frozen Green ambient stalk lift.  The
formula retains D(t) in the ambient module before curve scalar extension. -/
theorem actualRRFrozenPacketAmbientKaehlerAtCurveEquiv_D_stalk (s : S) (t : B) :
    actualRRFrozenPacketAmbientKaehlerAtCurveEquiv
        C hregular hdim w p hp j i a r W hRange hqW
        (s ⊗ₜ[B] (actualRRFrozenPacketAmbientKaehlerEquiv
          C hregular hdim w p hp j i a r W hRange hqW).symm
            (KaehlerDifferential.D ℂ B t)) =
      s ⊗ₜ[B] KaehlerDifferential.D ℂ B t := by
  rw [actualRRFrozenPacketAmbientKaehlerAtCurveEquiv,
    LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply]

end ArithCoh.Faltings.RiemannRochConstruction
