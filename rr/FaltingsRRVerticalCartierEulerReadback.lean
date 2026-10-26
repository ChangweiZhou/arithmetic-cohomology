import FaltingsRRVerticalCartierFiniteIndex
import FaltingsRRActualVerticalGeometricDegree
import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineLogEuler

/-! The two actual supported quotient cohomology
carriers in the original Cartier row are transported to the SAME residue-field
cohomology, then evaluated by the existing finite-field log-card producer.
Both H0 and H1 remain. This does not assume the canonical correction. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Faltings.Calculus ArithCoh.DRR.Divisor
local macro "cartierEulerDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- Closed immersion comparison keeps the actual quotient, in each degree. -/
theorem verticalCartier_quotient_card (q : ℕ) :
    Nat.card (verticalCartierQ C hregular hdim x v hx N hN q) =
    Nat.card (HR (baseHom (originalVerticalComponentToResidueField C x v hx))
      ((Scheme.Modules.pullback (originalVerticalComponentImmersion C x v hx)).obj N) q) := by
  let i := originalVerticalComponentImmersion C x v hx
  let L := (Scheme.Modules.pullback i).obj N
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  exact Nat.card_congr
    (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
      i L q C.f).toEquiv

/-- Exact logarithmic Euler readback of the original finite supported row. -/
theorem verticalCartier_quotient_logEuler :
    Real.log (Nat.card (verticalCartierQ C hregular hdim x v hx N hN 0) : ℝ) -
      Real.log (Nat.card (verticalCartierQ C hregular hdim x v hx N hN 1) : ℝ) =
    (originalVerticalComponent_anyLine_eulerDimension C x v hx
      ((Scheme.Modules.pullback (originalVerticalComponentImmersion C x v hx)).obj N)
      (pullback_locallyRankOne _ N hN) : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [verticalCartier_quotient_card, verticalCartier_quotient_card]
  simpa only [originalVerticalComponent_anyLine_eulerDimension,
    Int.cast_sub, Int.cast_natCast] using
    originalVerticalComponent_anyLine_logEuler_absNorm C x v hx
      ((Scheme.Modules.pullback (originalVerticalComponentImmersion C x v hx)).obj N)
      (pullback_locallyRankOne _ N hN)

section OriginalUnit
variable (p : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "vₚ" => (cartierEulerDegree% actualRRVerticalPlace) C p hp
local notation "hxₚ" => (cartierEulerDegree% actualRRVerticalPlace_image) C p hp
local notation "Vₚ" => (cartierEulerDegree% actualRRNativeVerticalScheme) C p hp
local notation "iₚ" => originalVerticalComponentImmersion C p (vₚ) (hxₚ)
local notation "Oₓ" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Oᵥ" => SheafOfModules.unit (Scheme.ringCatSheaf
  (originalVerticalComponentScheme C p (vₚ) (hxₚ)))

/-- Unit restriction is the original pullbackUnitIso, not definitional carrier
identification. This is the first of the two actual canonical Cartier rows. -/
theorem verticalCartier_unit_quotient_logEuler :
    Real.log (Nat.card (verticalCartierQ C hregular hdim p (vₚ) (hxₚ)
      (Oₓ) (originalUnit_locallyRankOne C.X) 0) : ℝ) -
    Real.log (Nat.card (verticalCartierQ C hregular hdim p (vₚ) (hxₚ)
      (Oₓ) (originalUnit_locallyRankOne C.X) 1) : ℝ) =
    (originalVerticalComponent_anyLine_eulerDimension C p (vₚ) (hxₚ)
      (Oᵥ) (originalUnit_locallyRankOne _) : ℝ) *
      Real.log (Ideal.absNorm (vₚ).asIdeal : ℝ) := by
  rw [verticalCartier_quotient_logEuler]
  have h := (cartierEulerDegree% actualRRNativeEuler_iso) C p hp
    ((Scheme.Modules.pullback (iₚ)).obj (Oₓ)) (Oᵥ)
    (pullback_locallyRankOne (iₚ) (Oₓ) (originalUnit_locallyRankOne C.X))
    (originalUnit_locallyRankOne _) (pullbackUnitIso (iₚ))
  rw [h]
end OriginalUnit
end ArithCoh.Faltings.RiemannRochConstruction

/- Named actual supported-row Euler readback audits. -/
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_quotient_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_quotient_card
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_quotient_logEuler
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_quotient_logEuler
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_unit_quotient_logEuler
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_unit_quotient_logEuler
