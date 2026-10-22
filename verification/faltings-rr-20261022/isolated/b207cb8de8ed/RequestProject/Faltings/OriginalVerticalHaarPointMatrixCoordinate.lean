import RequestProject.Faltings.OriginalVerticalHaarPointGenericCoordinate

/-! SOURCE ONLY, UNTESTED, gated on the literal K-coordinate application.
Only existing imageDensity_det_baseChange_map is specialized to the actual
upper arithmetic chi frame. The accepted point map is not redefined. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical
local macro "verticalFrameCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMatrix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericMapReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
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
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "g" q:arg => (verticalFrameGeneric% verticalOriginalGenericIso)
  C hregular hdim x v hx N hN q
local notation "bA" q:arg => (verticalFrameMatrix% verticalOwnLowerBasis)
  C hregular hdim x v hx N hN q
local notation "bB" q:arg => (verticalFrameCoordinates% originalHRBasis) C M hM q
local notation "D" q:arg => (verticalFrameMatrix% verticalOwnMatrix)
  C hregular hdim x v hx N hN q
local notation "eA" q:arg => originalHaarPointScalarExtension C N hN σ q
local notation "eB" q:arg => originalHaarPointScalarExtension C M hM σ q

/-- Exact original upper chi-frame coordinate, not a supplied scalar. -/
theorem originalVerticalHaarPointMatrix_coordinate (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (((bB q).baseChange ℂ).map (eB q)).det
      (fun i => (eB q) ((1 : ℂ) ⊗ₜ[K] (g q) ((bA q) i))) = σ (D q).det := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hbase := imageDensity_det_baseChange_map (bB q) (eB q)
    (fun i => (g q) ((bA q) i))
  have hk := originalVerticalHaarPointMatrix_generic_coordinate
    C hregular hdim x v hx N hN q
  exact hbase.trans (congrArg (algebraMap K ℂ) hk)

#print axioms originalVerticalHaarPointMatrix_coordinate
end ArithCoh.Faltings.RiemannRochConstruction
