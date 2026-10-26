import FaltingsRRVerticalGenericMapReadback
import FaltingsRRVerticalCoherentCovolumes
import FaltingsRRVerticalGenericOriginalIso
import FaltingsRRVerticalOriginalMixedImage
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RequestProject.FiniteHermitian.DeterminantMap

/-! SOURCE ONLY. Exact next original-carrier vertical chi application.
This file fixes the original maps/bases and the density subtraction. It does
not postulate a Jacobian, a determinant isometry, or the chi increment.
The rank equality is the checked original scalar-extension bijectivity
application. This file attaches its matrix to the original mixed map;
no new geometry or generic Haar theorem is assumed. The exact carrier application is registered for a bounded check; no final increment is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct BigOperators Matrix
local macro "verticalChiCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalActualMixedIndices
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiCoherent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalCoherentCovolumes
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unfoldVerticalOriginalMaps" : tactic => do
  let ns := `ArithCoh.Faltings.RiemannRochConstruction
  let gi := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso (ns ++ `verticalOriginalGenericIso))
  let gf := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso (ns ++ `verticalGenericF))
  let f := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso (ns ++ `verticalOriginalF))
  let rm := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalMixedImage (ns ++ `verticalOriginalRectangularMatrix))
  let gm := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalMixedImage (ns ++ `verticalOriginalGenericMap))
  `(tactic| delta $gi $gf $f $rm $gm)
local macro "verticalGenericReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericMapReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
elab "ownMarker " msg:str : command => do
  let err ← IO.getStderr
  err.putStrLn msg.getString
  err.flush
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
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "S" => directVerticalOriginalRow C hregular hdim x v hx N hN


private abbrev verticalOwnRank (q : Fin 2) :=
  (verticalOwnGeneric% verticalOriginalGenericRank) C hregular hdim x v hx N hN q
private abbrev verticalOwnGenericIso (q : Fin 2) :=
  (verticalOwnGeneric% verticalOriginalGenericIso) C hregular hdim x v hx N hN q

/-- The retained lower basis, only reindexed by the PROVED actual rank equality. -/
private def verticalOwnLowerBasis (q : Fin 2) :=
  ((verticalChiCoordinates% originalHRBasis) C N hN q).reindex
    (finCongr (verticalOwnRank C hregular hdim x v hx N hN q))
ownMarker "OWN PREFIX: lower actual basis complete"
private def verticalOwnMatrix (q : Fin 2) :=
  LinearMap.toMatrix (verticalOwnLowerBasis C hregular hdim x v hx N hN q)
    ((verticalChiCoordinates% originalHRBasis) C M hM q)
    ((verticalOwnMixed% verticalOriginalGenericMap) C hregular hdim x v hx N hN q)
ownMarker "OWN PREFIX: exact original matrix complete"
private theorem verticalOwnMatrix_det_ne_zero (q : Fin 2) :
    (verticalOwnMatrix C hregular hdim x v hx N hN q).det ≠ 0 := by
  have h := (verticalOwnGenericIso C hregular hdim x v hx N hN q).isUnit_det
    (verticalOwnLowerBasis C hregular hdim x v hx N hN q)
    ((verticalChiCoordinates% originalHRBasis) C M hM q)
  rw [(verticalGenericReadback% verticalOwnGenericMap_eq)] at h
  exact h.ne_zero
ownMarker "OWN PREFIX: determinant theorem complete"
#print axioms verticalOwnMatrix_det_ne_zero

end ArithCoh.Faltings.RiemannRochConstruction
