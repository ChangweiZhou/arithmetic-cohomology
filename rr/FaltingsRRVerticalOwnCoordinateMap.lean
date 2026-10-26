import FaltingsRRVerticalOwnCoordinateDeterminant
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
set_option Elab.async false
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
local macro "verticalOwnPrefix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unfoldVerticalOwnPrefix" : tactic => do
  let ns := `ArithCoh.Faltings.RiemannRochConstruction
  let mat := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant (ns ++ `verticalOwnMatrix))
  let bas := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant (ns ++ `verticalOwnLowerBasis))
  `(tactic| delta $mat $bas)
elab "ownMapMarker " msg:str : command => do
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

private abbrev verticalOwnLowerBasis (q : Fin 2) :=
  (verticalOwnPrefix% verticalOwnLowerBasis) C hregular hdim x v hx N hN q
private abbrev verticalOwnMatrix (q : Fin 2) :=
  (verticalOwnPrefix% verticalOwnMatrix) C hregular hdim x v hx N hN q
private theorem verticalOwnMatrix_det_ne_zero (q : Fin 2) :
    (verticalOwnMatrix C hregular hdim x v hx N hN q).det ≠ 0 :=
  (verticalOwnPrefix% verticalOwnMatrix_det_ne_zero) C hregular hdim x v hx N hN q
ownMapMarker "OWN MAP: checked original matrix prefix imported"
private theorem verticalOwnReal_det_ne_zero (q : Fin 2) :
    LinearMap.det (originalHRMixedCoordinateMap C M q
      (verticalOwnMatrix C hregular hdim x v hx N hN q)) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w (verticalOwnMatrix C hregular hdim x v hx N hN q).det) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr
      (verticalOwnMatrix_det_ne_zero C hregular hdim x v hx N hN q)) _
  rw [← originalHRMixedCoordinateMap_det C M q] at hp
  exact abs_pos.mp hp

ownMapMarker "OWN MAP: actual real determinant nonzero complete"
#print axioms verticalOwnReal_det_ne_zero
ownMapMarker "OWN MAP: real determinant audit complete"
private def verticalOwnIndexEquiv (q : Fin 2) :
    originalHRMixedSpace C N q ≃L[ℝ] originalHRMixedSpace C M q :=
  ContinuousLinearEquiv.piCongrLeft ℝ
    (fun _ : Fin (originalHRRank C M q) => mixedEmbedding.mixedSpace K)
    (finCongr (verticalOwnRank C hregular hdim x v hx N hN q))
private def verticalOwnMatrixEquiv (q : Fin 2) :
    originalHRMixedSpace C M q ≃L[ℝ] originalHRMixedSpace C M q :=
  ((originalHRMixedCoordinateMap C M q
    (verticalOwnMatrix C hregular hdim x v hx N hN q)).equivOfDetNeZero
      (verticalOwnReal_det_ne_zero C hregular hdim x v hx N hN q)).toContinuousLinearEquiv
private def verticalOwnMixedEquiv (q : Fin 2) :
    originalHRMixedSpace C N q ≃L[ℝ] originalHRMixedSpace C M q :=
  (verticalOwnIndexEquiv C hregular hdim x v hx N hN q).trans
    (verticalOwnMatrixEquiv C hregular hdim x v hx N hN q)

ownMapMarker "OWN MAP: actual real equivalence constructed"
/-- Identification with the ORIGINAL scalar-extended vertical arrow, not a
supplied equivalence. Only a finite index permutation is cancelled. -/
private theorem verticalOwnMixedEquiv_eq (q : Fin 2) :
    (verticalOwnMixedEquiv C hregular hdim x v hx N hN q).toLinearMap =
      (verticalOwnMixed% verticalOriginalMixedMap) C hregular hdim x v hx N hN q := by
  let e := finCongr (verticalOwnRank C hregular hdim x v hx N hN q)
  apply LinearMap.ext
  intro z
  funext i
  change (∑ j : Fin (originalHRRank C M q),
      mixedEmbedding K ((verticalOwnMatrix C hregular hdim x v hx N hN q) i j) *
        z (e.symm j)) =
    ∑ j : Fin (originalHRRank C N q),
      mixedEmbedding K (((verticalOwnMixed% verticalOriginalRectangularMatrix)
        C hregular hdim x v hx N hN q) i j) * z j
  apply Fintype.sum_equiv e.symm
  intro j
  congr 2
  simp only [verticalOwnMatrix]
  unfoldVerticalOwnPrefix
  simp only [LinearMap.toMatrix_apply, Basis.reindex_apply]
  unfoldVerticalOriginalMaps
  simp only [LinearMap.toMatrix_apply, e]


ownMapMarker "OWN MAP: original mixed map equality complete"
ownMapMarker "OWN MAP: unchanged proof source complete; separate import audit required"
end ArithCoh.Faltings.RiemannRochConstruction
