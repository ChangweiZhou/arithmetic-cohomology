import FaltingsRRActualSignedDivisorLines
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Archimedean.ComplexFibreCartierGreenWeightExistence
import RequestProject.RelativeCanonical.CartierGeometricPointFrame
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/- SOURCE ONLY. The existing actual Green producer applied to a literal
component of the fixed arithmetic horizontal prime. The original point ideal
and its actual regular Cartier frame are retained. This is not yet the
arithmetic-prime-to-ordered-ideal fibre comparison or a global metric. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Set TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology ContDiff Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
  (σ : K →+* ℂ)
local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
private def actualRRHorizontalOrderedPoint
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) : ComplexRationalPoint C σ :=
  (primeHorizontalOrderedPoints C Eₚ σ).get j
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

#print axioms complexFibre_exists_positive_smooth_cartierGreenWeight

/-- The produced analytic kernel is the ORIGINAL point ideal. The positive
pole coefficient therefore weights its actual Cartier-frame fibre, including
on the divisor where the equation's scalar value is zero. -/
private theorem actualRRHorizontalPoint_exists_originalGreenFrame
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) :
    ∃ (a : ComplexFibreChartSectionRing C σ hSmooth (actualRRHorizontalOrderedPoint C hregular hdim p hp σ j))
      (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a))
      (t : ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)),
      let W := (complexFibre C σ).basicOpen a
      let U : (complexFibre C σ).affineOpens :=
        ⟨W, (complexFibreChosenChart C σ hSmooth (actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).isAffineOpen.basicOpen a⟩
      t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W) ∧
      ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val.ker.ideal U = Ideal.span {t} ∧
      Set.range ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val ⊆ (W : Set (complexFibre C σ)) ∧
      0 < complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        (actualRRHorizontalOrderedPoint C hregular hdim p hp σ j) W ((complexFibre C σ).basicOpen_le a) a rfl r t 0 := by
  obtain ⟨a, r, hr, hanchor, t, S, ht, hker, ho, hzero, htarget,
      hH, hB, hposH, hposB, hG, hG2, hLim, hLim2⟩ :=
    complexFibre_exists_positive_smooth_cartierGreenWeight C σ hSmooth P A hConnected
      (actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)
  let W := (complexFibre C σ).basicOpen a
  let d := complexFibreChosenChart C σ hSmooth (actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)
  let i := (complexFibre C σ).basicOpen_le a
  let U : (complexFibre C σ).affineOpens := ⟨W, d.isAffineOpen.basicOpen a⟩
  let ψ := complexFibrePrincipalChart C σ hSmooth (actualRRHorizontalOrderedPoint C hregular hdim p hp σ j) W i a rfl r
  have hfac : r.val ≫ W.ι = ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val := congrArg Subtype.val hanchor
  have hqU : Set.range ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val ⊆ (W : Set (complexFibre C σ)) := by
    rintro x ⟨y, rfl⟩
    rw [← hfac]
    exact (r.val y).property
  have hs : r ∈ ψ.source := by
    change r ∈ Set.univ ∧ AffineSchemePoint.mapOfLE (complexFibreMap C σ) i r ∈ d.chart.source
    exact ⟨Set.mem_univ _, hr ▸ d.mem_source⟩
  have hzeroChart : ψ r = 0 := by
    change d.chart (AffineSchemePoint.mapOfLE (complexFibreMap C σ) i r) = 0
    rw [hr]
    exact d.map_center
  have hinv : ψ.symm 0 = r := by
    rw [← hzeroChart]
    exact ψ.left_inv hs
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : IsClosedImmersion (((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val ≫ complexFibreMap C σ) := by
    rw [((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).property]
    infer_instance
  letI : IsClosedImmersion ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val :=
    IsClosedImmersion.of_comp ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val (complexFibreMap C σ)
  have hactual := affinePointEvaluation_ker_eq_sectionIdeal
    (complexFibreMap C σ) ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val U r hfac
  have hlocal : ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val.ker.ideal U = Ideal.span {t} := by
    change RingHom.ker (AffineSchemePoint.toAffineComplexPoint
      (complexFibreMap C σ) U.2 (ψ.symm 0)).toAlgHom.toRingHom = Ideal.span {t} at hker
    rw [hinv] at hker
    exact hactual.symm.trans hker
  exact ⟨a, r, t, ht, hlocal, hqU, hposH 0 hzero⟩

/- Literal next norm constructor, with a/r/t/ht/hlocal/hqU obtained above:
  geometricFibreWeightedHermitianCore ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val.ker.toModules ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val
    (cartierGeometricPointCoordinates ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val.ker U t ht hlocal ((actualRRHorizontalOrderedPoint C hregular hdim p hp σ j)).val hqU)
    (complexFibreCartierGreenNormCoefficient ... t 0) hPositive.
Its norm is the existing geometricFibreWeightedHermitianCore_norm, namely
|actual frame coordinate| / H. The arithmetic prime fibre comparison remains
separate and must preserve the original inclusion/evaluation. -/
#print axioms actualRRHorizontalPoint_exists_originalGreenFrame
end ArithCoh.Faltings.RiemannRochConstruction
