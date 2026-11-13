import FaltingsRRActualHorizontalHeadHaar
import FaltingsRRActualUnitOrderedGreenFactor
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree

/-! The horizontal unit constant b_E, the unit determinant line, and the head
restriction line R̂, with exactly the definitions of
`FaltingsRRActualHorizontalFullInsertion` / `FaltingsRRActualHorizontalHeadRelativeChi`,
but importing only built modules (no unit-chi computation). -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (headLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" =>
  (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" =>
  (headLines% actualRRPrimePower) C hregular hdim p s n

/-- Literal application of the ORIGINAL unit frame's lattice change. -/
theorem actualRRUnitCanonical_absNorm (E : RelEffCartierDivisor C.f) :
    (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalSupportedUnitDetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
    (∏ w : InfinitePlace K, ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ ^ w.mult) *
      (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalSupportedUnitQDetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hf : (ActualRR.fractionalCoordinates (originalSupportedUnitDetData C E).lattice :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (originalSupportedUnitBasisChangeScalar C E) *
        (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) := by
    apply FractionalIdeal.coeToSubmodule_injective
    simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
      ActualRR.fractionalCoordinates_submodule]
    exact originalSupportedUnitDetData_lattice C E
  have hp : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (originalSupportedUnitBasisChangeScalar C E)) : ℝ) =
      ∏ w : InfinitePlace K, ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply, InfinitePlace.norm_embedding_eq]
  rw [hf, map_mul, Rat.cast_mul, hp]

section AllPlaces
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
/-- Independent actual determinant of H0(E,O_E), with the ORIGINAL unit
canonical frame metric. This is not a determinant norm inferred from chi. -/
def actualRRHorizontalUnitDeterminantLine
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) :
    ArithCoh.Faltings.Calculus.MetrizedFractionalLine K := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  exact
    { lattice := (ActualRR.fractionalCoordinates (originalSupportedUnitDetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K)
      lattice_ne_zero := Units.ne_zero _
      logScale := fun w => Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding) }

/-- The actual finiteE constant, independently constructed from the unit
quotient determinant and the SAME ordered off-support Green factor. -/
def actualRRHorizontalConstant
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) : ℝ := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  exact (actualRRHorizontalUnitDeterminantLine C hregular hdim p hp).arakelovDegree -
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
      (actualRRUnitOrderedGreenFactor C w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C E w.embedding))

/-- Existing norm-line construction on the exact intermediate head carrier.
The lattice and both canonical determinant frame norms are computed, not inputs. -/
def actualRRHorizontalHeadRestrictionLine
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    ArithCoh.Faltings.Calculus.MetrizedFractionalLine K := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  exact
    { lattice := (ActualRR.fractionalCoordinates
        (originalSupportedNormLineCanonicalLattice C E N hN) : FractionalIdeal (𝓞 K)⁰ K)
      lattice_ne_zero := Units.ne_zero _
      logScale := fun w => Real.log (actualRRHorizontalHeadRestrictionFrameNorm
        C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p hp positive d ps n) -
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding) }

end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
