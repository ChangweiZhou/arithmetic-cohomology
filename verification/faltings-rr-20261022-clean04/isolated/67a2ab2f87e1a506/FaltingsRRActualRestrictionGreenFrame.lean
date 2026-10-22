import RequestProject.Faltings.ActualArithmeticChiFinite
import FaltingsOriginalRestrictionCanonicalPointFrames
import FaltingsRRActualFiniteSignedPointGreenNorm
import FaltingsPrimeHorizontalSupportAttachment
import RequestProject.Faltings.OriginalSupportedNormLineCoordinates
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree

/-! PRIVATE literal original restriction metric. The source uses the
same canonical numerator/unit frames, original support component maps, and
already fixed Green fibre cores. No metric, isometry, or intersection is a
parameter. The finite Gram determinant is the determinant metric of the direct
sum of the actual point fibres, not an unrelated default inner product.
This file is not a claim that the final restriction/intersection equality has
been proved. The numeral/infinity norm constructor is a separate consumer. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "restrictionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
namespace ArithCoh.Faltings.RiemannRochConstruction
section OnePlace
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- The literal component of the already split original support. -/
def actualRRRestrictionSupportPoint :
    letI : Algebra K ℂ := σ.toAlgebra
    primeHorizontalPointIndex K (primeHorizontalGenericField C E) →
      (Spec (CommRingCat.of ℂ) ⟶ arithmeticComplexSupport C σ E) := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact fun j => Sigma.ι (fun _ : primeHorizontalPointIndex K
      (primeHorizontalGenericField C E) => Spec (CommRingCat.of ℂ)) j ≫
    (primeHorizontalOriginalSupportSplit C E σ).hom ≫
      (primeHorizontalActualSupportIso C E σ).hom

/-- H0 of the retained quotient is evaluated at an original component by the
actual adjunction unit. The coefficient map is the normalized pullback
composition map, not an arbitrary one-dimensional identification. -/
def actualRRRestrictionPointEvaluation (N : C.X.Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    (j : primeHorizontalPointIndex K (primeHorizontalGenericField C E)) →
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0 →
    GeometricComplexPointFibre (complexLine C σ N)
      (primeHorizontalOriginalPoint C E σ j).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro j x
  let i := arithmeticComplexSupportInclusion C σ E
  let r := actualRRRestrictionSupportPoint C E σ j
  let M := complexLine C σ N
  let T := (Scheme.Modules.pullback i).obj M
  let s : Γ(T, ⊤) := (restrictionSections%) C σ E N x
  let u : Γ((Scheme.Modules.pullback r).obj T, ⊤) := by
    simpa only [Scheme.Hom.preimage_top] using
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app T).app ⊤ s)
  have hr : r ≫ i = (primeHorizontalOriginalPoint C E σ j).val := by
    simpa only [r, actualRRRestrictionSupportPoint, i, Category.assoc] using
      primeHorizontalActualSupport_component C E σ j
  let e : (Scheme.Modules.pullback r).obj T ≅
      (Scheme.Modules.pullback (primeHorizontalOriginalPoint C E σ j).val).obj M :=
    (Scheme.Modules.pullbackComp r i).app M ≪≫
      (Scheme.Modules.pullbackCongr hr).app M
  exact ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso e).hom u

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (D : (restrictionLines% actualRRDivisor) C)

/-- Gram matrix of the SAME scalar-extended canonical numerator frame in the
finite direct sum of original Green-metrized fibres. Infinite scaling is the
actual O(D) factor exp(-D.2 w), not determinant-Euler scaling. -/
def actualRRRestrictionCanonicalFrameGram (t : ℝ) :
    Matrix
      (Fin (originalSupportedCanonicalDetData C E
        ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
        ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank)
      (Fin (originalSupportedCanonicalDetData C E
        ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
        ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank) ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
  let hN := (restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D
  let b := originalSupportedCanonicalPointBasis C E N hN σ
  exact fun k l => ∑ j,
    (Real.exp (-2 * t) : ℂ) *
      (actualRRFiniteSheafListPointCore C hregular hdim σ hSmooth P A hConnected
        D.1 D.1.support.toList (primeHorizontalOriginalPoint C E σ j)).inner
        (actualRRRestrictionPointEvaluation C E σ N j (b k))
        (actualRRRestrictionPointEvaluation C E σ N j (b l))

/-- The finite-product determinant metric evaluated on that exact frame. -/
def actualRRRestrictionCanonicalFrameNorm (t : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (actualRRRestrictionCanonicalFrameGram
    C E σ hregular hdim hSmooth P A hConnected D t)).re

/-- The actual unit denominator, evaluated with its own retained frame and
original unit fibre metric. It is not discarded by a chosen trivialization. -/
def actualRRRestrictionUnitFrameGram :
    Matrix (Fin (originalSupportedUnitDetData C E).rank)
      (Fin (originalSupportedUnitDetData C E).rank) ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  let N := SheafOfModules.unit C.X.ringCatSheaf
  let b := originalSupportedUnitPointBasis C E σ
  exact fun k l => ∑ j,
    (actualRRUnitGreenCore C σ (primeHorizontalOriginalPoint C E σ j)).inner
      (actualRRRestrictionPointEvaluation C E σ N j (b k))
      (actualRRRestrictionPointEvaluation C E σ N j (b l))

def actualRRRestrictionUnitFrameNorm : ℝ :=
  Real.sqrt (Matrix.det (actualRRRestrictionUnitFrameGram C E σ)).re

/-- No free logarithmic scale: numerator and denominator use the same actual
support evaluation, each with its own original canonical arithmetic frame. -/
def actualRRRestrictionNormLogScale (t : ℝ) : ℝ :=
  Real.log (actualRRRestrictionCanonicalFrameNorm
    C E σ hregular hdim hSmooth P A hConnected D t) -
      Real.log (actualRRRestrictionUnitFrameNorm C E σ)

end OnePlace

section AllPlaces
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- Original norm line of O(D) restricted to an actual horizontal prime,
including its original unit determinant denominator and actual finite lattice.
The logScale field is now a literal computed expression, not a free function. -/
def actualRRMetrizedHorizontalRestriction
    (D : (restrictionLines% actualRRDivisor) C)
    (p : (restrictionLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    ArithCoh.Faltings.Calculus.MetrizedFractionalLine K := by
  let E := (restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (restrictionLines% actualRRPrimeClosure_isIntegral) C p
  let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
  let hN := (restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D
  exact
    { lattice := (ActualRR.fractionalCoordinates
        (originalSupportedNormLineCanonicalLattice C E N hN) : FractionalIdeal (𝓞 K)⁰ K)
      lattice_ne_zero := Units.ne_zero _
      logScale := fun w => actualRRRestrictionNormLogScale C E w.embedding
        hregular hdim hSmooth (P w) (A w) (hConnected w) D (D.2 w) }

/-- The same actual restriction norm defines the diagonal, without substituting
length O/(I_p+I_p), a free self number, or an Euler characteristic. -/
def actualRRHorizontalSelfRestrictionDegree
    (p : (restrictionLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) : ℝ :=
  (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected
    (ArithCoh.Faltings.Calculus.finitePrime ((restrictionLines% actualRRPrime) C)
      (InfinitePlace K) p) p hp).arakelovDegree
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
