import FaltingsRRActualCanonicalResidueEvaluation
import FaltingsRRActualAdjunctionUnitCoordinates
import FaltingsRRActualUnitOrderedGreenFactor
import FaltingsRRActualRestrictionGreenFrame
import FaltingsPrimeHorizontalOrderedKernel

/-! THE OPEN SCALAR HALF OF THE ARCHIMEDEAN ADJUNCTION (NOT YET PROVED).

`actualRRAdjunctionCanonicalScalar_metric` (the archimedean half of the
metrized arithmetic adjunction) is proved here from two halves:
* the frame half `actualRRHorizontalCanonicalResidueFrameNorm_eq_residueDet`
  (imported, FaltingsRRActualCanonicalResidueEvaluation), and
* the scalar half `actualRRAdjunctionCanonicalScalar_residueDet`: the norm of
  the integral adjunction scalar equals |det(residue evaluation matrix)| times
  the unit restriction frame norm. Its real proof lives in the unbuilt
  FaltingsRRActualAdjunctionComplexScalar cluster and needs the theorem
  "Serre trace of the connecting map = sum of residues at the points of E_σ".
  It is stated below with `sorry` UNTIL THAT CLUSTER IS PROVED; then this
  local statement is deleted and FaltingsRRActualAdjunctionComplexScalar is
  imported instead. Faltings-Riemann-Roch is NOT proved while this sorry stands. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open scoped Classical TensorProduct Topology
local macro "resPointLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (resPointLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resPointLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (resPointLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resPointLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (resPointLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (resPointLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "n" => (originalSupportedCanonicalDetData C₀ E S hS).rank
local notation "b" => originalSupportedCanonicalPointBasis C₀ E S hS w.embedding
local notation "c[" j "]" => actualRRHorizontalCanonicalResiduePointCoordinate
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp omega_rel eOmega
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "a[" j "]" => actualRRHorizontalCanonicalResiduePointWeight
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "ha[" j "]" => actualRRHorizontalCanonicalResiduePointWeight_pos
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "η[" j "]" => actualRRHorizontalCanonicalResidueVector C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp j
local notation "G[" j "]" => actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth
  P A hConnected w p hp j
local notation "e" => actualRRSupportFramePointIndex C₀ E w.embedding S hS
  (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])


/-- OPEN (scalar half, see the module header): to be replaced by the proved
theorem of the same name in FaltingsRRActualAdjunctionComplexScalar. -/
theorem actualRRAdjunctionCanonicalScalar_residueDet :
    ‖w.embedding (originalAdjunctionCanonicalScalar C E (locallyRankOne_unit C.X))‖ =
      ‖(actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp).det‖ *
      actualRRRestrictionUnitFrameNorm C₀ E w.embedding := by
  sorry

include hcanonical in
/-- Actual determinant-level adjunction metric identity. The input is the
chosen genuine canonical Arakelov object, not an adjunction norm assumption. -/
theorem actualRRAdjunctionCanonicalScalar_metric :
    ‖w.embedding (originalAdjunctionCanonicalScalar C E (locallyRankOne_unit C.X))‖ *
      (actualRRUnitOrderedGreenFactor C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C₀ E w.embedding))⁻¹ ^ 2 =
      actualRRHorizontalCanonicalResidueFrameNorm C hregular hdim hSmooth
        w (P w) (A w) (hConnected w) p hp omega_rel eOmega *
      actualRRRestrictionUnitFrameNorm C₀ E w.embedding := by
  rw [actualRRAdjunctionCanonicalScalar_residueDet C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp,
    actualRRHorizontalCanonicalResidueFrameNorm_eq_residueDet C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
