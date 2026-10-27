import FaltingsRRActualAdjunctionPointCoordinate
import FaltingsRRActualAdjunctionUnitPoint
import FaltingsRRActualResiduePairingMatrix
import FaltingsRROriginalAdjunctionImagePairings
import FaltingsRROriginalSerreCoefficient
import FaltingsOriginalKappaLambdaAssembly

/-! SOURCE ONLY / UNCOMPILED: exact original point pairings.
Only actual existing cohomology maps are named below. The two rows remain
PointPair.seqF/seqG/seqδ/seqF of the original complex insertionSequence.
Their four trace-adjoint squares and the final actual finite determinant
application are not yet claimed. No such square is introduced as a premise.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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



local instance : Algebra (𝓞 K) ℂ :=
  (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "R" => 𝓞 K
local notation "I" => immersionIdealSheaf (E).ι
local notation "hO" => locallyRankOne_unit C.X
local notation "M" => commonCechFiniteModel C₀ I (E).cartier
local notation "p₀" => integralDeterminantData R K (M).P0
local notation "p₁" => integralDeterminantData R K (M).P1
local notation "eI" => originalArithmeticPointLambdaEquiv C I (E).cartier w.embedding


open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.DRR.InsertionMaps ArithCoh.FiniteHermitian
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I (E).cartier
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "qE" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "S0" => insertionSequence qE (complexLine C₀ w.embedding O)
local notation "S1" => insertionSequence qE (complexLine C₀ w.embedding SI)
local notation "H[" L "," q "]" => pointH C₀ w.embedding (complexLine C₀ w.embedding L) q
local notation "HR[" L "," q "]" => HR φ L q

/-- The original scalar kernel coordinate, on H0 only. -/
def originalAdjunctionIdealPointKernel0 : H[I,0] ≃ₗ[ℂ] HR[(S0).X₁,0] :=
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionScalarKernelIso C E hO).symm) 0).trans
    (LinearEquiv.ofBijective
      (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ w.embedding E O) 0)
      (arithmeticOriginalKernelCohomology_bijective C₀ w.embedding E O hO).1)

/-- The SAME scalar kernel coordinate, retaining the full H1 quotient. -/
def originalAdjunctionIdealPointKernel1 : H[I,1] ≃ₗ[ℂ] HR[(S0).X₁,1] :=
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionScalarKernelIso C E hO).symm) 1).trans
    (LinearEquiv.ofBijective
      (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ w.embedding E O) 1)
      (arithmeticOriginalKernelCohomology_bijective C₀ w.embedding E O hO).2)

/-- The original Serre kernel factor, not an isomorphism selected from rank. -/
def originalAdjunctionDualPointKernel0 : H[SO,0] ≃ₗ[ℂ] HR[(S1).X₁,0] :=
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO)) 0).trans
    (LinearEquiv.ofBijective
      (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ w.embedding E SI) 0)
      (arithmeticOriginalKernelCohomology_bijective C₀ w.embedding E SI hSI).1)

def originalAdjunctionDualPointKernel1 : H[SO,1] ≃ₗ[ℂ] HR[(S1).X₁,1] :=
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO)) 1).trans
    (LinearEquiv.ofBijective
      (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ w.embedding E SI) 1)
      (arithmeticOriginalKernelCohomology_bijective C₀ w.embedding E SI hSI).2)

local notation "i0" => originalAdjunctionIdealPointKernel0 C hregular hdim w p hp
local notation "i1" => originalAdjunctionIdealPointKernel1 C hregular hdim w p hp
local notation "s0" => originalAdjunctionDualPointKernel0 C hregular hdim w p hp
local notation "s1" => originalAdjunctionDualPointKernel1 C hregular hdim w p hp

/-- The four original S6 pairings, in the actual insertion kernel carriers.
No pairing is chosen on the quotient or images by these definitions. -/
def originalAdjunctionPointPairA0 : H[SI,1] ≃ₗ[ℂ] Module.Dual ℂ HR[(S0).X₁,0] :=
  (originalPointSerrePairing0 C I (E).cartier w.embedding).trans (i0).symm.dualMap

def originalAdjunctionPointPairB0 : HR[(S1).X₁,1] ≃ₗ[ℂ] Module.Dual ℂ H[O,0] :=
  (s1).symm.trans (originalPointSerrePairing0 C O hO w.embedding)

def originalAdjunctionPointPairA1 : H[SI,0] ≃ₗ[ℂ] Module.Dual ℂ HR[(S0).X₁,1] :=
  (originalPointSerrePairing1 C I (E).cartier w.embedding).trans (i1).symm.dualMap

def originalAdjunctionPointPairB1 : HR[(S1).X₁,0] ≃ₗ[ℂ] Module.Dual ℂ H[O,1] :=
  (s0).symm.trans (originalPointSerrePairing1 C O hO w.embedding)

end ArithCoh.Faltings.RiemannRochConstruction
