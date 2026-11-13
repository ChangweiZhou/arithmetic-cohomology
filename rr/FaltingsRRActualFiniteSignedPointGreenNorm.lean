import FaltingsRRActualHorizontalSelectedSupportCoordinate
import FaltingsRRActualHorizontalSelectedAwayCoordinate
import FaltingsRRActualSignedFibreTensorMaps
import FaltingsRRActualVerticalSignedFactors
import RequestProject.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm

/-!
Total point-fibre Green metric on the actual signed
arithmetic carriers. 

The two selected-coordinate imports are themselves applications of the accepted chart-availability and local arithmetic cores.
All horizontal Green values and regularized pole coefficients below come
from the already frozen Green producer. No Green function, metric premise,
independent inverse norm, order invariant, or cancellation lemma is supplied.

The private coordinate/coefficient record is computational bookkeeping for
that fixed metric. It is never an argument of a public norm constructor.
Finite powers and lists follow exactly the actual signed sheaf recursion.
This file makes no determinant-line or Riemann--Roch theorem claim.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreenNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualAway%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticAwayGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedSupport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedAway%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedAwayCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)

/-- Internal representation of an already fixed point-fibre Green metric.
The coefficient is the divisor of the coordinate norm, not a squared weight. -/
private structure ActualRRPointGreenDatum (M : C.X.Modules)
    (q : ComplexRationalPoint C σ) where
  coordinate : GeometricComplexPointFibre ((PB).obj M) q.val ≃ₗ[ℂ] ℂ
  coefficient : ℝ
  coefficient_pos : 0 < coefficient

private def actualRRPointGreenDatumCore (M : C.X.Modules)
    (q : ComplexRationalPoint C σ) (d : ActualRRPointGreenDatum C σ M q) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre ((PB).obj M) q.val) :=
  geometricFibreWeightedHermitianCore ((PB).obj M) q.val
    d.coordinate d.coefficient d.coefficient_pos

/-- Unit coordinates are the original two unit pullbacks, not a chosen frame. -/
private def actualRRUnitPointGreenDatum (q : ComplexRationalPoint C σ) :
    ActualRRPointGreenDatum C σ (SheafOfModules.unit C.X.ringCatSheaf) q where
  coordinate := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso (pullbackUnitIso (complexFibreι C σ)) ≪≫
      pullbackUnitIso q.val) ≪≫ geometricComplexUnitFibreIso).toLinearEquiv
  coefficient := 1
  coefficient_pos := zero_lt_one

/-- Finite multiplication only, using the accepted actual arithmetic tensor
coordinate. The inputs are internal recursive results, never metric premises. -/
private def actualRRTensorPointGreenDatum
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (q : ComplexRationalPoint C σ)
    (dM : ActualRRPointGreenDatum C σ M q)
    (dN : ActualRRPointGreenDatum C σ N q) :
    ActualRRPointGreenDatum C σ (sheafTensor M N) q where
  coordinate := (actualTensor% actualRRArithmeticTensorPointCoordinates)
    C σ q M N hM hN dM.coordinate dN.coordinate
  coefficient := dM.coefficient * dN.coefficient
  coefficient_pos := mul_pos dM.coefficient_pos dN.coefficient_pos

/-- The exact unit metric on the original arithmetic unit point fibre. -/
def actualRRUnitGreenCore (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre
      ((PB).obj (SheafOfModules.unit C.X.ringCatSheaf)) q.val) :=
  actualRRPointGreenDatumCore C σ _ q (actualRRUnitPointGreenDatum C σ q)

variable [IsIntegral C.X]
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

section Horizontal
variable (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "q[" j "]" => (actualGreen% actualRRHorizontalOrderedPoint)
  C hregular hdim p hp σ j
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C (Eₚ)) :=
  primeHorizontalGenericField_field C (Eₚ)
local instance : FiniteDimensional K (primeHorizontalGenericField C (Eₚ)) :=
  primeHorizontalGenericField_finite C (Eₚ)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C (Eₚ)) :=
  primeHorizontalGenericField_separable C (Eₚ)

/-- Coordinate form of the accepted full at-support arithmetic core:
the same frozen pole coefficient times every other original Green factor. -/
private def actualRRHorizontalSupportPointGreenDatum
    (j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length) :
    ActualRRPointGreenDatum C σ (Iₚ) (q[j]) where
  coordinate := (selectedSupport% actualRRHorizontalOriginalPrimeSupportCoordinates)
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j
  coefficient :=
    (actualGreenNorm% actualRRHorizontalPointOriginalGreenCoefficient)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j *
    (actualFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j
  coefficient_pos := mul_pos
    ((actualGreenNorm% actualRRHorizontalPointOriginalGreenCoefficient_pos)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j)
    ((actualFibre% actualRRHorizontalAffine_otherOriginalGreenProduct_pos)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j)

/-- This case distinction selects only the local chart receiver. It does not
select or assume a Green metric. The support is precisely the existing list. -/
private def actualRRHorizontalNegativePointGreenDatum (q : ComplexRationalPoint C σ) :
    ActualRRPointGreenDatum C σ (Iₚ) q := by
  classical
  letI : Algebra K ℂ := σ.toAlgebra
  by_cases h : ∃ j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length, q[j] = q
  · let j := Classical.choose h
    have hj : q[j] = q := Classical.choose_spec h
    exact hj ▸ actualRRHorizontalSupportPointGreenDatum
      C hregular hdim σ hSmooth P A hConnected p hp j
  · have hq : ∀ j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length,
        q ≠ q[j] := fun j hqj => h ⟨j, hqj.symm⟩
    have hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (Eₚ)),
        primeHorizontalOriginalPoint C (Eₚ) σ b ≠ q := by
      intro b hb
      have hm := (actualOrdered% primeHorizontalOriginalPoint_mem_ordered) C (Eₚ) σ b
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
      apply h
      exact ⟨j, hj.trans hb⟩
    exact {
      coordinate := (selectedAway% actualRRHorizontalOriginalPrimeAwayCoordinates)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) q hAway
      coefficient := (actualAway% actualRRHorizontalAffine_allOriginalGreenProduct)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) q
      coefficient_pos := (actualAway% actualRRHorizontalAffine_allOriginalGreenProduct_pos)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) q hq }

/-- Total horizontal negative-prime metric on its actual arithmetic fibre. -/
def actualRRHorizontalPrimeNegativeGreenCore
    (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre ((PB).obj (Iₚ)) q.val) :=
  actualRRPointGreenDatumCore C σ (Iₚ) q
    (actualRRHorizontalNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp q)
end Horizontal

/-- Empty complex support uses the accepted original inclusion-to-unit map. -/
private def actualRRVerticalNegativePointGreenDatum
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (q : ComplexRationalPoint C σ) :
    ActualRRPointGreenDatum C σ ((actualLines% actualRRPrimeNegative) C p) q where
  coordinate := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso
      ((verticalUnit% actualRRVerticalComplexUnitIso) C p hp σ) ≪≫
        pullbackUnitIso q.val) ≪≫ geometricComplexUnitFibreIso).toLinearEquiv
  coefficient := 1
  coefficient_pos := zero_lt_one

private def actualRRPrimeNegativePointGreenDatum
    (p : (actualLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) :
    ActualRRPointGreenDatum C σ ((actualLines% actualRRPrimeNegative) C p) q :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    actualRRHorizontalNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp q
  else actualRRVerticalNegativePointGreenDatum C σ p hp q

/-- The positive coordinate is forced by the accepted ORIGINAL inverse
pairing; the reciprocal coefficient is the dual metric, not an extra input. -/
private def actualRRPrimePositivePointGreenDatum
    (p : (actualLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) :
    ActualRRPointGreenDatum C σ ((actualLines% actualRRPrimePositive) C hregular hdim p) q :=
  let d := actualRRPrimeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q
  { coordinate := (actualTensor% actualRRPrimePositivePointCoordinates)
      C σ q hregular hdim p d.coordinate
    coefficient := d.coefficient⁻¹
    coefficient_pos := inv_pos.mpr d.coefficient_pos }

/-- Both signs are total, including vertical factors with their unit metric. -/
def actualRRPrimeNegativeGreenCore
    (p : (actualLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre
      ((PB).obj ((actualLines% actualRRPrimeNegative) C p)) q.val) :=
  actualRRPointGreenDatumCore C σ _ q
    (actualRRPrimeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)

def actualRRPrimePositiveGreenCore
    (p : (actualLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre
      ((PB).obj ((actualLines% actualRRPrimePositive) C hregular hdim p)) q.val) :=
  actualRRPointGreenDatumCore C σ _ q
    (actualRRPrimePositivePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)

/-- Literal recursion over the original signed prime-power sheaf. -/
private def actualRRPrimePowerPointGreenDatum
    (p : (actualLines% actualRRPrime) C) (positive : Bool) : (n : ℕ) →
    (q : ComplexRationalPoint C σ) → ActualRRPointGreenDatum C σ
      ((actualLines% actualRRPrimePower) C hregular hdim p positive n) q
  | 0, q => actualRRUnitPointGreenDatum C σ q
  | n + 1, q => by
      let M := if positive then (actualLines% actualRRPrimePositive) C hregular hdim p
        else (actualLines% actualRRPrimeNegative) C p
      let N := (actualLines% actualRRPrimePower) C hregular hdim p positive n
      have hM : LocallyRankOne M := by
        cases positive
        · exact (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
        · exact (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      let dM : ActualRRPointGreenDatum C σ M q := by
        cases positive
        · exact actualRRPrimeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q
        · exact actualRRPrimePositivePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q
      exact actualRRTensorPointGreenDatum C σ M N hM
        ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n) q dM
        (actualRRPrimePowerPointGreenDatum p positive n q)

private def actualRRIntegerPrimePointGreenDatum
    (p : (actualLines% actualRRPrime) C) : (z : ℤ) →
    (q : ComplexRationalPoint C σ) → ActualRRPointGreenDatum C σ
      ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) q
  | .ofNat n, q => actualRRPrimePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p true n q
  | .negSucc n, q => actualRRPrimePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p false (n + 1) q

/-- Literal list fold, with no fresh ordering, cancellation, or κ premise. -/
private def actualRRFiniteSheafListPointGreenDatum
    (d : (actualLines% actualRRPrime) C →₀ ℤ) :
    (ps : List ((actualLines% actualRRPrime) C)) → (q : ComplexRationalPoint C σ) →
      ActualRRPointGreenDatum C σ
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps) q
  | [], q => actualRRUnitPointGreenDatum C σ q
  | p :: ps, q => actualRRTensorPointGreenDatum C σ
      ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
      ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)
      ((actualLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p (d p))
      ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps) q
      (actualRRIntegerPrimePointGreenDatum C hregular hdim σ hSmooth P A hConnected p (d p) q)
      (actualRRFiniteSheafListPointGreenDatum d ps q)

/-- The exact intermediate carrier used by signed insertion: a signed power
on the left and the already constructed finite-list tail on the right. -/
private def actualRRPrimePowerTailPointGreenDatum
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C)) (q : ComplexRationalPoint C σ) :
    ActualRRPointGreenDatum C σ
      (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p positive n)
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)) q :=
  actualRRTensorPointGreenDatum C σ
    ((actualLines% actualRRPrimePower) C hregular hdim p positive n)
    ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)
    ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n)
    ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps) q
    (actualRRPrimePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p positive n q)
    (actualRRFiniteSheafListPointGreenDatum C hregular hdim σ hSmooth P A hConnected d ps q)

/-! Public constructors below have argument order
C hregular hdim σ hSmooth P A hConnected, then the displayed finite data and q.
There are no arbitrary norm, metric, scalar, compatibility, or κ arguments. -/

/-- Genuine Hermitian core on the literal original arithmetic carrier. -/
def actualRRPrimePowerPointCore
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRPrimePower) C hregular hdim p positive n)) q.val) :=
  actualRRPointGreenDatumCore C σ _ q
    (actualRRPrimePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p positive n q)

/-- The concrete κ used by insertion, extracted from the constructed core. -/
def actualRRPrimePowerPointNorm
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    (GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRPrimePower) C hregular hdim p positive n)) q.val) → ℝ :=
  coreNorm (actualRRPrimePowerPointCore C hregular hdim σ hSmooth P A hConnected p positive n q)

theorem actualRRPrimePowerPointNorm_smul
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ) (a : ℂ)
    (v : GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRPrimePower) C hregular hdim p positive n)) q.val) :
    actualRRPrimePowerPointNorm C hregular hdim σ hSmooth P A hConnected p positive n q (a • v) =
      ‖a‖ * actualRRPrimePowerPointNorm C hregular hdim σ hSmooth P A hConnected p positive n q v :=
  coreNorm_smul (actualRRPrimePowerPointCore C hregular hdim σ hSmooth P A hConnected p positive n q) a v

theorem actualRRPrimePowerPointNorm_pos
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRPrimePower) C hregular hdim p positive n)) q.val) (hv : v ≠ 0) :
    0 < actualRRPrimePowerPointNorm C hregular hdim σ hSmooth P A hConnected p positive n q v :=
  ActualDoubleDownNorm.coreNorm_pos (actualRRPrimePowerPointCore C hregular hdim σ hSmooth P A hConnected p positive n q) v hv

/-- Genuine Hermitian core on the literal original arithmetic carrier. -/
def actualRRIntegerPrimePointCore
    (p : (actualLines% actualRRPrime) C) (z : ℤ)
    (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q.val) :=
  actualRRPointGreenDatumCore C σ _ q
    (actualRRIntegerPrimePointGreenDatum C hregular hdim σ hSmooth P A hConnected p z q)

/-- The concrete κ used by insertion, extracted from the constructed core. -/
def actualRRIntegerPrimePointNorm
    (p : (actualLines% actualRRPrime) C) (z : ℤ)
    (q : ComplexRationalPoint C σ) :
    (GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q.val) → ℝ :=
  coreNorm (actualRRIntegerPrimePointCore C hregular hdim σ hSmooth P A hConnected p z q)

theorem actualRRIntegerPrimePointNorm_smul
    (p : (actualLines% actualRRPrime) C) (z : ℤ)
    (q : ComplexRationalPoint C σ) (a : ℂ)
    (v : GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q.val) :
    actualRRIntegerPrimePointNorm C hregular hdim σ hSmooth P A hConnected p z q (a • v) =
      ‖a‖ * actualRRIntegerPrimePointNorm C hregular hdim σ hSmooth P A hConnected p z q v :=
  coreNorm_smul (actualRRIntegerPrimePointCore C hregular hdim σ hSmooth P A hConnected p z q) a v

theorem actualRRIntegerPrimePointNorm_pos
    (p : (actualLines% actualRRPrime) C) (z : ℤ)
    (q : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q.val) (hv : v ≠ 0) :
    0 < actualRRIntegerPrimePointNorm C hregular hdim σ hSmooth P A hConnected p z q v :=
  ActualDoubleDownNorm.coreNorm_pos (actualRRIntegerPrimePointCore C hregular hdim σ hSmooth P A hConnected p z q) v hv

/-- Genuine Hermitian core on the literal original arithmetic carrier. -/
def actualRRFiniteSheafListPointCore
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)) q.val) :=
  actualRRPointGreenDatumCore C σ _ q
    (actualRRFiniteSheafListPointGreenDatum C hregular hdim σ hSmooth P A hConnected d ps q)

/-- The concrete κ used by insertion, extracted from the constructed core. -/
def actualRRFiniteSheafListPointNorm
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) :
    (GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)) q.val) → ℝ :=
  coreNorm (actualRRFiniteSheafListPointCore C hregular hdim σ hSmooth P A hConnected d ps q)

theorem actualRRFiniteSheafListPointNorm_smul
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) (a : ℂ)
    (v : GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)) q.val) :
    actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected d ps q (a • v) =
      ‖a‖ * actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected d ps q v :=
  coreNorm_smul (actualRRFiniteSheafListPointCore C hregular hdim σ hSmooth P A hConnected d ps q) a v

theorem actualRRFiniteSheafListPointNorm_pos
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre ((PB).obj ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)) q.val) (hv : v ≠ 0) :
    0 < actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected d ps q v :=
  ActualDoubleDownNorm.coreNorm_pos (actualRRFiniteSheafListPointCore C hregular hdim σ hSmooth P A hConnected d ps q) v hv

/-- Genuine Hermitian core on the literal original arithmetic carrier. -/
def actualRRPrimePowerTailPointCore
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre ((PB).obj (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p positive n)
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps))) q.val) :=
  actualRRPointGreenDatumCore C σ _ q
    (actualRRPrimePowerTailPointGreenDatum C hregular hdim σ hSmooth P A hConnected p positive n d ps q)

/-- The concrete κ used by insertion, extracted from the constructed core. -/
def actualRRPrimePowerTailPointNorm
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) :
    (GeometricComplexPointFibre ((PB).obj (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p positive n)
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps))) q.val) → ℝ :=
  coreNorm (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p positive n d ps q)

theorem actualRRPrimePowerTailPointNorm_smul
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) (a : ℂ)
    (v : GeometricComplexPointFibre ((PB).obj (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p positive n)
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps))) q.val) :
    actualRRPrimePowerTailPointNorm C hregular hdim σ hSmooth P A hConnected p positive n d ps q (a • v) =
      ‖a‖ * actualRRPrimePowerTailPointNorm C hregular hdim σ hSmooth P A hConnected p positive n d ps q v :=
  coreNorm_smul (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p positive n d ps q) a v

theorem actualRRPrimePowerTailPointNorm_pos
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre ((PB).obj (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p positive n)
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps))) q.val) (hv : v ≠ 0) :
    0 < actualRRPrimePowerTailPointNorm C hregular hdim σ hSmooth P A hConnected p positive n d ps q v :=
  ActualDoubleDownNorm.coreNorm_pos (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p positive n d ps q) v hv

#print axioms actualRRUnitGreenCore
#print axioms actualRRHorizontalPrimeNegativeGreenCore
#print axioms actualRRPrimeNegativeGreenCore
#print axioms actualRRPrimePositiveGreenCore
#print axioms actualRRPrimePowerPointCore
#print axioms actualRRFiniteSheafListPointCore
#print axioms actualRRPrimePowerTailPointCore
#print axioms actualRRPrimePowerTailPointNorm_smul
#print axioms actualRRPrimePowerTailPointNorm_pos
end ArithCoh.Faltings.RiemannRochConstruction
