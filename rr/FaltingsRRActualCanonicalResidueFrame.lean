import FaltingsRRActualCanonicalResiduePointNorm
import FaltingsRRActualCanonicalResidueGreenProduct
import FaltingsRRActualSupportGramDeterminant
import FaltingsRRActualRestrictionDegree

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. The numerator frame here is the
original canonical H0(E,SI) basis. Its metric is the genuine canonical word
and fixed O(E) metric, transported by the evaluation-normalized inverse map.
No point norm, determinant metric, scalar, or isometry is a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.SheafCoh
open scoped Classical BigOperators
local macro "resFrameLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resFrameGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (resFrameLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
  (omega_rel : (resFrameLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resFrameLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
local notation "E" => (resFrameLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (resFrameLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "Lω" => (resFrameLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (resFrameLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "Pp" => (resFrameLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (resFrameLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "dω[" q "]" => (resFrameGreen% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected
    omega_rel.1 omega_rel.1.support.toList q
local notation "dP[" q "]" => (resFrameGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dT[" q "]" => (resFrameGreen% actualRRTensorPointGreenDatum)
  C₀ w.embedding Lω Pp hLω hPp q (dω[q]) (dP[q])

/-- The actual supported canonical coordinate after the SAME original
inverse-evaluation normalized sheaf map, not a selected residue functional. -/
def actualRRHorizontalCanonicalResiduePointCoordinate
    (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre (complexLine C₀ w.embedding S) q.val ≃ₗ[ℂ] ℂ :=
  (actualRRHorizontalSerreWordPositivePointEquiv C hregular hdim w p hp
    omega_rel eOmega q).trans (dT[q]).coordinate

/-- The original infinite coefficient and tensor Green coefficient, in the
same weighted-coordinate convention as the accepted support Gram receiver. -/
def actualRRHorizontalCanonicalResiduePointWeight
    (q : ComplexRationalPoint C₀ w.embedding) : ℝ :=
  Real.exp (omega_rel.2 w) * (dT[q]).coefficient

theorem actualRRHorizontalCanonicalResiduePointWeight_pos
    (q : ComplexRationalPoint C₀ w.embedding) :
    0 < actualRRHorizontalCanonicalResiduePointWeight C hregular hdim hSmooth
      w P A hConnected p omega_rel q :=
  mul_pos (Real.exp_pos _) (dT[q]).coefficient_pos

/-- Exact scalar norm of the original supported vector. -/
theorem actualRRHorizontalCanonicalResiduePointNorm_coordinate
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre (complexLine C₀ w.embedding S) q.val) :
    actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
      hSmooth w P A hConnected q v =
      ‖actualRRHorizontalCanonicalResiduePointCoordinate C hregular hdim hSmooth
        w P A hConnected p hp omega_rel eOmega q v‖ /
      actualRRHorizontalCanonicalResiduePointWeight C hregular hdim hSmooth
        w P A hConnected p omega_rel q := by
  let e := actualRRHorizontalSerreWordPositivePointEquiv C hregular hdim w
    p hp omega_rel eOmega q
  have hn := geometricFibreWeightedHermitianCore_norm
    (complexLine C₀ w.embedding (sheafTensor Lω Pp)) q.val
      (dT[q]).coordinate (dT[q]).coefficient (dT[q]).coefficient_pos (e v)
  change Real.exp (-omega_rel.2 w) * coreNorm _ (e v) = _
  rw [hn]
  simp only [actualRRHorizontalCanonicalResiduePointCoordinate,
    actualRRHorizontalCanonicalResiduePointWeight, LinearEquiv.trans_apply,
    Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _
local notation "c[" j "]" => actualRRHorizontalCanonicalResiduePointCoordinate
  C hregular hdim hSmooth w P A hConnected p hp omega_rel eOmega
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "a[" j "]" => actualRRHorizontalCanonicalResiduePointWeight
  C hregular hdim hSmooth w P A hConnected p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "ha[" j "]" => actualRRHorizontalCanonicalResiduePointWeight_pos
  C hregular hdim hSmooth w P A hConnected p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)

/-- Gram determinant in the literal original canonical restriction H0 basis.
This is not a basis chosen to make an adjunction or a trace map isometric. -/
def actualRRHorizontalCanonicalResidueFrameNorm : ℝ :=
  Real.sqrt (actualRRSupportFrameCoordinateGram C₀ E w.embedding S hS
    (fun j => c[j]) (fun j => a[j])).det.re

def actualRRHorizontalCanonicalResidueMetricMatrix :=
  actualRRSupportFrameMetricMatrix C₀ E w.embedding S hS
    (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])

theorem actualRRHorizontalCanonicalResidueFrameNorm_eq_det :
    actualRRHorizontalCanonicalResidueFrameNorm C hregular hdim hSmooth
      w P A hConnected p hp omega_rel eOmega =
      ‖(actualRRHorizontalCanonicalResidueMetricMatrix C hregular hdim hSmooth
        w P A hConnected p hp omega_rel eOmega).det‖ :=
  actualRRSupportFrameCoordinateNorm_eq_det C₀ E w.embedding S hS
    (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])

theorem actualRRHorizontalCanonicalResidueFrameNorm_pos :
    0 < actualRRHorizontalCanonicalResidueFrameNorm C hregular hdim hSmooth
      w P A hConnected p hp omega_rel eOmega :=
  actualRRSupportFrameCoordinateNorm_pos C₀ E w.embedding S hS
    (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])
end ArithCoh.Faltings.RiemannRochConstruction
