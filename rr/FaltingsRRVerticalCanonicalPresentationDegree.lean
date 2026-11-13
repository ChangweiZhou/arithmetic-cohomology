import FaltingsRRVerticalCanonicalCorrection
import FaltingsRRVerticalNativeDegreeWord
import FaltingsRRVerticalNativeFixedIdeal
import RequestProject.DRR.HorizontalIteration.TensorCancellation

/- The genuine canonical algebraic presentation
is the SAME signed divisor sheaf word used in the final arithmetic target.
The native inverse ideal is compared with the fixed positive prime using
only original tensor evaluation isomorphisms. Its degree is not supplied.
No metric premise is needed for this vertical algebraic consequence; the
canonical presentation's separate residue-metric specification is unchanged. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
local macro "canonicalWordLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "canonicalWordDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "canonicalWordRestriction%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (canonicalWordLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "vₚ" => (canonicalWordDegree% actualRRVerticalPlace) (C.toProjectiveFlatRelativeCurve) p hp
local notation "hxₚ" => (canonicalWordDegree% actualRRVerticalPlace_image) (C.toProjectiveFlatRelativeCurve) p hp
local notation "Vₚ" => (canonicalWordDegree% actualRRNativeVerticalScheme) (C.toProjectiveFlatRelativeCurve) p hp
local notation "Iₚ" => nativeCanonicalIdeal C p (vₚ) (hxₚ)
local notation "hIₚ" => nativeCanonicalIdeal_rankOne C hregular hdim p (vₚ) (hxₚ)
local notation "Pₚ" => (canonicalWordLines% actualRRPrimePositive) (C.toProjectiveFlatRelativeCurve) hregular hdim p
local notation "hPₚ" => (canonicalWordLines% actualRRPrimePositive_locallyRankOne) (C.toProjectiveFlatRelativeCurve) hregular hdim p
local notation "Sₚ" => nativeCanonicalDualLine C hregular hdim p (vₚ) (hxₚ)
local notation "hSₚ" => arithmeticSerreTarget_locallyRankOne C (Iₚ) (hIₚ)
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension (C.toProjectiveFlatRelativeCurve) p (vₚ) (hxₚ)
  (SheafOfModules.unit (Scheme.ringCatSheaf
    (originalVerticalComponentScheme C.toProjectiveFlatRelativeCurve p (vₚ) (hxₚ)))) (originalUnit_locallyRankOne _)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.nativeCanonicalIdealFixedPositiveEvaluation"
  err.flush


/-- Literal native ideal times the SAME fixed positive prime evaluates to O.
The ideal factor is the original inclusion-preserving native/fixed comparison. -/
def nativeCanonicalIdealFixedPositiveEvaluation :
    sheafTensor (Iₚ) (Pₚ) ≅ SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (verticalNativeFixedIdealIso (C.toProjectiveFlatRelativeCurve) p hp) (Iso.refl (Pₚ)) ≪≫
    ((canonicalWordLines% actualRRPrimeNegativePositiveIso) (C.toProjectiveFlatRelativeCurve) hregular hdim p)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.nativeCanonicalInverseFixedPositiveIso"
  err.flush


/-- The inverse in the actual S3B target is compared to fixed P_V by the TWO
original evaluations, not by declaring two inverse sheaves definitionally equal. -/
def nativeCanonicalInverseFixedPositiveIso : lineInverse (Iₚ) (hIₚ) ≅ (Pₚ) := by
  let I := Iₚ
  let hI := hIₚ
  let P := Pₚ
  let hP := hPₚ
  let J := lineInverse I hI
  let hJ := lineInverse_locallyRankOne I hI
  let E := nativeCanonicalIdealFixedPositiveEvaluation C hregular hdim p hp
  exact (sheafTensorLeftUnitIso J).symm ≪≫
    sheafTensorIso E.symm (Iso.refl J) ≪≫
    tensorAssocLineIso I P J hI hP hJ ≪≫
    sheafTensorIso (Iso.refl I) (tensorCommLineIso P J hP hJ) ≪≫
    (tensorAssocLineIso I J P hI hJ hP).symm ≪≫
    sheafTensorIso (lineInverseEvaluation I hI) (Iso.refl P) ≪≫
    sheafTensorLeftUnitIso P

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.nativeCanonicalSerreFixedPositiveIso"
  err.flush


/-- The exact native canonical target, before restriction, is omegaAdj tensor
the fixed P_V, with its original factor order. -/
def nativeCanonicalSerreFixedPositiveIso :
    (Sₚ) ≅ sheafTensor (omegaAdj C) (Pₚ) :=
  sheafTensorIso (Iso.refl (omegaAdj C))
    (nativeCanonicalInverseFixedPositiveIso C hregular hdim p hp)

variable (omega_rel : (canonicalWordLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (canonicalWordLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
local notation "Wω" => (canonicalWordLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel
local notation "hWω" => (canonicalWordLines% actualRRDivisorSheaf_locallyRankOne) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.nativeCanonicalSerreWordPositiveIso"
  err.flush


/-- Genuine canonical presentation on the literal same finite signed word. -/
def nativeCanonicalSerreWordPositiveIso :
    (Sₚ) ≅ sheafTensor (Wω) (Pₚ) :=
  nativeCanonicalSerreFixedPositiveIso C hregular hdim p hp ≪≫
    sheafTensorIso eOmega.symm (Iso.refl (Pₚ))


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.actualRRCanonicalNativeRestrictionDegree_add_prime"
  err.flush

include eOmega in
/-- The required finite canonical input: native degree of the chosen canonical
WORD plus native degree of its fixed vertical positive prime is -2 chi(O_V).
Only eOmega is supplied, and it is an actual sheaf iso, not a degree identity. -/
theorem actualRRCanonicalNativeRestrictionDegree_add_prime :
    (canonicalWordRestriction% actualRRNativeDivisorRestrictionDegree)
        (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel p hp +
      actualRRNativePrimeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp hregular hdim p = -2 * (χO) := by
  have hi := actualRRNativeRestrictionDegree_iso (C.toProjectiveFlatRelativeCurve) p hp
    (Sₚ) (sheafTensor (Wω) (Pₚ)) (hSₚ)
    (sheafTensor_locallyRankOne (Wω) (Pₚ) (hWω) (hPₚ))
    (nativeCanonicalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega)
  rw [actualRRNativeRestrictionDegree_tensor] at hi
  have hc : actualRRNativeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp (Sₚ) (hSₚ) = -2 * (χO) :=
    nativeCanonicalRestriction_geometricDegree C hregular hdim p hp
  change actualRRNativeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp (Wω) (hWω) +
    actualRRNativeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp (Pₚ) (hPₚ) = -2 * (χO)
  exact hi.symm.trans hc


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.actualRRCanonicalNativeRestrictionDegree_word_add_prime"
  err.flush

include eOmega in
/-- Optional explicit signed-word readback, preserving its exact support list. -/
theorem actualRRCanonicalNativeRestrictionDegree_word_add_prime :
    (omega_rel.1.support.toList.map (fun q => omega_rel.1 q *
        actualRRNativePrimeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp hregular hdim q)).sum +
      actualRRNativePrimeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp hregular hdim p = -2 * (χO) := by
  rw [← actualRRNativeDivisorRestrictionDegree_word]
  exact actualRRCanonicalNativeRestrictionDegree_add_prime
    C hregular hdim p hp omega_rel eOmega


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalPresentationDegree.actualRRCanonicalNativeWeightedDegree_add_self"
  err.flush

include eOmega in
/-- Arithmetic finite-place form, with the original vertical diagonal owner
and the same absolute-norm multiplier. No self-intersection value is supplied. -/
theorem actualRRCanonicalNativeWeightedDegree_add_self :
    ((canonicalWordRestriction% actualRRNativeDivisorRestrictionDegree)
        (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel p hp : ℝ) *
        Real.log (Ideal.absNorm (vₚ).asIdeal : ℝ) +
      actualRRVerticalSelfRestrictionDegree (C.toProjectiveFlatRelativeCurve) hregular hdim p hp =
    -2 * (χO : ℝ) * Real.log (Ideal.absNorm (vₚ).asIdeal : ℝ) := by
  rw [actualRRVerticalSelfRestrictionDegree_prime]
  have h : ((canonicalWordRestriction% actualRRNativeDivisorRestrictionDegree)
      (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel p hp : ℝ) +
      (actualRRNativePrimeRestrictionDegree (C.toProjectiveFlatRelativeCurve) p hp hregular hdim p : ℝ) =
      -2 * (χO : ℝ) := by
    exact_mod_cast actualRRCanonicalNativeRestrictionDegree_add_prime
      C hregular hdim p hp omega_rel eOmega
  rw [← add_mul, h]

end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits.  -/
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalNativeRestrictionDegree_add_prime
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalNativeRestrictionDegree_add_prime
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalNativeRestrictionDegree_word_add_prime
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalNativeRestrictionDegree_word_add_prime
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalNativeWeightedDegree_add_self
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalNativeWeightedDegree_add_self
