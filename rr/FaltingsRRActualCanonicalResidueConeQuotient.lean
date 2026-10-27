import FaltingsRRActualCanonicalResidueConeData
import FaltingsRRActualCanonicalResidueLocalizedPoint
import FaltingsRROriginalCartierConePointStalk
import FaltingsRROriginalCartierLocalizedOffDiagonal
import FaltingsRRActualResiduePairingMatrix

/-! SOURCE ONLY / UNCOMPILED. Final original quotient readback. The
point class is the original kappa/H cone class; the diagonal vector is the
SAME already chosen geometric dfG/fG vector. All other stalks vanish by
the actual point-K contracting primitive. No trace normalization, pairing
square, arbitrary lift or extra scalar is supplied. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open HomologicalComplex CochainComplex ArithCoh.PNSerre
open scoped Classical TensorProduct BigOperators
local macro "signedTraceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "residueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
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
  (omega_rel : (signedTraceLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (signedTraceLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (signedTraceLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (signedTraceLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (signedTraceLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (signedTraceLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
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

local notation "CD" => originalCartierTotalDualCone C E w.embedding
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)


local notation "qD" => originalCartierDualConeQuotientPointH0 C E w.embedding
local notation "z[" i "]" => actualRRCanonicalResiduePointConeClass C hregular hdim w p hp i
local notation "order" => actualRRHorizontalResidueOrder C hregular hdim w p hp
local notation "rE" => actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "eps[" i "]" => actualRRCanonicalResidueLocalClassExponent
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp i
local notation "eta[" i "]" => actualRRHorizontalCanonicalResidueVector
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp i
local notation "coeff[" i "]" => actualRRHorizontalResidueCoefficient
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp i
local notation "pointEval[" i "]" => actualRRRestrictionPointEvaluation C₀ E w.embedding S i
local notation "packet[" j "]" => actualRRHorizontalGreenResiduePacket
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp j

/-- The actual local diagonal, before merely reindexing the SAME support.
The chosen packet's retained chart witness is used, rather than choosing a
new residue vector from the desired trace value. -/
theorem actualRRCanonicalResiduePoint_ordered_diagonal
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length) :
    originalCartierOrderedRestrictionPointEvaluation C hregular hdim w p hp j
      (qD (z[actualRRFrozenOriginalPointIndex C hregular hdim w p hp j])) =
    (-1 : ℂ) ^ (actualRRFrozenCorrectionLocalExponent C hregular hdim w p hp j +
      C.codimension * (C.codimension-1) / 2 +
      ((pointConeData% originalPointChart) C E w.embedding
        (actualRRFrozenOriginalPointIndex C hregular hdim w p hp j)).val) •
      (packet[j]).val := by
  obtain ⟨i,a,r,k,b,h,qB,t,hRange,hWG,x0,hzero,hqW,hpacket⟩ :=
    (packet[j]).property.2
  let W := (complexFibre C₀ w.embedding).basicOpen t
  let hW := (complexFibreChosenChart C₀ w.embedding hSmooth
    ((residueOrdered% actualRRHorizontalOrderedPoint)
      C₀ hregular hdim p hp w.embedding j)).isAffineOpen.basicOpen t
  rw [originalCartierDualConeQuotientPoint_stalk]
  rw [hpacket]
  exact actualRRCanonicalResidueLocalizedPoint_diagonal
    C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp j
      i a r k b h qB W hW hWG hRange hqW omega_rel eOmega

/-- The diagonal lies in the original split-point fibre and is exactly
the computed sign times the SAME canonical residue packet. -/
theorem actualRRCanonicalResiduePoint_diagonal (i : J) :
    pointEval[i] (qD (z[i])) = (-1 : ℂ) ^ eps[i] • eta[i] := by
  have hd := actualRRCanonicalResiduePoint_ordered_diagonal C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp (order i)
  simpa only [originalCartierOrderedRestrictionPointEvaluation,
    actualRRFrozenOriginalPointIndex,Equiv.symm_apply_apply,
    actualRRHorizontalCanonicalResidueVector,actualRRCanonicalResidueLocalClassExponent,
    actualRRHorizontalResidueOrder_point] using hd

/-- The genuine off-diagonal stalk vanishes before any residue coordinate
is applied. It is the original class at another support point, not a class
chosen to have diagonal coordinates. -/
theorem actualRRCanonicalResiduePoint_offDiagonal (i l : J) (hil : i ≠ l) :
    pointEval[l] (qD (z[i])) = 0 := by
  have hne : i ≠ actualRRFrozenOriginalPointIndex C hregular hdim w p hp (order l) := by
    simpa only [actualRRFrozenOriginalPointIndex,Equiv.symm_apply_apply] using hil
  have hz := originalCartierRawStalkHomology_offDiagonal
    C hregular hdim w p hp (order l) i hne
  have he := originalCartierDualConeQuotientPoint_stalk
    C hregular hdim w p hp (order l) (z[i])
  rw [hz,map_zero,map_zero] at he
  simpa only [originalCartierOrderedRestrictionPointEvaluation,
    actualRRFrozenOriginalPointIndex,Equiv.symm_apply_apply,
    actualRRHorizontalResidueOrder_point] using he

/-- Final original quotient on every point coordinate. Its only sign is
corrected Ext + original dual-column + signed ambient chart. The separate
cone-pairing minus belongs to ConeExponent, not this local class exponent. -/
theorem actualRRCanonicalResiduePoint_coneQuotient (i : J) :
    rE (qD (z[i])) = Pi.single i ((-1 : ℂ) ^ eps[i]) := by
  classical
  funext l
  rw [actualRRCanonicalResidueEvaluationEquiv_apply]
  by_cases hli : l = i
  · subst l
    rw [actualRRCanonicalResiduePoint_diagonal,map_smul,
      actualRRHorizontalResidueCoefficient_vector]
    simp only [smul_eq_mul,mul_one,Pi.single_eq_same]
  · rw [actualRRCanonicalResiduePoint_offDiagonal C hregular hdim w p hp i l
      (Ne.symm hli),map_zero]
    simp only [Pi.single_eq_of_ne hli]

end ArithCoh.Faltings.RiemannRochConstruction
