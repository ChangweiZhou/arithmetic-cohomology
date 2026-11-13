import FaltingsRRHorizontalTraceFrameCarrier
import FaltingsRRLineBundleFinalAssembly

/-! Phase A3: assembly of the frame identity from the per-point norm comparison.

`ActualRRTraceFramePointNorm w j` is the single remaining pointwise statement:
at ONE nonzero vector `v` of Codex's native fibre of `S|E` at the support point
`j`, the datum norm (Green ω via eOmega, with exp(omega_rel.2), tensor Green O(E),
through the Serre-word iso `e`) of its carrier image is `exp (ratio j)` times its
native residue norm (`‖κ v / J‖ · OtherG j`, the norm of
`actualHorizontalResiduePointGreenCore` at the fixed residue chart).

* `actualRRTraceAdjunctionFrameIdentity_of_pointNorm`: the frame identity at `w`.
* `actualFaltingsRiemannRoch_of_pointNorm`: line-bundle Faltings–Riemann–Roch from
  the per-point norm comparisons. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "frameAsmLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "frameAsmGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

section General
variable
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
variable (omega_rel : ((frameAsmLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (frameAsmLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)

section Prime
variable (p : ((frameAsmLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (frameAsmLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (frameAsmLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "Lω" => (frameAsmLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (frameAsmLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "Pp" => (frameAsmLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (frameAsmLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "T" => sheafTensor Lω Pp
local notation "e" => actualRRHorizontalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega
local notation "dω" => fun (w : InfinitePlace K) => (frameAsmGreen% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
    omega_rel.1 omega_rel.1.support.toList
local notation "dP" => fun (w : InfinitePlace K) => (frameAsmGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p
local notation "dT" => fun (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) => (frameAsmGreen% actualRRTensorPointGreenDatum)
  C₀ w.embedding Lω Pp hLω hPp q (dω w q) (dP w q)
local notation "dScale" => fun (w : InfinitePlace K) => actualRRDatumExpScale C₀ T w.embedding (omega_rel.2 w) (dT w)
local notation "dS" => fun (w : InfinitePlace K) => actualRRDatumPullback C₀ e w.embedding (dScale w)

attribute [local instance] coordinateAlgebra
local instance frameAsmGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance frameAsmGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E

/-- **The per-point norm comparison** at the support point `j` over `w`. -/
def ActualRRTraceFramePointNorm (w : InfinitePlace K)
    (j : actualHorizontalResidueSupportIndex C E w.embedding) : Prop :=
  ∃ v : actualHorizontalResiduePointFibre C E w.embedding j, v ≠ 0 ∧
    ‖(frameAsmGreen% ActualRRPointGreenDatum.coordinate)
        ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j))
        (actualRRTraceFrameCarrier C E w.embedding j v)‖ /
      (frameAsmGreen% ActualRRPointGreenDatum.coefficient)
        ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)) =
    Real.exp (actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
        omega_rel eOmega p hp w j) *
      (‖actualHorizontalResiduePointFibreCoordinate C E (frrResidueChart C E).k
            (frrResidueChart C E).V (frrResidueChart C E).hV w.embedding j v /
          actualHorizontalResidueOpenPointEvaluation C E w.embedding j
            (((E).ι ≫ C.embedding) ⁻¹ᵁ (frrResidueChart C E).V.1)
            (actualHorizontalResidueJacobian C E (frrResidueChart C E).k (frrResidueChart C E).V
              (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha)‖ *
        actualHorizontalResidueOtherGreenProduct C E w.embedding hSmooth (P w) (A w)
          (hConnected w) j)

/-- **Frame identity from the per-point norm comparisons.** -/
theorem actualRRTraceAdjunctionFrameIdentity_of_pointNorm (w : InfinitePlace K)
    (hnorm : ∀ j, ActualRRTraceFramePointNorm C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w j) :
    ActualRRTraceAdjunctionFrameIdentity C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w :=
  actualRRTraceAdjunctionFrameIdentity_of_pointFactor C hregular hdim hSmooth P A hConnected
    omega_rel eOmega p hp w (fun j =>
      actualRRTraceFrameRowFactor_of_norm C E w.embedding j (frrResidueChart C E).k
        (frrResidueChart C E).V (frrResidueChart C E).hV (frrResidueChart C E).hj
        (frrResidueChart C E).ha hSmooth (P w) (A w) (hConnected w)
        (fun j => (frameAsmGreen% ActualRRPointGreenDatum.coordinate)
          ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
        (fun j => (frameAsmGreen% ActualRRPointGreenDatum.coefficient)
          ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
        (fun j => (frameAsmGreen% ActualRRPointGreenDatum.coefficient_pos)
          ((dS w) (primeHorizontalOriginalPoint C₀ E w.embedding j)))
        (fun j => actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
          omega_rel eOmega p hp w j) (hnorm j))

end Prime

/-- The per-point norm comparison at every horizontal prime, place and support point. -/
def ActualRRTraceFramePointNorms : Prop :=
  ∀ (p : ((frameAsmLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
    (hp : (C.f p.1).asIdeal = ⊥) (w : InfinitePlace K)
    (j : actualHorizontalResidueSupportIndex C
      ((frameAsmLines% actualRRHorizontalCartier) C₀ hregular hdim p hp) w.embedding),
    ActualRRTraceFramePointNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp w j

/-- The A3 identity at every horizontal prime from the per-point norms. -/
theorem actualRRTraceAdjunction_of_pointNorms
    (hnorm : ActualRRTraceFramePointNorms C hregular hdim hSmooth P A hConnected
      omega_rel eOmega) :
    ActualRRTraceAdjunction C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
  fun p hp => actualRRTraceAdjunctionIdentity_of_frame C hregular hdim hSmooth P A hConnected
    omega_rel eOmega p hp (fun w => actualRRTraceAdjunctionFrameIdentity_of_pointNorm C hregular
      hdim hSmooth P A hConnected omega_rel eOmega p hp w (fun j => hnorm p hp w j))

end General

variable
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding
      (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((frameAsmLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (frameAsmLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (σ : K →+* ℂ)
  (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))
local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

include σ in
/-- **Line-bundle Faltings–Riemann–Roch from the per-point norm comparisons**
(no `hcanonical`, no connectedness hypothesis). -/
theorem actualFaltingsRiemannRoch_of_pointNorms
    (hnorm : ActualRRTraceFramePointNorms C hregular hdim hSmooth P A hCon omega_rel eOmega)
    (D : (frameAsmLines% actualRRDivisor) C₀) :
    χ' D = ((I').pair D D -
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
        omega_rel eOmega D) / 2 + χ' 0 :=
  lbFaltingsRiemannRoch_of_traceAdjunction' C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos
    omega_rel eOmega σ hGI
    (actualRRTraceAdjunction_of_pointNorms C hregular hdim hSmooth P A hCon omega_rel eOmega hnorm) D

end ArithCoh.Faltings.RiemannRochConstruction
