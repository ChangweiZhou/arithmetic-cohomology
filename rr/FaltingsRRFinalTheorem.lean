import FaltingsRRHorizontalTraceFrameCartierFactorInstance

/-! The hypothesis-free line-bundle Faltings–Riemann–Roch theorem. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open scoped Classical BigOperators TensorProduct
local macro "frLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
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
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding
      (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((frLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (frLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (σ : K →+* ℂ)
  (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))
local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

include σ in
/-- **Line-bundle Faltings–Riemann–Roch.** -/
theorem faltingsRiemannRoch (D : (frLines% actualRRDivisor) C₀) :
    χ' D = ((I').pair D D -
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
        omega_rel eOmega D) / 2 + χ' 0 :=
  actualFaltingsRiemannRoch_of_cartierFactors C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos
    omega_rel eOmega σ hGI
    (fun p hp w j => actualRRTraceFrameCartierFactor_holds C hregular hdim p hp hSmooth P A
      hCon w j) D

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsRiemannRoch
