import FaltingsRRActualVerticalSignedFactors
import RequestProject.Archimedean.RankOneTildeTensorNormalization
import FaltingsRRVerticalNativeInverseCoordinates
import FaltingsRRVerticalNativeInverseIso
import FaltingsRRVerticalNativeSameFrameInverse
import FaltingsRRActualPrimeInverseEvaluation
import FaltingsRRVerticalNativeFixedIdealInclusion
import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveTwist
import RequestProject.SerreLambda.LineInverseCoherence
import Lean.Util.CollectAxioms

/-! SOURCE ONLY. An actual pairingToInverseHom application, on the native
common frames and the fixed prime frames. The only ideal map is the original
inclusion-preserving map; no scalar, norm equality, or inverse is supplied. -/
set_option stderrAsMessages false
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "primeInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (σ : K →+* ℂ)

private abbrev fixedNegative := (actualLines% actualRRPrimeNegative) C p
private abbrev fixedPositive := (actualLines% actualRRPrimePositive) C hregular hdim p
private abbrev fixedTensorFrames := commonFrames (fixedNegative C p) (fixedPositive C hregular hdim p)
  ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
private abbrev fixedNegativeUnit := (verticalUnit% actualRRVerticalComplexUnitIso) C p hp σ
private abbrev fixedPositiveUnit :=
  (verticalFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ
private abbrev fixedTensorPullback :=
  originalTensorPullbackIso (complexFibreι C σ)
    (fixedTensorFrames C hregular hdim p).U
    (fixedTensorFrames C hregular hdim p).A
    (fixedTensorFrames C hregular hdim p).B
    (fixedTensorFrames C hregular hdim p).iSup_eq_top

/-- Evaluation identity for the SAME fixed positive complex unit map used
by the signed-prime metric. It is derived from its original construction. -/
theorem verticalFixedPositiveUnit_pairing
    (U : (complexFibre C σ).Opens)
    (x : Γ((Scheme.Modules.pullback (complexFibreι C σ)).obj (fixedNegative C p), U))
    (y : Γ((Scheme.Modules.pullback (complexFibreι C σ)).obj (fixedPositive C hregular hdim p), U)) :
    (fixedPositiveUnit C hregular hdim p hp σ).hom.app U
      ((show Γ(complexFibre C σ, U) from (fixedNegativeUnit C p hp σ).hom.app U x) • y) =
    (pullbackUnitIso (complexFibreι C σ)).hom.app U
      (((Scheme.Modules.pullback (complexFibreι C σ)).map
        ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom).app U
        ((fixedTensorPullback C hregular hdim p σ).inv.app U
          (sheafTensorSection _ _ U (x ⊗ₜ[Γ(complexFibre C σ, U)] y)))) := by
  let f := complexFibreι C σ
  let A := (Scheme.Modules.pullback f).obj (fixedNegative C p)
  let B := (Scheme.Modules.pullback f).obj (fixedPositive C hregular hdim p)
  let eA := fixedNegativeUnit C p hp σ
  let T := fixedTensorPullback C hregular hdim p σ
  let l := sheafTensorLeftUnitIso B
  let a : Γ(complexFibre C σ, U) := eA.hom.app U x
  have hl : l.inv.app U (a • y) =
      sheafTensorSection (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) B U
        (a ⊗ₜ[Γ(complexFibre C σ, U)] y) := by
    have hv := ArithCoh.Archimedean.RankOneTildeTensorComparison.leftUnit_section B U a y
    have hi := congrArg (fun q => q.app U
      (sheafTensorSection (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) B U
        (a ⊗ₜ[Γ(complexFibre C σ, U)] y))) l.hom_inv_id
    change l.inv.app U (l.hom.app U _) = _ at hi
    exact (congrArg (l.inv.app U) hv).symm.trans hi
  have he := congrArg (fun q => q.app U x) eA.hom_inv_id
  change eA.inv.app U (eA.hom.app U x) = x at he
  change (pullbackUnitIso f).hom.app U
    (((Scheme.Modules.pullback f).map
      ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom).app U
      (T.inv.app U ((sheafTensorMap eA.inv (𝟙 B)).app U
        (l.inv.app U (a • y))))) = _
  rw [hl]
  rw [sheafTensorSection_map]
  change (pullbackUnitIso f).hom.app U
    (((Scheme.Modules.pullback f).map
      ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom).app U
      (T.inv.app U (sheafTensorSection A B U
        (eA.inv.app U (eA.hom.app U x) ⊗ₜ[Γ(complexFibre C σ, U)] y)))) = _
  rw [he]

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalFixedPositiveUnit_pairing
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
