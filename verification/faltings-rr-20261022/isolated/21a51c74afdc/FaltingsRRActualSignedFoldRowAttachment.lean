import FaltingsRRActualPrimePositiveCancellation
import FaltingsRROriginalQuotientRowMorphism
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization

/-! Literal original signed-prime fold maps into the existing ordered row.
Source-only application. No metric, order-independence, or κ IsIso premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
  (σ : K →+* ℂ) (M : C.X.Modules) (hM : LocallyRankOne M)

local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "Pₚ" => (actualLines% actualRRPrimePositive) C hregular hdim p
local notation "hIₚ" => (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hPₚ" => (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "fσ" => complexFibreι C σ
local notation "PBσ" => Scheme.Modules.pullback (fσ)
local notation "ησ" => (Scheme.Modules.pullbackPushforwardAdjunction (fσ)).unit
local instance actualPrimeSupportIntegral : IsIntegral (Eₚ).D :=
  (actualLines% actualRRPrimeClosure_isIntegral) C p

/-- The same pulled negative factor, original κ, and original ordered inverse. -/
private def actualRRNegativeOrderedMap :
    sheafTensor ((PBσ).obj (Iₚ)) (complexLine C σ M) ⟶
      iteratedKernel (complexFibreMap C σ) (complexLine C σ M)
        (primeHorizontalOrderedPoints C (Eₚ) σ) :=
  let c := commonFrames (Iₚ) M (hIₚ) hM
  (originalTensorPullbackIso (fσ) c.U c.A c.B c.iSup_eq_top).inv ≫
    (PBσ).map (twistDownIdealTensorIso (Eₚ).ι M hM).hom ≫
    arithmeticOriginalKernelSheafMap C σ (Eₚ) M ≫
    (primeHorizontalOrderedKernelIso C (Eₚ) σ (complexLine C σ M)).inv

private theorem actualRRNegativeOrderedMap_inclusion :
    actualRRNegativeOrderedMap C hregular hdim p hp σ M hM ≫
      iteratedInclusion (complexFibreMap C σ) (complexLine C σ M)
        (primeHorizontalOrderedPoints C (Eₚ) σ) =
    let c := commonFrames (Iₚ) M (hIₚ) hM
    (originalTensorPullbackIso (fσ) c.U c.A c.B c.iSup_eq_top).inv ≫
      (PBσ).map ((twistDownIdealTensorIso (Eₚ).ι M hM).hom ≫
        (insertionSequence (Eₚ).ι M).f) := by
  simp only [actualRRNegativeOrderedMap, Functor.map_comp, Category.assoc,
    primeHorizontalOrderedKernelIso_inv_inclusion,
    arithmeticOriginalKernelSheafMap_inclusion]

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_FOLD_ROW: negative inclusion"

/-- Actual adjunction-unit pure sections retain original ideal multiplication. -/
private theorem actualRRNegativeOrderedMap_unit_tmul
    (j : C.X) (W : C.X.Opens)
    (hW : W ≤ (commonFrames (Iₚ) M (hIₚ) hM).U j)
    (x : Γ(Iₚ,W)) (y : Γ(M,W)) :
    (iteratedInclusion (complexFibreMap C σ) (complexLine C σ M)
      (primeHorizontalOrderedPoints C (Eₚ) σ)).app ((fσ) ⁻¹ᵁ W)
      ((actualRRNegativeOrderedMap C hregular hdim p hp σ M hM).app ((fσ) ⁻¹ᵁ W)
        (sheafTensorSection ((PBσ).obj (Iₚ)) (complexLine C σ M) ((fσ) ⁻¹ᵁ W)
          (((ησ).app (Iₚ)).app W x ⊗ₜ[Γ(complexFibre C σ, (fσ) ⁻¹ᵁ W)]
            ((ησ).app M).app W y))) =
      ((ησ).app M).app W
        ((show Γ(C.X,W) from (immersionIdealInclusion (Eₚ).ι).app W x) • y) := by
  let c := commonFrames (Iₚ) M (hIₚ) hM
  let T := originalTensorPullbackIso (fσ) c.U c.A c.B c.iSup_eq_top
  let J := twistDownIdealTensorIso (Eₚ).ι M hM
  let v := sheafTensorSection ((PBσ).obj (Iₚ)) (complexLine C σ M) ((fσ) ⁻¹ᵁ W)
    (((ησ).app (Iₚ)).app W x ⊗ₜ[Γ(complexFibre C σ, (fσ) ⁻¹ᵁ W)]
      ((ησ).app M).app W y)
  have hi := congrArg (fun k => k.app ((fσ) ⁻¹ᵁ W) v)
    (actualRRNegativeOrderedMap_inclusion C hregular hdim p hp σ M hM)
  change (iteratedInclusion (complexFibreMap C σ) (complexLine C σ M)
      (primeHorizontalOrderedPoints C (Eₚ) σ)).app ((fσ) ⁻¹ᵁ W)
      ((actualRRNegativeOrderedMap C hregular hdim p hp σ M hM).app ((fσ) ⁻¹ᵁ W) v) =
    ((PBσ).map (J.hom ≫ (insertionSequence (Eₚ).ι M).f)).app
    ((fσ) ⁻¹ᵁ W) (T.inv.app ((fσ) ⁻¹ᵁ W) v) at hi
  rw [hi]
  have hT := originalTensorPullbackIso_unit_tmul (fσ) c.U c.A c.B c.iSup_eq_top
    j W hW x y
  have hTi : T.inv.app ((fσ) ⁻¹ᵁ W) v =
      ((ησ).app (sheafTensor (Iₚ) M)).app W
        (sheafTensorSection (Iₚ) M W (x ⊗ₜ[Γ(C.X,W)] y)) := by
    change T.hom.app ((fσ) ⁻¹ᵁ W) _ = v at hT
    rw [← hT]
    exact congrArg (fun k => k.app ((fσ) ⁻¹ᵁ W)
      (((ησ).app (sheafTensor (Iₚ) M)).app W
        (sheafTensorSection (Iₚ) M W (x ⊗ₜ[Γ(C.X,W)] y)))) T.hom_inv_id
  rw [hTi]
  refine (pullbackUnit_naturality (fσ) (F := sheafTensor (Iₚ) M) (G := M)
    (J.hom ≫ (insertionSequence (Eₚ).ι M).f) W
    (sheafTensorSection (Iₚ) M W (x ⊗ₜ[Γ(C.X,W)] y))).trans ?_
  exact congrArg (((ησ).app M).app W)
    (twistDownIdealTensorIso_section_mul (Eₚ).ι M hM W x y)

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_FOLD_ROW: negative original pure section"

/-- Positive input uses the checked original cancellation, not a new inverse. -/
private def actualRRPositiveOrderedMap :
    complexLine C σ M ⟶
      iteratedKernel (complexFibreMap C σ) (complexLine C σ (sheafTensor (Pₚ) M))
        (primeHorizontalOrderedPoints C (Eₚ) σ) :=
  (PBσ).map ((actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM).inv ≫
    arithmeticOriginalKernelSheafMap C σ (Eₚ) (sheafTensor (Pₚ) M) ≫
    (primeHorizontalOrderedKernelIso C (Eₚ) σ
      (complexLine C σ (sheafTensor (Pₚ) M))).inv

private theorem actualRRPositiveOrderedMap_inclusion :
    actualRRPositiveOrderedMap C hregular hdim p hp σ M hM ≫
      iteratedInclusion (complexFibreMap C σ) (complexLine C σ (sheafTensor (Pₚ) M))
        (primeHorizontalOrderedPoints C (Eₚ) σ) =
    (PBσ).map (((actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM).inv ≫
      (insertionSequence (Eₚ).ι (sheafTensor (Pₚ) M)).f) := by
  simp only [actualRRPositiveOrderedMap, Functor.map_comp, Category.assoc,
    primeHorizontalOrderedKernelIso_inv_inclusion,
    arithmeticOriginalKernelSheafMap_inclusion]

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_FOLD_ROW: positive inclusion"

/-- The SAME original evaluation coefficient is retained in the positive
row. Setting the two original frame coordinates to one gives the unit input. -/
private theorem actualRRPositiveOrderedMap_unit_three_sections
    (j t : C.X) (W : C.X.Opens)
    (hW : W ≤ (commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)).U j)
    (hWV : W ≤ (actualCancel% actualRRPositiveCancellationCover) C hregular hdim p M hM t)
    (x : Γ(Iₚ,W)) (y : Γ(Pₚ,W)) (z : Γ(M,W)) :
    let c := commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)
    let ρ := (c.B j).e W hW x * chartSections (cocycleInv c.cocG) j hW y
    (iteratedInclusion (complexFibreMap C σ) (complexLine C σ (sheafTensor (Pₚ) M))
      (primeHorizontalOrderedPoints C (Eₚ) σ)).app ((fσ) ⁻¹ᵁ W)
      ((actualRRPositiveOrderedMap C hregular hdim p hp σ M hM).app ((fσ) ⁻¹ᵁ W)
        (((ησ).app M).app W (ρ • z))) =
    ((ησ).app (sheafTensor (Pₚ) M)).app W
      ((show Γ(C.X,W) from (immersionIdealInclusion (Eₚ).ι).app W x) •
        sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z)) := by
  dsimp only
  let c := commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)
  let ρ := (c.B j).e W hW x * chartSections (cocycleInv c.cocG) j hW y
  let J := twistDownIdealTensorIso (Eₚ).ι (sheafTensor (Pₚ) M)
    (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM)
  let A := (actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM
  let v := sheafTensorSection (Iₚ) (sheafTensor (Pₚ) M) W
    (x ⊗ₜ[Γ(C.X,W)] sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z))
  have hc := (actualCancel% actualRRPositiveCancellation_section_coordinates)
    C hregular hdim p M hM j t W hW hWV x y z
  change A.hom.app W (J.hom.app W v) = ρ • z at hc
  have hAi : A.inv.app W (ρ • z) = J.hom.app W v := by
    rw [← hc]
    exact congrArg (fun k => k.app W (J.hom.app W v)) A.hom_inv_id
  have hi := congrArg (fun k => k.app ((fσ) ⁻¹ᵁ W) (((ησ).app M).app W (ρ • z)))
    (actualRRPositiveOrderedMap_inclusion C hregular hdim p hp σ M hM)
  change (iteratedInclusion (complexFibreMap C σ) (complexLine C σ (sheafTensor (Pₚ) M))
      (primeHorizontalOrderedPoints C (Eₚ) σ)).app ((fσ) ⁻¹ᵁ W)
      ((actualRRPositiveOrderedMap C hregular hdim p hp σ M hM).app ((fσ) ⁻¹ᵁ W)
        (((ησ).app M).app W (ρ • z))) =
    ((PBσ).map (A.inv ≫ (insertionSequence (Eₚ).ι (sheafTensor (Pₚ) M)).f)).app
    ((fσ) ⁻¹ᵁ W) (((ησ).app M).app W (ρ • z)) at hi
  rw [hi, pullbackUnit_naturality]
  change ((ησ).app (sheafTensor (Pₚ) M)).app W
    ((insertionSequence (Eₚ).ι (sheafTensor (Pₚ) M)).f.app W (A.inv.app W (ρ • z))) = _
  rw [hAi]
  exact congrArg (((ησ).app (sheafTensor (Pₚ) M)).app W)
    (twistDownIdealTensorIso_section_mul (Eₚ).ι (sheafTensor (Pₚ) M)
      (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM) W x
      (sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z)))

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_FOLD_ROW: positive original three sections"
#print axioms actualRRNegativeOrderedMap_inclusion
#print axioms actualRRNegativeOrderedMap_unit_tmul
#print axioms actualRRPositiveOrderedMap_inclusion
#print axioms actualRRPositiveOrderedMap_unit_three_sections
end ArithCoh.Faltings.RiemannRochConstruction
