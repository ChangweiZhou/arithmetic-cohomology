import FaltingsRRActualPrimeInverseEvaluation
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorKernelMap

/-! Source-only local readback of the SAME actual-prime cancellation.
No generic associator theorem, metric premise, or new signed family. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "originalKernel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorKernelMap
    (`ArithCoh.Archimedean.ThetaFamily ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (M : C.X.Modules) (hM : LocallyRankOne M)

local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "Pₚ" => (actualLines% actualRRPrimePositive) C hregular hdim p
local notation "hIₚ" => (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hPₚ" => (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "ιₚ" => (actualLines% actualRRPrimeImmersion) C p

local instance actualPrimeClosed : IsClosedImmersion (ιₚ) :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p

/-- The already chosen cover inside the actual associator, not new data. -/
private def actualRRPositiveCancellationCover (t : C.X) : C.X.Opens :=
  (commonFrames (Iₚ) (Pₚ) (hIₚ) (hPₚ)).U t ⊓
    (localFrames_of_locallyRankOne M hM t).choose

/-- The literal positive cancellation of the fixed original prime factors. -/
private def actualRRPositiveCancellation :
    twistDown (ιₚ) (sheafTensor (Pₚ) M) ≅ M :=
  (ArithCoh.DRR.Divisor.twistDownIdealTensorIso (ιₚ) (sheafTensor (Pₚ) M)
    (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM)).symm ≪≫
  (ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso
    (Iₚ) (Pₚ) M (hIₚ) (hPₚ) hM).symm ≪≫
  sheafTensorIso ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p)
    (Iso.refl M) ≪≫ sheafTensorLeftUnitIso M

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_POSITIVE_CANCEL: map defined"

/-- Local three-section multiplication for that SAME cancellation, on its
original refinement and original evaluation frame. No norm is assumed. -/
private theorem actualRRPositiveCancellation_section_coordinates
    (j t : C.X) (W : C.X.Opens)
    (hW : W ≤ (commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)).U j)
    (hWV : W ≤ actualRRPositiveCancellationCover C hregular hdim p M hM t)
    (x : Γ(Iₚ, W)) (y : Γ(Pₚ, W)) (z : Γ(M, W)) :
    (actualRRPositiveCancellation C hregular hdim p M hM).hom.app W
      ((ArithCoh.DRR.Divisor.twistDownIdealTensorIso (ιₚ) (sheafTensor (Pₚ) M)
        (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM)).hom.app W
          (sheafTensorSection (Iₚ) (sheafTensor (Pₚ) M) W
            (x ⊗ₜ[Γ(C.X,W)] sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z)))) =
      (((commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)).B j).e W hW x *
        chartSections (cocycleInv (commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)).cocG)
          j hW y) • z := by
  let c := commonFrames (Iₚ) (Pₚ) (hIₚ) (hPₚ)
  let hframes := localFrames_of_locallyRankOne M hM
  let V : C.X → C.X.Opens := fun t => c.U t ⊓ (hframes t).choose
  have hV : (⨆ t, V t) = ⊤ := by
    apply top_unique
    intro t _
    exact Opens.mem_iSup.mpr ⟨t, c.mem t, (hframes t).choose_spec.1⟩
  let F : ∀ t, ModuleTrivialOn (Iₚ) (V t) := fun t => (c.A t).mono inf_le_left
  let G : ∀ t, ModuleTrivialOn (Pₚ) (V t) := fun t => (c.B t).mono inf_le_left
  let H : ∀ t, ModuleTrivialOn M (V t) := fun t =>
    (hframes t).choose_spec.2.some.mono inf_le_right
  let f := lineFrameIso V F hV
  let g := lineFrameIso V G hV
  let h := lineFrameIso V H hV
  let a := lineFrameCocycle V F
  let b := lineFrameCocycle V G
  let d := lineFrameCocycle V H
  let ab := productChartCocycle a b
  let bd := productChartCocycle b d
  let abd := productChartCocycle ab d
  let left : sheafTensor (sheafTensor (Iₚ) (Pₚ)) M ≅ chartModule V abd :=
    sheafTensorIso (sheafTensorIso f.symm g.symm ≪≫
      chartTensorIso (g'' := ab) (fun _ _ => rfl) hV) h.symm ≪≫
      chartTensorIso (g'' := abd) (fun _ _ => rfl) hV
  let right : sheafTensor (Iₚ) (sheafTensor (Pₚ) M) ≅ chartModule V abd :=
    sheafTensorIso f.symm (sheafTensorIso g.symm h.symm ≪≫
      chartTensorIso (g'' := bd) (fun _ _ => rfl) hV) ≪≫
      chartTensorIso (g'' := abd) (fun i j => by
        change (a.transition i j * b.transition i j) * d.transition i j =
          a.transition i j * (b.transition i j * d.transition i j)
        exact mul_assoc _ _ _) hV
  have hWV' : W ≤ V t := hWV
  let l := sheafTensorSection (sheafTensor (Iₚ) (Pₚ)) M W
    (sheafTensorSection (Iₚ) (Pₚ) W (x ⊗ₜ[Γ(C.X,W)] y) ⊗ₜ[Γ(C.X,W)] z)
  let r := sheafTensorSection (Iₚ) (sheafTensor (Pₚ) M) W
    (x ⊗ₜ[Γ(C.X,W)] sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z))
  have hleft : chartSections abd t hWV' (left.hom.app W l) =
      ((F t).e W hWV' x * (G t).e W hWV' y) * (H t).e W hWV' z := by
    change chartSections abd t hWV'
      ((chartTensorIso (g'' := abd) (fun _ _ => rfl) hV).hom.app W
        ((sheafTensorMap (tensorLineFrameIso V F G hV).hom h.inv).app W
          (sheafTensorSection (sheafTensor (Iₚ) (Pₚ)) M W
            (sheafTensorSection (Iₚ) (Pₚ) W (x ⊗ₜ[Γ(C.X,W)] y) ⊗ₜ[Γ(C.X,W)] z)))) = _
    rw [sheafTensorSection_map, chartTensorIso_section]
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
    change tensorLineCoordinate V F G hV t W hWV'
      (sheafTensorSection (Iₚ) (Pₚ) W (x ⊗ₜ[Γ(C.X,W)] y)) *
        chartSections d t hWV' ((lineFrameIso V H hV).inv.app W z) = _
    rw [tensorLineCoordinate_tmul, lineFrameIso_inv_coordinates]
  have hright : chartSections abd t hWV' (right.hom.app W r) =
      (F t).e W hWV' x * ((G t).e W hWV' y * (H t).e W hWV' z) := by
    change chartSections abd t hWV'
      ((chartTensorIso (g'' := abd) (g := a) (g' := bd)
        (fun i j => mul_assoc _ _ _) hV).hom.app W
        ((sheafTensorMap f.inv (tensorLineFrameIso V G H hV).hom).app W
          (sheafTensorSection (Iₚ) (sheafTensor (Pₚ) M) W
            (x ⊗ₜ[Γ(C.X,W)] sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z))))) = _
    rw [sheafTensorSection_map, chartTensorIso_section]
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
    change chartSections a t hWV' ((lineFrameIso V F hV).inv.app W x) *
      tensorLineCoordinate V G H hV t W hWV'
        (sheafTensorSection (Pₚ) M W (y ⊗ₜ[Γ(C.X,W)] z)) = _
    rw [tensorLineCoordinate_tmul, lineFrameIso_inv_coordinates]
  have hAssoc :
      (ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso
        (Iₚ) (Pₚ) M (hIₚ) (hPₚ) hM).inv.app W r = l := by
    change left.inv.app W (right.hom.app W r) = l
    apply (((SheafOfModules.evaluation C.X.ringCatSheaf (op W)).mapIso left).toLinearEquiv).injective
    change left.hom.app W (left.inv.app W (right.hom.app W r)) = left.hom.app W l
    have hid := congrArg (fun k : chartModule V abd ⟶ chartModule V abd =>
      k.app W (right.hom.app W r)) left.inv_hom_id
    change left.hom.app W (left.inv.app W (right.hom.app W r)) = right.hom.app W r at hid
    rw [hid]
    apply (chartSections abd t hWV').injective
    rw [hleft, hright, mul_assoc]
  let J := ArithCoh.DRR.Divisor.twistDownIdealTensorIso (ιₚ) (sheafTensor (Pₚ) M)
    (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM)
  let ε := (actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p
  have hJ := congrArg (fun k : sheafTensor (Iₚ) (sheafTensor (Pₚ) M) ⟶
      sheafTensor (Iₚ) (sheafTensor (Pₚ) M) => k.app W r) J.hom_inv_id
  change J.inv.app W (J.hom.app W r) = r at hJ
  change (sheafTensorLeftUnitIso M).hom.app W
    ((sheafTensorMap ε.hom (𝟙 M)).app W
      ((ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso
        (Iₚ) (Pₚ) M (hIₚ) (hPₚ) hM).inv.app W
          (J.inv.app W (J.hom.app W r)))) = _
  rw [hJ, hAssoc]
  change (sheafTensorLeftUnitIso M).hom.app W
    ((sheafTensorMap ε.hom (𝟙 M)).app W
      (sheafTensorSection (sheafTensor (Iₚ) (Pₚ)) M W
        (sheafTensorSection (Iₚ) (Pₚ) W (x ⊗ₜ[Γ(C.X,W)] y) ⊗ₜ[Γ(C.X,W)] z))) = _
  rw [sheafTensorSection_map]
  change (sheafTensorLeftUnitIso M).hom.app W
    (sheafTensorSection (SheafOfModules.unit C.X.ringCatSheaf) M W
      (ε.hom.app W (sheafTensorSection (Iₚ) (Pₚ) W (x ⊗ₜ[Γ(C.X,W)] y))
        ⊗ₜ[Γ(C.X,W)] z)) = _
  rw [(actualInverse% actualRRPrimeNegativePositiveIso_section_coordinates)
    C hregular hdim p j W hW x y]
  exact (originalKernel% originalKernelLeftUnit_tmul) M W _ z

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_POSITIVE_CANCEL: section readback elaborated"
#print axioms actualRRPositiveCancellation
#print axioms actualRRPositiveCancellation_section_coordinates
end ArithCoh.Faltings.RiemannRochConstruction
