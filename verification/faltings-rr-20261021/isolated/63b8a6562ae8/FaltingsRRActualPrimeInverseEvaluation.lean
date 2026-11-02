import FaltingsRRActualSignedDivisorLines
import RequestProject.SerreLambda.LineInverseFrames
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

/-- The two existing inverse cocycles are identical on the SAME original
ideal frames. The reverse-transition restriction is the only difference. -/
private theorem actualRRPrimeInverseCocycle_eq (p : (actualLines% actualRRPrime) C) :
    let c := commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    cocycleInv c.cocG = inverseLineFrameCocycle c.U c.B := by
  dsimp only
  let c := commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  have ht : (cocycleInv c.cocG).transition =
      (inverseLineFrameCocycle c.U c.B).transition := by
    funext i j
    exact lineTransition_res (c.B j) (c.B i) (c.U j ⊓ c.U i)
      (c.U i ⊓ c.U j) inf_le_left inf_le_right
      (le_of_eq (inf_comm (c.U i) (c.U j)))
  have hext : ∀ a b : ChartCocycle c.U, a.transition = b.transition → a = b := by
    rintro ⟨a, ha, hca⟩ ⟨b, hb, hcb⟩ h
    cases h
    rfl
  exact hext _ _ ht

/-- The checked O(p) is transported only by that identical original
cocycle, rather than replaced with an independently chosen inverse line. -/
private def actualRRPrimeSameFrameInverseIso (p : (actualLines% actualRRPrime) C) :
    let c := commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    (actualLines% actualRRPrimePositive) C hregular hdim p ≅ lineInverseOfFrames c.U c.B := by
  let c := commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  exact eqToIso (congrArg (chartModule c.U)
    (actualRRPrimeInverseCocycle_eq C hregular hdim p))

/-- The ACTUAL previously checked O(-p) ⊗ O(p) evaluation is normalized by
multiplication in its own original common frames, with no arbitrary unit.
This is the exact compatibility needed before transporting any Green norm. -/
private theorem actualRRPrimeNegativePositiveIso_section_coordinates
    (p : (actualLines% actualRRPrime) C) (i : C.X) (W : C.X.Opens)
    (hW : W ≤ (commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)).U i)
    (a : Γ((actualLines% actualRRPrimeNegative) C p, W))
    (b : Γ((actualLines% actualRRPrimePositive) C hregular hdim p, W)) :
    let c := commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom.app W
      (sheafTensorSection ((actualLines% actualRRPrimeNegative) C p)
        ((actualLines% actualRRPrimePositive) C hregular hdim p) W (a ⊗ₜ[Γ(C.X, W)] b)) =
      (c.B i).e W hW a * chartSections (cocycleInv c.cocG) i hW b := by
  let c := commonFrames ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  let hg : ∀ i j,
      (lineFrameCocycle c.U (fun i => unitFrame (c.U i))).transition i j =
        c.cocG.transition i j * (cocycleInv c.cocG).transition i j := by
    intro i j
    rw [unitFrameCocycle_transition, cocycle_mul_inv_transition]
  change (lineFrameIso c.U (fun i => unitFrame (c.U i)) c.iSup_eq_top).hom.app W
    ((chartTensorIso hg c.iSup_eq_top).hom.app W
      ((sheafTensorMap (lineFrameIso c.U c.B c.iSup_eq_top).inv
        (𝟙 c.invG)).app W
          (sheafTensorSection ((actualLines% actualRRPrimeNegative) C p) c.invG W
            (a ⊗ₜ[Γ(C.X, W)] b)))) = _
  rw [sheafTensorSection_map]
  change (lineFrameIso c.U (fun i => unitFrame (c.U i)) c.iSup_eq_top).hom.app W
    ((chartTensorIso (g := c.cocG) (g' := cocycleInv c.cocG) hg c.iSup_eq_top).hom.app W
      (sheafTensorSection (chartModule c.U c.cocG)
        (chartModule c.U (cocycleInv c.cocG)) W
        ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a ⊗ₜ[Γ(C.X, W)] b))) = _
  rw [chartTensorIso_section (g := c.cocG) (g' := cocycleInv c.cocG)
    hg c.iSup_eq_top W ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a) b]
  have hc := lineFrameMap_coordinates c.U (fun i => unitFrame (c.U i))
    c.iSup_eq_top i W hW
    (chartSecMul hg ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a) b)
  change (lineFrameIso c.U (fun i => unitFrame (c.U i)) c.iSup_eq_top).hom.app W
      (chartSecMul hg ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a) b) =
    chartSections (lineFrameCocycle c.U (fun i => unitFrame (c.U i))) i hW
      (chartSecMul hg ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a) b) at hc
  rw [hc]
  change resO (le_inf le_rfl hW)
      (((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a).1 i * b.1 i) = _
  rw [map_mul]
  change chartSections c.cocG i hW
      ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a) *
      chartSections (cocycleInv c.cocG) i hW b = _
  rw [lineFrameIso_inv_coordinates]

#print axioms actualRRPrimeInverseCocycle_eq
#print axioms actualRRPrimeSameFrameInverseIso
#print axioms actualRRPrimeNegativePositiveIso_section_coordinates

end ArithCoh.Faltings.RiemannRochConstruction
