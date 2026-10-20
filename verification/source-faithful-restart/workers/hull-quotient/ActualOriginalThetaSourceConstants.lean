import SourceThetaDataCarrier
import ActualThetaNativeEvaluationBinding

/-!
# The ORIGINAL source double-cover constant field is already native

EtTh p12 defines K_N=K(zeta_N,q_X^(1/N)); Cor2.18 assumes K=Kdd=K_2.
This ordinary source hypothesis is derived on the SAME original datum:
every original q-root z has z^(2ell)=q_X, so z^ell is an ACTUAL square
root in its original completion. ALL ambient square-root choices therefore
belong to the SAME completionImage. Roots of unity of order2 already lie
in that native field. Its literal adjoin with these roots is unchanged.
This identifies constants only, not the doubled cover H or canonical eta.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaSourceConstants
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualThetaNativeEvaluationBinding
open ActualNativeKummerTwist ActualInitialThetaGaussianPilot ActualLocalFieldRealization
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D)
variable (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))

/-- The original q-half for ANY of the original whole q-root fiber. -/
def qHalf (z : rootFiber D htwo (D.V.sectFin w)) : (K h27 D w)ˣ := z.val ^ D.ℓ

include hb in
/-- Exact SAME Tate parameter, without introducing another isogenous period. -/
theorem qHalf_sq (z : rootFiber D htwo (D.V.sectFin w)) :
    qHalf h27 D htwo w z ^ 2 = (localTate h27 D w hw).t.q := by
  rw [qHalf,← pow_mul,show D.ℓ * 2 = 2 * D.ℓ by omega]
  exact original_root_power h27 D htwo w hw hb z

/-- The actual native ambient q-parameter in the fixed algebraic closure. -/
def ambientQ : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) :=
  completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
    ((localTate h27 D w hw).t.q : K h27 D w)

/-- The actual native embedding of the original half-period, before quotients. -/
def ambientHalf (z : rootFiber D htwo (D.V.sectFin w)) :
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) :=
  completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
    ((qHalf h27 D htwo w z) : K h27 D w)

include hb in
/-- Native embedding respects the literal source square-root equation. -/
theorem ambientHalf_sq (z : rootFiber D htwo (D.V.sectFin w)) :
    ambientHalf h27 D htwo w z ^ 2 = ambientQ h27 D w hw := by
  rw [ambientHalf,ambientQ,← map_pow]
  exact congrArg (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w))
    (congrArg (fun a : (K h27 D w)ˣ => a.val) (qHalf_sq h27 D htwo w hw hb z))

include hb in
/-- EVERY square root lies in the SAME native field, not just the chosen one. -/
theorem squareRoot_mem_native
    (z : rootFiber D htwo (D.V.sectFin w))
    (x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w))
    (hx : x ^ 2 = ambientQ h27 D w hw) :
    x ∈ ActualNonarchPrimeStrip.localField D w := by
  have hs : x ^ 2 = ambientHalf h27 D htwo w z ^ 2 :=
    hx.trans (ambientHalf_sq h27 D htwo w hw hb z).symm
  have hh : ambientHalf h27 D htwo w z ∈ ActualNonarchPrimeStrip.localField D w :=
    ⟨((qHalf h27 D htwo w z) : K h27 D w),rfl⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h.symm ▸ hh
  · rw [h]
    exact (ActualNonarchPrimeStrip.localField D w).neg_mem hh

/-- Literal original K_2 inside the SAME fixed closure, retaining ALL root choices.
The order2 roots of unity are already in every characteristic-zero field. -/
def doubleConstants : IntermediateField ℚ_[ActualNonarchPrimeStrip.prime D w]
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  IntermediateField.adjoin ℚ_[ActualNonarchPrimeStrip.prime D w]
    ((ActualNonarchPrimeStrip.localField D w : Set _) ∪
      {x | x ^ 2 = ambientQ h27 D w hw})

include hb in
/-- The source K=Kdd hypothesis is now an actual original-field equality. -/
theorem doubleConstants_eq_native (z : rootFiber D htwo (D.V.sectFin w)) :
    doubleConstants h27 D w hw = ActualNonarchPrimeStrip.localField D w := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x (hx | hx)
    · exact hx
    · exact squareRoot_mem_native h27 D htwo w hw hb z x hx
  · intro x hx
    exact IntermediateField.subset_adjoin _ _ (Or.inl hx)

end Iut.SourceFaithful.ActualOriginalThetaSourceConstants

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.qHalf
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.qHalf_sq
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.ambientQ
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.ambientHalf
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.ambientHalf_sq
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.squareRoot_mem_native
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.doubleConstants
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceConstants.doubleConstants_eq_native
