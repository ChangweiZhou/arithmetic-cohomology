import ActualQuadraticThetaDivisor
import GateALevelNodeMap
import GateANodePolynomialForward

/-!
The vertical-divisor side of the actual level comparison. This is distinct
from the already checked cusp-section pullback. It computes the image of
ActualQuadraticThetaDivisor.localEquation itself under the literal power
map on the original node polynomial ring. It does not claim a glued line
pullback isomorphism, an all-N tau_N system, or a source eta class.
-/
noncomputable section
namespace Iut.SourceFaithful.GateASourceEtaDivisorLevel
open NumberField Iut.LocalConstruct ActualNativeTateBase MvPolynomial
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
variable {S : Type u} [CommRing S]

/-- The literal level substitution on the original two-coordinate polynomial node. -/
def polynomialLevel (φ : Integers D w →+* S) (k : ℕ) :
    MvPolynomial (Fin 2) (Integers D w) →+* MvPolynomial (Fin 2) S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) (fun i => MvPolynomial.X i ^ k)

/-- The actual vertical equation pulls back to the kth power of its finer-level
expression. The coefficient relation is the original node-level parameter relation,
not a theta-evaluation or action-comparison premise. -/
theorem original_localEquation_level (φ : Integers D w →+* S) (k : ℕ) (r : S)
    (hparam : φ (parameter D w htwo hw) = r ^ k) (j : ℤ) :
    polynomialLevel D w φ k (ActualQuadraticThetaDivisor.localEquation D w htwo hw j) =
      (if 0 ≤ j then
        MvPolynomial.C (r ^ (j ^ 2).toNat) * MvPolynomial.X 1 ^ (2 * j + 1).toNat
      else
        MvPolynomial.C (r ^ ((j + 1) ^ 2).toNat) *
          MvPolynomial.X 0 ^ (-(2 * j + 1)).toNat) ^ k := by
  by_cases hj : 0 ≤ j
  · simp only [ActualQuadraticThetaDivisor.localEquation, if_pos hj, polynomialLevel,
      map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply, hparam, mul_pow]
    simp only [← map_pow]
    rw [pow_right_comm r k,
      pow_right_comm (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) S) k]
  · simp only [ActualQuadraticThetaDivisor.localEquation, if_neg hj, polynomialLevel,
      map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply, hparam, mul_pow]
    simp only [← map_pow]
    rw [pow_right_comm r k,
      pow_right_comm (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) S) k]
/-- The polynomial power substitution is the restriction of the EXISTING actual
completed-node level map, not a different polynomial-only covering. -/
theorem completed_node_square [IsNoetherianRing S] (J : Ideal S) (φ : Integers D w →+* S)
    (hφ : (maximalIdeal D w).map φ ≤ J) (k : ℕ) (r : S)
    (hparam : φ (parameter D w htwo hw) = r ^ k) :
    (GateALevelNodeMap.nodeLevelMap (maximalIdeal D w) J φ hφ
      (parameter D w htwo hw) r k hparam).comp
      (GateANodePolynomialForward.nodePolynomialMap (Integers D w)
        (maximalIdeal D w) (parameter D w htwo hw)) =
    (GateANodePolynomialForward.nodePolynomialMap S J r).comp
      (polynomialLevel D w φ k) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, GateANodePolynomialForward.nodePolynomialMap,
      polynomialLevel, MvPolynomial.eval₂Hom_C]
    exact GateALevelNodeMap.nodeLevelMap_algebraMap _ _ _ _ _ _ _ _ a
  · intro i
    by_cases hi : i = 0
    · simp only [RingHom.comp_apply, GateANodePolynomialForward.nodePolynomialMap,
        polynomialLevel, MvPolynomial.eval₂Hom_X', map_pow, if_pos hi]
      exact GateALevelNodeMap.nodeLevelMap_x _ _ _ _ _ _ _ _
    · simp only [RingHom.comp_apply, GateANodePolynomialForward.nodePolynomialMap,
        polynomialLevel, MvPolynomial.eval₂Hom_X', map_pow, if_neg hi]
      exact GateALevelNodeMap.nodeLevelMap_y _ _ _ _ _ _ _ _

end Iut.SourceFaithful.GateASourceEtaDivisorLevel

#print axioms Iut.SourceFaithful.GateASourceEtaDivisorLevel.original_localEquation_level

#print axioms Iut.SourceFaithful.GateASourceEtaDivisorLevel.completed_node_square
