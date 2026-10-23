import GateACuspRootAlgebra
import GateANodeCuspCoeff
import ActualNativeTateBase
/-!
# Gate A3: local `N`-th root algebras of the cusp theta section on the ACTUAL nodes

Specializes `GateACuspRootAlgebra` to the genuine completed node ring `annulusAlgebra R I q`
and the genuine completed overlap ring `RestrictedLaurentSeries R I`, with the actual forward
map `overlapQuotHom` and the actual backward (ORIGINAL inversion) map `backwardMap`.

The node coefficient on node `i` is the signed cusp theta element
`θ_i = (-1)^i · nodeCuspTheta` (with `M = N` cusps per component), and the transition law
`overlapQuotHom θ_i = T^N · backwardMap θ_{i+1}` (`nodeCoeff_transition`) is derived from the
checked `GateANodeCuspTheta.nodeCuspTheta_transition`. Consequently
* the local root algebras `A[t]/(t^N - θ_i)` (no unit assumption) restrict to the SAME overlap
  root algebra from both adjacent nodes (`nodeForwardRoot`, `nodeBackwardRoot`), with the root
  relation `t_i = T · t_{i+1}` (`node_root_relation`) and an overlap ring isomorphism
  (`nodeRootTransition`);
* every `N`-th root of unity `ζ` of the base acts by `t ↦ ζ t` on every local root algebra,
  compatibly with both restrictions (`node_forward_action`, `node_backward_action`).

The final section specializes to the ORIGINAL integer base and the ORIGINAL prescribed root
parameter. SCOPE: local ring-level data of the root cover; the glued formal scheme, its
comparison with EtTh's `R_N`, and the second (theta/Kummer) action are NOT constructed here.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANodeCuspRoot
open GateACuspRootAlgebra GateANodeCuspTheta GateANodePolynomialBackward

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
  (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- The local root algebra of node `i`. -/
abbrev NodeRootAlg (i : ℤ) := RootAlg (nodeCoeff R I q hq hN i) N

/-- Forward restriction of node `i`'s root algebra to the overlap root algebra. -/
def nodeForwardRoot (i : ℤ) :=
  forwardRoot (overlapQuotHom R I q (IsNoetherian.noetherian I)) (nodeCoeff R I q hq hN i) N

/-- Backward restriction of node `(i+1)`'s root algebra to the SAME overlap root algebra. -/
def nodeBackwardRoot (i : ℤ) :=
  backwardRoot (nodeCoeff_transition R I q hq hN i)

/-- **Root relation on the overlap**: `t_i = T · t_{i+1}`. -/
theorem node_root_relation (i : ℤ) :
    nodeForwardRoot R I q hq hN i (AdjoinRoot.root _) =
      AdjoinRoot.of _ (X R I 1) * nodeBackwardRoot R I q hq hN i (AdjoinRoot.root _) :=
  forwardRoot_root_eq (nodeCoeff_transition R I q hq hN i)

/-- The overlap ring isomorphism between the two restricted root algebras. -/
def nodeRootTransition (i : ℤ) :=
  rootTransition (nodeCoeff_transition R I q hq hN i)

theorem nodeBackwardRoot_eq (i : ℤ) :
    nodeBackwardRoot R I q hq hN i =
      (transitionHom (nodeCoeff_transition R I q hq hN i)).comp
        (forwardRoot (backwardMap R I q (IsNoetherian.noetherian I))
          (nodeCoeff R I q hq hN (i + 1)) N) :=
  backwardRoot_eq _

/-- `N`-th roots of unity of the base act on every node root algebra. -/
def nodeRootAction (i : ℤ) (ζ : Rˣ) (hζ : (ζ : R) ^ N = 1) :
    NodeRootAlg R I q hq hN i ≃+* NodeRootAlg R I q hq hN i :=
  rootAction (nodeCoeff R I q hq hN i) N (Units.map (algebraMap R (annulusAlgebra R I q)) ζ)
    (by rw [Units.coe_map, MonoidHom.coe_coe, ← map_pow, hζ, map_one])

/-- **Equivariance of the forward restriction.** -/
theorem node_forward_action (i : ℤ) (ζ : R) (hζ : ζ ^ N = 1) :
    (nodeForwardRoot R I q hq hN i).comp
        (rootActionHom (nodeCoeff R I q hq hN i) N (algebraMap R _ ζ)
          (by rw [← map_pow, hζ, map_one])) =
      (rootActionHom _ N (algebraMap R (RestrictedLaurentSeries R I) ζ)
          (by rw [← map_pow, hζ, map_one])).comp
        (nodeForwardRoot R I q hq hN i) := by
  have h := forwardRoot_action (f := overlapQuotHom R I q (IsNoetherian.noetherian I))
    (θ := nodeCoeff R I q hq hN i) (N := N) (algebraMap R _ ζ) (by rw [← map_pow, hζ, map_one])
  simp only [overlapQuotHom_algebraMap] at h
  exact h

/-- **Equivariance of the backward restriction.** -/
theorem node_backward_action (i : ℤ) (ζ : R) (hζ : ζ ^ N = 1) :
    (nodeBackwardRoot R I q hq hN i).comp
        (rootActionHom (nodeCoeff R I q hq hN (i + 1)) N (algebraMap R _ ζ)
          (by rw [← map_pow, hζ, map_one])) =
      (rootActionHom _ N (algebraMap R (RestrictedLaurentSeries R I) ζ)
          (by rw [← map_pow, hζ, map_one])).comp
        (nodeBackwardRoot R I q hq hN i) := by
  have h := backwardRoot_action (nodeCoeff_transition R I q hq hN i) (algebraMap R _ ζ)
    (by rw [← map_pow, hζ, map_one])
    (by rw [overlapQuotHom_algebraMap, backwardMap_algebraMap])
  simp only [overlapQuotHom_algebraMap] at h
  exact h

section Original
open NumberField Iut.LocalConstruct ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The local root algebra of the cusp theta section on node `i` of the ORIGINAL root chain
(original integer base, original prescribed root parameter). -/
abbrev OriginalNodeRootAlg (hN : 0 < N) (i : ℤ) :=
  NodeRootAlg (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) hN i

/-- The original root relation `t_i = T · t_{i+1}` on the actual overlap. -/
theorem original_root_relation (hN : 0 < N) (i : ℤ) :
    nodeForwardRoot (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (parameter_mem D w htwo hw) hN i (AdjoinRoot.root _) =
      AdjoinRoot.of _ (X (Integers D w) (maximalIdeal D w) 1) *
        nodeBackwardRoot (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (parameter_mem D w htwo hw) hN i (AdjoinRoot.root _) :=
  node_root_relation _ _ _ _ hN i
end Original

end Iut.SourceFaithful.GateANodeCuspRoot
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.nodeCoeff_transition
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.node_root_relation
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.nodeRootTransition
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.node_forward_action
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.node_backward_action
#print axioms Iut.SourceFaithful.GateANodeCuspRoot.original_root_relation
