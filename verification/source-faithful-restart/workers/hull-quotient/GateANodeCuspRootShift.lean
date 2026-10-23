import GateACuspRootSymmetry
import GateANodeCuspRoot
/-!
# Gate A3: the chain-shift lift on the ACTUAL node root algebras

On the actual inversion-glued root chain all nodes carry the same completed ring
`annulusAlgebra R I q`, and the signed cusp theta coefficients satisfy
`θ_{i+1} = -θ_i` (`nodeCoeff_succ`). Hence, for any `v` in the base with `v^N = -1`
(for instance `v = -1` when `N` is odd, `oddShiftRoot`), the chain shift `i ↦ i+1` lifts to the
local root algebras, `t_i ↦ v · t_{i+1}` (`nodeShift`), via the abstract `baseLift`.

Proved on the actual node/overlap rings with the actual forward map `overlapQuotHom` and the
ORIGINAL inversion `backwardMap`:
* `nodeShift_forward`, `nodeShift_backward`: the shift lift commutes with BOTH restrictions to the
  overlap root algebras (the overlap shift is the lift of the identity of the overlap ring);
* `nodeShift_action`: the shift lift commutes with the `μ_N` cover action of the base;
* `nodeShift_choice`: two choices `v, ζ v` of the shift root differ exactly by the cover action
  of `ζ` — the lift of the shift is unique up to `μ_N`;
* `nodeShift_root_pow`: on the graded piece `t^k` the shift acts by `v^k`.

SCOPE: ring-level data on the actual chain. This does NOT identify the shift lift with EtTh's
theta action on `R_N`, does not glue `R_N`, and does not compare with the pinned tempered model.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANodeCuspRootShift
open GateACuspRootAlgebra GateACuspRootSymmetry GateANodeCuspRoot GateANodeCuspTheta
  GateANodePolynomialBackward

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
  (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- Adjacent signed cusp coefficients differ by a sign. -/
theorem nodeCoeff_succ (i : ℤ) :
    nodeCoeff R I q hq hN (i + 1) = -nodeCoeff R I q hq hN i := by
  rw [nodeCoeff, nodeCoeff, sgn_succ]
  push_cast
  ring

/-- The shift law `θ_i = v^N · θ_{i+1}` for `v^N = -1`. -/
theorem nodeCoeff_shift (v : R) (hv : v ^ N = -1) (i : ℤ) :
    (RingHom.id _) (nodeCoeff R I q hq hN i) =
      (algebraMap R (annulusAlgebra R I q) v) ^ N * nodeCoeff R I q hq hN (i + 1) := by
  rw [nodeCoeff_succ, ← map_pow, hv, map_neg, map_one, RingHom.id_apply]
  ring

omit [IsNoetherianRing R] in
/-- For odd `N`, `v = -1` is an admissible shift root. -/
theorem oddShiftRoot (hodd : Odd N) : (-1 : R) ^ N = -1 :=
  hodd.neg_one_pow

/-- **The chain-shift lift** `NodeRootAlg i → NodeRootAlg (i+1)`, `t_i ↦ v t_{i+1}`. -/
def nodeShift (v : R) (hv : v ^ N = -1) (i : ℤ) :
    NodeRootAlg R I q hq hN i →+* NodeRootAlg R I q hq hN (i + 1) :=
  baseLift (RingHom.id _) (algebraMap R _ v) (nodeCoeff_shift R I q hq hN v hv i)

theorem nodeShift_root (v : R) (hv : v ^ N = -1) (i : ℤ) :
    nodeShift R I q hq hN v hv i (AdjoinRoot.root _) =
      AdjoinRoot.of _ (algebraMap R _ v) * AdjoinRoot.root _ :=
  baseLift_root _ _ _

/-- The shift law on the overlap coefficients. -/
theorem overlapCoeff_shift (v : R) (hv : v ^ N = -1) (i : ℤ) :
    (RingHom.id _) (overlapQuotHom R I q (IsNoetherian.noetherian I) (nodeCoeff R I q hq hN i)) =
      (algebraMap R (RestrictedLaurentSeries R I) v) ^ N *
        overlapQuotHom R I q (IsNoetherian.noetherian I) (nodeCoeff R I q hq hN (i + 1)) := by
  have h := congrArg (overlapQuotHom R I q (IsNoetherian.noetherian I))
    (nodeCoeff_shift R I q hq hN v hv i)
  rw [RingHom.id_apply] at h
  rw [RingHom.id_apply, h, map_mul, map_pow, overlapQuotHom_algebraMap]

/-- The shift lift on the overlap root algebras (lift of the identity of the overlap ring). -/
def overlapShift (v : R) (hv : v ^ N = -1) (i : ℤ) :=
  baseLift (RingHom.id _) (algebraMap R (RestrictedLaurentSeries R I) v)
    (overlapCoeff_shift R I q hq hN v hv i)

/-- **The shift lift commutes with the forward restriction.** -/
theorem nodeShift_forward (v : R) (hv : v ^ N = -1) (i : ℤ) :
    (nodeForwardRoot R I q hq hN (i + 1)).comp (nodeShift R I q hq hN v hv i) =
      (overlapShift R I q hq hN v hv i).comp (nodeForwardRoot R I q hq hN i) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [nodeForwardRoot, nodeShift, overlapShift, baseLift_of, forwardRoot_of]
  · simp only [nodeForwardRoot, nodeShift, overlapShift, RingHom.comp_apply, baseLift_root,
      map_mul, forwardRoot_of, forwardRoot_root, overlapQuotHom_algebraMap]

/-- **The shift lift commutes with the backward (original inversion) restriction.** -/
theorem nodeShift_backward (v : R) (hv : v ^ N = -1) (i : ℤ) :
    (nodeBackwardRoot R I q hq hN (i + 1)).comp (nodeShift R I q hq hN v hv (i + 1)) =
      (overlapShift R I q hq hN v hv i).comp (nodeBackwardRoot R I q hq hN i) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [nodeBackwardRoot, nodeShift, overlapShift, baseLift_of, backwardRoot_of]
  · have hb : ∀ a, overlapShift R I q hq hN v hv i (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
      fun a => baseLift_of _ _ _ a
    have hr : overlapShift R I q hq hN v hv i (AdjoinRoot.root _) =
        AdjoinRoot.of _ (algebraMap R (RestrictedLaurentSeries R I) v) * AdjoinRoot.root _ :=
      baseLift_root _ _ _
    simp only [nodeBackwardRoot, nodeShift, RingHom.comp_apply, baseLift_root,
      map_mul, backwardRoot_of, backwardRoot_root, backwardMap_algebraMap, hb, hr]
    ring

/-- **The shift lift commutes with the `μ_N` cover action of the base.** -/
theorem nodeShift_action (v : R) (hv : v ^ N = -1) (i : ℤ) (ζ : R) (hζ : ζ ^ N = 1) :
    (nodeShift R I q hq hN v hv i).comp
        (rootActionHom (nodeCoeff R I q hq hN i) N (algebraMap R _ ζ)
          (by rw [← map_pow, hζ, map_one])) =
      (rootActionHom (nodeCoeff R I q hq hN (i + 1)) N (algebraMap R _ ζ)
          (by rw [← map_pow, hζ, map_one])).comp (nodeShift R I q hq hN v hv i) :=
  baseLift_action _ _ _ _ _

/-- **Uniqueness up to `μ_N`**: replacing the shift root `v` by `ζ v` (`ζ^N = 1`) changes the
shift lift exactly by the cover action of `ζ`. -/
theorem nodeShift_choice (v : R) (hv : v ^ N = -1) (ζ : R) (hζ : ζ ^ N = 1) (i : ℤ) :
    nodeShift R I q hq hN (ζ * v) (by rw [mul_pow, hζ, one_mul, hv]) i =
      (rootActionHom (nodeCoeff R I q hq hN (i + 1)) N (algebraMap R _ ζ)
          (by rw [← map_pow, hζ, map_one])).comp (nodeShift R I q hq hN v hv i) := by
  rw [nodeShift, nodeShift, ← baseLift_eq_action_comp]
  congr 1
  rw [map_mul]

/-- On the graded piece `t^k` the shift acts by `v^k`. -/
theorem nodeShift_root_pow (v : R) (hv : v ^ N = -1) (i : ℤ) (k : ℕ) :
    nodeShift R I q hq hN v hv i (AdjoinRoot.root _ ^ k) =
      AdjoinRoot.of _ (algebraMap R _ v ^ k) * AdjoinRoot.root _ ^ k :=
  baseLift_root_pow _ _ _ k

end Iut.SourceFaithful.GateANodeCuspRootShift
#print axioms Iut.SourceFaithful.GateANodeCuspRootShift.nodeShift
#print axioms Iut.SourceFaithful.GateANodeCuspRootShift.nodeShift_forward
#print axioms Iut.SourceFaithful.GateANodeCuspRootShift.nodeShift_backward
#print axioms Iut.SourceFaithful.GateANodeCuspRootShift.nodeShift_action
#print axioms Iut.SourceFaithful.GateANodeCuspRootShift.nodeShift_choice
#print axioms Iut.SourceFaithful.GateANodeCuspRootShift.nodeShift_root_pow
