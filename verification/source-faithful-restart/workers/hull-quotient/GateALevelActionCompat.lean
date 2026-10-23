import GateALevelRootCover
import GateANodeCuspRootShift

/-!
# Gate A (source binding): level-compatibility of the `μ_N` action and of the chain-shift lift

On the actual node root algebras `A_N[t]/(t^N - θ_i)` (level `N`, constants `R`, node parameter
`q_R`) and `A_M[t]/(t^M - θ_i)` (level `M = k N`, constants `S`, `φ(q_R) = q_S^k`), the
level map is the power lift `t_N ↦ t_M^k` over `x ↦ x^k`, `y ↦ y^k` (`powLift` of
`nodeLevelMap`, well defined by `nodeLevelMap_nodeCoeff`).

This module proves:
* `powLift_rootAction` / `nodeLevel_action`: the level map intertwines the geometric `μ_N`
  cover action of `ζ` with the `μ_M` action of any `ζ'` with `ζ'^k = φ ζ` (the source
  compatibility of `μ_M → μ_N`, `ζ' ↦ ζ'^k`);
* `powLift_baseLift` / `nodeLevel_shift`: the level map intertwines the level-`N` chain-shift
  lift `t_i ↦ v t_{i+1}` (`v^N = -1`) with the level-`M` lift for any `v'` with `v'^k = φ v`
  (then automatically `v'^M = -1`, `levelShiftRoot`).

So the two families of automorphisms (the geometric `μ_N` action, and the chain-shift lift,
which is the translation part of the theta/Kummer action) form compatible systems along the
same level maps used for the glued covers. SCOPE: ring-level node data; this does NOT identify
the shift lift with EtTh's theta action on `R_N` nor construct `JointNativeAt`.
-/

noncomputable section

open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries Polynomial

universe u

namespace Iut.SourceFaithful.GateALevelActionCompat

open GateACuspRootAlgebra GateACuspRootSymmetry GateANodeCuspRoot GateANodeCuspTheta
  GateANodeCuspRootShift GateALevelNodeMap GateALevelRootCover

section Generic

variable {A A' : Type u} [CommRing A] [CommRing A'] {N M : ℕ} (k : ℕ)

/-- The power lift intertwines the root-of-unity actions `ζ` and `ζ'` when `ζ'^k = σ ζ`. -/
theorem powLift_rootAction {θ : A} {θ' : A'} (σ : A →+* A') (hθ : σ θ = θ') (hM : k * N = M)
    (ζ : A) (hζ : ζ ^ N = 1) (ζ' : A') (hζ' : ζ' ^ M = 1) (hk : ζ' ^ k = σ ζ) :
    (powLift k σ hθ hM).comp (rootActionHom θ N ζ hζ) =
      (rootActionHom θ' M ζ' hζ').comp (powLift k σ hθ hM) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp only [RingHom.comp_apply, rootActionHom_of, powLift_of]
  · simp only [RingHom.comp_apply, rootActionHom_root, map_mul, powLift_of, powLift_root,
      map_pow, mul_pow, ← hk]

/-- The power lift intertwines two base lifts `t ↦ v t` and `t ↦ v' t` covering ring maps
`τ`, `τ'` with `σ ∘ τ = τ' ∘ σ`, when `v'^k = σ' v` (`σ'` the second level map). -/
theorem powLift_baseLift {θ₁ θ₂ : A} {θ₁' θ₂' : A'} (σ₁ σ₂ : A →+* A') (h₁ : σ₁ θ₁ = θ₁')
    (h₂ : σ₂ θ₂ = θ₂') (hM : k * N = M) (τ : A →+* A) (τ' : A' →+* A')
    (hτ : σ₂.comp τ = τ'.comp σ₁) (v : A) (hv : τ θ₁ = v ^ N * θ₂) (v' : A')
    (hv' : τ' θ₁' = v' ^ M * θ₂') (hk : v' ^ k = σ₂ v) :
    (powLift k σ₂ h₂ hM).comp (baseLift τ v hv) =
      (baseLift τ' v' hv').comp (powLift k σ₁ h₁ hM) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    have := congrArg (fun f => f a) hτ
    simp only [RingHom.comp_apply] at this
    simp only [RingHom.comp_apply, baseLift_of, powLift_of, this]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, powLift_of, powLift_root,
      map_pow, mul_pow, ← hk]

end Generic

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J) (qR : R) (qS : S) (k : ℕ)
  (hq : φ qR = qS ^ k) (hqR : qR ∈ I) (hqS : qS ∈ J) {N : ℕ} (hN : 0 < N) (hkN : 0 < k * N)

/-- **The node level map of root algebras** `A_R[t]/(t^N - θ_i) → A_S[t]/(t^{kN} - θ_i)`,
`t ↦ t^k`. -/
def nodeLevelRoot (i : ℤ) :
    NodeRootAlg R I qR hqR hN i →+* NodeRootAlg S J qS hqS hkN i :=
  powLift k (nodeLevelMap I J φ hφ qR qS k hq)
    (nodeLevelMap_nodeCoeff I J φ hφ qR qS k hq hqR hqS hN hkN i) rfl

/-- **The level map intertwines the geometric `μ_N` and `μ_{kN}` actions** (`ζ'^k = φ ζ`). -/
theorem nodeLevel_action (i : ℤ) (ζ : R) (hζ : ζ ^ N = 1) (ζ' : S) (hζ' : ζ' ^ (k * N) = 1)
    (hk : ζ' ^ k = φ ζ) :
    (nodeLevelRoot I J φ hφ qR qS k hq hqR hqS hN hkN i).comp
        (rootActionHom (nodeCoeff R I qR hqR hN i) N (algebraMap R _ ζ)
          (by rw [← map_pow, hζ, map_one])) =
      (rootActionHom (nodeCoeff S J qS hqS hkN i) (k * N) (algebraMap S _ ζ')
          (by rw [← map_pow, hζ', map_one])).comp
        (nodeLevelRoot I J φ hφ qR qS k hq hqR hqS hN hkN i) :=
  powLift_rootAction k _ _ rfl _ _ _ _ (by
    rw [← map_pow, hk, nodeLevelMap_algebraMap])

omit [IsNoetherianRing R] [IsNoetherianRing S] in
/-- A compatible shift root at the higher level is again an admissible shift root. -/
theorem levelShiftRoot (v : R) (hv : v ^ N = -1) (v' : S) (hk : v' ^ k = φ v) :
    v' ^ (k * N) = -1 := by
  rw [pow_mul, hk, ← map_pow, hv, map_neg, map_one]

/-- **The level map intertwines the chain-shift lifts** `t_i ↦ v t_{i+1}` at level `N` and
`t_i ↦ v' t_{i+1}` at level `kN`, for `v'^k = φ v`. -/
theorem nodeLevel_shift (i : ℤ) (v : R) (hv : v ^ N = -1) (v' : S) (hk : v' ^ k = φ v) :
    (nodeLevelRoot I J φ hφ qR qS k hq hqR hqS hN hkN (i + 1)).comp
        (nodeShift R I qR hqR hN v hv i) =
      (nodeShift S J qS hqS hkN v' (levelShiftRoot φ k v hv v' hk) i).comp
        (nodeLevelRoot I J φ hφ qR qS k hq hqR hqS hN hkN i) :=
  powLift_baseLift k _ _ _ _ rfl _ _ (by ext; simp) _ _ _ _ (by
    rw [← map_pow, hk, nodeLevelMap_algebraMap])

end Iut.SourceFaithful.GateALevelActionCompat

#print axioms Iut.SourceFaithful.GateALevelActionCompat.nodeLevel_action
#print axioms Iut.SourceFaithful.GateALevelActionCompat.nodeLevel_shift
