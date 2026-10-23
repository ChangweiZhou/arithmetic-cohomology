import GateACuspRootAlgebra
import Mathlib.RingTheory.PowerBasis

/-!
# Gate A3: symmetries and grading of the local cusp root algebras (abstract)

Continues `GateACuspRootAlgebra` (`RootAlg θ N = A[t]/(t^N - θ)`, no unit assumption on `θ`).

* **Lifting base maps** (`baseLift`): a ring map `σ : A →+* A'` with `σ θ = v^N · θ'` lifts to
  `A[t]/(t^N - θ) →+* A'[t']/(t'^N - θ')`, `t ↦ v t'`. Lifts compose (`baseLift_comp`), and any
  ring map over `σ` IS such a lift (`eq_baseLift`).
* **Lifts are unique up to the cover action**: two lifts of the same `σ` with `v₂ = ζ v₁`,
  `ζ^N = 1`, differ by the `μ_N`-action `t ↦ ζ t` (`baseLift_eq_action_comp`).
* **Commutation with the cover action** (`baseLift_action`): `lift ∘ act(ζ) = act(σ ζ) ∘ lift`.
  In particular the commutator of a lift with the cover action is the cover action of
  `σ ζ / ζ` (`baseLift_action_commutator`) — the algebraic shape of the action difference.
* **Compatibility with restriction** (`baseLift_forwardRoot`): lifts commute with the
  forward restriction to an overlap whenever the base maps commute.
* **Grading**: for `0 < N` the root algebra is free over `A` on `1, t, …, t^{N-1}`
  (`rootPowerBasis`), each `t^k` is an eigenvector of the cover action with eigenvalue `ζ^k`
  (`rootActionHom_root_pow`), and the forward/backward restrictions identify `t^k` with
  `u^k · t'^k` on the overlap (`forwardRoot_root_pow_eq`): the `k`-th graded piece transforms
  by the `k`-th power of the line's transition function.

SCOPE: abstract ring algebra. No identification with EtTh's `R_N`, its theta action, or the
canonical `H`-monodromy is claimed here.
-/

noncomputable section

namespace Iut.SourceFaithful.GateACuspRootSymmetry

open Polynomial GateACuspRootAlgebra

variable {A A' A'' B : Type*} [CommRing A] [CommRing A'] [CommRing A''] [CommRing B]

theorem root_pow_eq (θ : A) (N : ℕ) :
    (AdjoinRoot.root (X ^ N - C θ : A[X])) ^ N = AdjoinRoot.of (X ^ N - C θ : A[X]) θ := by
  have h := AdjoinRoot.eval₂_root (X ^ N - C θ : A[X])
  rw [eval₂_root_sub] at h
  exact sub_eq_zero.mp h

/-! ### Lifting base maps -/

section Lift
variable {θ : A} {θ' : A'} {θ'' : A''} {N : ℕ}

/-- Lift of a base ring map `σ` with `σ θ = v^N θ'`: `t ↦ v t'`. -/
def baseLift (σ : A →+* A') (v : A') (h : σ θ = v ^ N * θ') : RootAlg θ N →+* RootAlg θ' N :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp σ) (AdjoinRoot.of _ v * AdjoinRoot.root _) (by
    rw [eval₂_root_sub, mul_pow, root_pow_eq, RingHom.comp_apply, ← map_pow, ← map_mul, h,
      sub_self])

theorem baseLift_of (σ : A →+* A') (v : A') (h : σ θ = v ^ N * θ') (a : A) :
    baseLift σ v h (AdjoinRoot.of _ a) = AdjoinRoot.of _ (σ a) :=
  AdjoinRoot.lift_of _

theorem baseLift_root (σ : A →+* A') (v : A') (h : σ θ = v ^ N * θ') :
    baseLift σ v h (AdjoinRoot.root _) = AdjoinRoot.of _ v * AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

/-- Any ring map over `σ` is the lift determined by the image of the root. -/
theorem eq_baseLift (σ : A →+* A') (v : A') (h : σ θ = v ^ N * θ')
    (φ : RootAlg θ N →+* RootAlg θ' N) (hφ : φ.comp (AdjoinRoot.of _) = (AdjoinRoot.of _).comp σ)
    (hroot : φ (AdjoinRoot.root _) = AdjoinRoot.of _ v * AdjoinRoot.root _) :
    φ = baseLift σ v h := by
  apply AdjoinRoot.ringHom_ext
  · rw [hφ]; ext a; simp [baseLift]
  · rw [hroot, baseLift_root]

/-- The identity lift. -/
theorem baseLift_id : baseLift (RingHom.id A) 1 (by simp : (RingHom.id A) θ = 1 ^ N * θ) =
    RingHom.id (RootAlg θ N) := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [baseLift]
  · simp [baseLift]

/-- **Lifts compose**: `lift(τ, w) ∘ lift(σ, v) = lift(τσ, τ(v) w)`. -/
theorem baseLift_comp (σ : A →+* A') (τ : A' →+* A'') (v : A') (w : A'')
    (h : σ θ = v ^ N * θ') (h' : τ θ' = w ^ N * θ'') :
    (baseLift τ w h').comp (baseLift σ v h) =
      baseLift (τ.comp σ) (τ v * w) (by
        rw [RingHom.comp_apply, h, map_mul, map_pow, h', mul_pow]; ring) := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [baseLift]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, baseLift_of]
    rw [mul_assoc]

/-- **Commutation with the cover action**: `lift ∘ act(ζ) = act(σ ζ) ∘ lift`. -/
theorem baseLift_action (σ : A →+* A') (v : A') (h : σ θ = v ^ N * θ') (ζ : A)
    (hζ : ζ ^ N = 1) :
    (baseLift σ v h).comp (rootActionHom θ N ζ hζ) =
      (rootActionHom θ' N (σ ζ) (by rw [← map_pow, hζ, map_one])).comp (baseLift σ v h) := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [baseLift, rootActionHom]
  · simp only [RingHom.comp_apply, rootActionHom_root, map_mul, baseLift_of, baseLift_root,
      rootActionHom_of]
    ring

/-- **Two lifts of the same base map differ by the cover action**: if `v₂ = ζ v₁` with
`ζ^N = 1` then `lift(σ, v₂) = act(ζ) ∘ lift(σ, v₁)`. -/
theorem baseLift_eq_action_comp (σ : A →+* A') (v₁ ζ : A') (hζ : ζ ^ N = 1)
    (h₁ : σ θ = v₁ ^ N * θ') :
    baseLift σ (ζ * v₁) (by rw [mul_pow, hζ, one_mul, h₁]) =
      (rootActionHom θ' N ζ hζ).comp (baseLift σ v₁ h₁) := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [baseLift, rootActionHom]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, rootActionHom_root, rootActionHom_of]
    ring

/-- Conversely, if two lifts of `σ` are given by `v₁, v₂` with `v₁` a unit and `v₁^N = v₂^N`,
then `ζ = v₂ v₁⁻¹` is an `N`-th root of unity and the lifts differ by its action. -/
theorem baseLift_unique_up_to_action (σ : A →+* A') (v₁ : A'ˣ) (v₂ : A')
    (h₁ : σ θ = (v₁ : A') ^ N * θ') (h₂ : σ θ = v₂ ^ N * θ') (hv : (v₁ : A') ^ N = v₂ ^ N) :
    ∃ (ζ : A') (hζ : ζ ^ N = 1),
      baseLift σ v₂ h₂ = (rootActionHom θ' N ζ hζ).comp (baseLift σ (v₁ : A') h₁) := by
  refine ⟨v₂ * ((v₁⁻¹ : A'ˣ) : A'), ?_, ?_⟩
  · rw [mul_pow, ← hv, ← mul_pow, Units.mul_inv, one_pow]
  · rw [← baseLift_eq_action_comp]
    congr 1
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- The commutator `lift ∘ act(ζ) = act(σζ · ζ⁻¹) ∘ act(ζ) ∘ lift`: the action difference of a
lift and the cover action is the cover action of `σ ζ / ζ`. -/
theorem baseLift_action_commutator (σ : A →+* A') (v : A') (h : σ θ = v ^ N * θ') (ζ : A)
    (hζ : ζ ^ N = 1) (ζ' c : A') (hζ' : ζ' ^ N = 1) (hc : c ^ N = 1) (hcζ : σ ζ = c * ζ') :
    (baseLift σ v h).comp (rootActionHom θ N ζ hζ) =
      (rootActionHom θ' N c hc).comp
        ((rootActionHom θ' N ζ' hζ').comp (baseLift σ v h)) := by
  rw [baseLift_action, ← RingHom.comp_assoc, rootActionHom_mul]
  congr 2
end Lift

/-! ### Compatibility of lifts with restriction to an overlap -/

section Restriction
variable {A₁ B₁ : Type*} [CommRing A₁] [CommRing B₁]
variable {θ : A} {θ₁ : A₁} {N : ℕ}

/-- **Lifts commute with forward restriction**: if `f₁ ∘ σ = τ ∘ f` on the base and
`σ θ = v^N θ₁`, then lifting and restricting commute. -/
theorem baseLift_forwardRoot (f : A →+* B) (f₁ : A₁ →+* B₁) (σ : A →+* A₁) (τ : B →+* B₁)
    (hcomm : f₁.comp σ = τ.comp f) (v : A₁) (h : σ θ = v ^ N * θ₁) :
    (forwardRoot f₁ θ₁ N).comp (baseLift σ v h) =
      (baseLift τ (f₁ v) (by
        rw [← RingHom.comp_apply, ← hcomm, RingHom.comp_apply, h, map_mul, map_pow])).comp
        (forwardRoot f θ N) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp only [RingHom.comp_apply, baseLift_of, forwardRoot_of]
    rw [← RingHom.comp_apply f₁ σ, hcomm, RingHom.comp_apply]
  · simp only [RingHom.comp_apply, baseLift_root, map_mul, forwardRoot_of, forwardRoot_root]
end Restriction

/-! ### Grading by powers of the root -/

section Grading
variable (θ : A) (N : ℕ)

theorem rootPoly_monic (hN : 0 < N) : (X ^ N - C θ : A[X]).Monic :=
  monic_X_pow_sub_C θ hN.ne'

theorem rootPoly_natDegree [Nontrivial A] :
    (X ^ N - C θ : A[X]).natDegree = N :=
  natDegree_X_pow_sub_C

/-- **The root algebra is free over the base on `1, t, …, t^{N-1}`.** -/
def rootPowerBasis (hN : 0 < N) : PowerBasis A (RootAlg θ N) :=
  AdjoinRoot.powerBasis' (rootPoly_monic θ N hN)

theorem rootPowerBasis_gen (hN : 0 < N) :
    (rootPowerBasis θ N hN).gen = AdjoinRoot.root _ :=
  AdjoinRoot.powerBasis'_gen _

theorem rootPowerBasis_dim [Nontrivial A] (hN : 0 < N) : (rootPowerBasis θ N hN).dim = N := by
  rw [rootPowerBasis, AdjoinRoot.powerBasis'_dim, rootPoly_natDegree θ N]

theorem rootPowerBasis_basis (hN : 0 < N) (k : Fin (rootPowerBasis θ N hN).dim) :
    (rootPowerBasis θ N hN).basis k = AdjoinRoot.root _ ^ (k : ℕ) := by
  rw [PowerBasis.coe_basis, rootPowerBasis_gen]

/-- **`t^k` is an eigenvector of the cover action with eigenvalue `ζ^k`.** -/
theorem rootActionHom_root_pow (ζ : A) (hζ : ζ ^ N = 1) (k : ℕ) :
    rootActionHom θ N ζ hζ (AdjoinRoot.root _ ^ k) =
      AdjoinRoot.of _ (ζ ^ k) * AdjoinRoot.root _ ^ k := by
  rw [map_pow, rootActionHom_root, mul_pow, map_pow]

variable {θ N}

/-- **Graded transition on the overlap**: `t^k = u^k · t'^k`. -/
theorem forwardRoot_root_pow_eq {f g : A →+* B} {θ' : A} {u : Bˣ}
    (h : f θ = (u : B) ^ N * g θ') (k : ℕ) :
    forwardRoot f θ N (AdjoinRoot.root _ ^ k) =
      AdjoinRoot.of _ ((u : B) ^ k) * backwardRoot h (AdjoinRoot.root _ ^ k) := by
  rw [map_pow, map_pow, forwardRoot_root_eq h, mul_pow, map_pow]

/-- The forward restriction maps the basis vector `t^k` to the basis vector `t^k`. -/
theorem forwardRoot_root_pow (f : A →+* B) (k : ℕ) :
    forwardRoot f θ N (AdjoinRoot.root _ ^ k) = AdjoinRoot.root _ ^ k := by
  rw [map_pow, forwardRoot_root]

/-- A lift maps the graded piece `t^k` to `v^k t'^k`. -/
theorem baseLift_root_pow {A' : Type*} [CommRing A'] {θ' : A'} (σ : A →+* A') (v : A')
    (h : σ θ = v ^ N * θ') (k : ℕ) :
    baseLift σ v h (AdjoinRoot.root _ ^ k) = AdjoinRoot.of _ (v ^ k) * AdjoinRoot.root _ ^ k := by
  rw [map_pow, baseLift_root, mul_pow, map_pow]
end Grading

end Iut.SourceFaithful.GateACuspRootSymmetry

#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.baseLift_comp
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.eq_baseLift
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.baseLift_action
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.baseLift_unique_up_to_action
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.baseLift_action_commutator
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.baseLift_forwardRoot
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.rootPowerBasis
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.rootPowerBasis_dim
#print axioms Iut.SourceFaithful.GateACuspRootSymmetry.forwardRoot_root_pow_eq
