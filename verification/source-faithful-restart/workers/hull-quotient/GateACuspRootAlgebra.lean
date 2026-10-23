import Mathlib.RingTheory.AdjoinRoot

/-!
# Gate A3: local `N`-th root algebras of a cusp section and their gluing (abstract)

EtTh 1.1 builds `R_N` by extracting an `N`-th root of the cusp section. Locally on a node with
coefficient `θ` this is the algebra `A[t]/(t^N - θ)`; NO unit assumption on `θ` is needed or
made (`θ` vanishes at the cusps). This module gives the abstract ring-level gluing data.

Let `f g : A →+* B` be the forward and backward restriction maps of adjacent nodes into the
overlap ring, `θ, θ'` the node coefficients and `u ∈ Bˣ` with `f θ = u^N · g θ'` (the cusp
section transition law). Then
* `forwardRoot : A[t]/(t^N - θ) →+* B[t]/(t^N - fθ)` extends `f` with `t ↦ t`;
* `backwardRoot : A[t']/(t'^N - θ') →+* B[t]/(t^N - fθ)` extends `g` with `t' ↦ u⁻¹ t`;
* `rootTransition : B[t']/(t'^N - gθ') ≃+* B[t]/(t^N - fθ)` (`t' ↦ u⁻¹ t`) is a ring
  isomorphism, through which `backwardRoot` factors (`backwardRoot_eq`);
* for `ζ` with `ζ^N = 1` in `A`, the cover action `t ↦ ζ t` (`rootAction`) is a ring
  automorphism, and both restriction maps are equivariant (`forwardRoot_action`,
  `backwardRoot_action`).

SCOPE: abstract ring algebra; no identification with EtTh's `R_N` is claimed here.
-/

noncomputable section

namespace Iut.SourceFaithful.GateACuspRootAlgebra

open Polynomial

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The local root algebra `A[t]/(t^N - θ)`. -/
abbrev RootAlg (θ : A) (N : ℕ) := AdjoinRoot (X ^ N - C θ : A[X])

theorem eval₂_root_sub (i : A →+* B) (θ : A) (N : ℕ) (x : B) :
    eval₂ i x (X ^ N - C θ : A[X]) = x ^ N - i θ := by
  simp

variable (f g : A →+* B) (θ θ' : A) (u : Bˣ) (N : ℕ)

/-- Forward restriction of the root algebra, `t ↦ t`. -/
def forwardRoot : RootAlg θ N →+* RootAlg (f θ) N :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp f) (AdjoinRoot.root _) (by
    rw [eval₂_root_sub, RingHom.comp_apply, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_pow,
      ← map_sub, AdjoinRoot.mk_self])

theorem root_pow : (AdjoinRoot.root (X ^ N - C (f θ) : B[X])) ^ N =
    AdjoinRoot.of (X ^ N - C (f θ) : B[X]) (f θ) := by
  have h := AdjoinRoot.eval₂_root (X ^ N - C (f θ) : B[X])
  rw [eval₂_root_sub] at h
  exact sub_eq_zero.mp h

variable {f g θ θ' u N}

/-- Backward restriction of the neighbour's root algebra, `t' ↦ u⁻¹ t`. -/
def backwardRoot (h : f θ = (u : B) ^ N * g θ') : RootAlg θ' N →+* RootAlg (f θ) N :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp g)
    (AdjoinRoot.of _ ((u⁻¹ : Bˣ) : B) * AdjoinRoot.root _) (by
      rw [eval₂_root_sub, mul_pow, root_pow, RingHom.comp_apply, ← map_pow, ← map_mul, h,
        ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, sub_self])

theorem forwardRoot_of (a : A) :
    forwardRoot f θ N (AdjoinRoot.of _ a) = AdjoinRoot.of _ (f a) :=
  AdjoinRoot.lift_of _

theorem forwardRoot_root :
    forwardRoot f θ N (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

theorem backwardRoot_of (h : f θ = (u : B) ^ N * g θ') (a : A) :
    backwardRoot h (AdjoinRoot.of _ a) = AdjoinRoot.of _ (g a) :=
  AdjoinRoot.lift_of _

theorem backwardRoot_root (h : f θ = (u : B) ^ N * g θ') :
    backwardRoot h (AdjoinRoot.root _) =
      AdjoinRoot.of _ ((u⁻¹ : Bˣ) : B) * AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

/-- **Root compatibility on the overlap**: `t = u · t'` in the overlap root algebra. -/
theorem forwardRoot_root_eq (h : f θ = (u : B) ^ N * g θ') :
    forwardRoot f θ N (AdjoinRoot.root _) =
      AdjoinRoot.of _ (u : B) * backwardRoot h (AdjoinRoot.root _) := by
  rw [forwardRoot_root, backwardRoot_root, ← mul_assoc, ← map_mul, Units.mul_inv, map_one,
    one_mul]

/-- The overlap transition `B[t']/(t'^N - gθ') → B[t]/(t^N - fθ)`, `t' ↦ u⁻¹ t`. -/
def transitionHom (h : f θ = (u : B) ^ N * g θ') : RootAlg (g θ') N →+* RootAlg (f θ) N :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.of _ ((u⁻¹ : Bˣ) : B) * AdjoinRoot.root _) (by
    rw [eval₂_root_sub, mul_pow, root_pow, ← map_pow, ← map_mul, h, ← mul_assoc, ← mul_pow,
      Units.inv_mul, one_pow, one_mul, sub_self])

/-- The inverse transition, `t ↦ u t'`. -/
def transitionInv (h : f θ = (u : B) ^ N * g θ') : RootAlg (f θ) N →+* RootAlg (g θ') N :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.of _ (u : B) * AdjoinRoot.root _) (by
    rw [eval₂_root_sub, mul_pow, ← map_pow]
    have h2 := root_pow g θ' N
    rw [h2, ← map_mul, h, sub_self])

theorem transitionInv_transitionHom (h : f θ = (u : B) ^ N * g θ') :
    (transitionInv h).comp (transitionHom h) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    simp [transitionHom, transitionInv]
  · simp only [transitionHom, transitionInv, RingHom.comp_apply, AdjoinRoot.lift_root, map_mul,
      AdjoinRoot.lift_of, RingHom.id_apply]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem transitionHom_transitionInv (h : f θ = (u : B) ^ N * g θ') :
    (transitionHom h).comp (transitionInv h) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    simp [transitionHom, transitionInv]
  · simp only [transitionHom, transitionInv, RingHom.comp_apply, AdjoinRoot.lift_root, map_mul,
      AdjoinRoot.lift_of, RingHom.id_apply]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- **The overlap transition of the root algebras is a ring isomorphism.** -/
def rootTransition (h : f θ = (u : B) ^ N * g θ') : RootAlg (g θ') N ≃+* RootAlg (f θ) N :=
  RingEquiv.ofRingHom (transitionHom h) (transitionInv h)
    (transitionHom_transitionInv h) (transitionInv_transitionHom h)

/-- The backward restriction is the neighbour's own restriction followed by the transition
isomorphism. -/
theorem backwardRoot_eq (h : f θ = (u : B) ^ N * g θ') :
    backwardRoot h = (transitionHom h).comp (forwardRoot g θ' N) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [backwardRoot, transitionHom, forwardRoot]
  · simp [backwardRoot, transitionHom, forwardRoot]

/-! ### The cover action `t ↦ ζ t` -/

section Action
variable (θ N)

/-- The cover action `t ↦ ζ t` for an `N`-th root of unity `ζ`. -/
def rootActionHom (ζ : A) (hζ : ζ ^ N = 1) : RootAlg θ N →+* RootAlg θ N :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.of _ ζ * AdjoinRoot.root _) (by
    have h := AdjoinRoot.eval₂_root (X ^ N - C θ : A[X])
    rw [eval₂_root_sub] at h
    rw [eval₂_root_sub, mul_pow, ← map_pow, hζ, map_one, one_mul, h])

theorem rootActionHom_root (ζ : A) (hζ : ζ ^ N = 1) :
    rootActionHom θ N ζ hζ (AdjoinRoot.root _) = AdjoinRoot.of _ ζ * AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

theorem rootActionHom_of (ζ : A) (hζ : ζ ^ N = 1) (a : A) :
    rootActionHom θ N ζ hζ (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  AdjoinRoot.lift_of _

/-- Composition of actions is multiplication of roots of unity. -/
theorem rootActionHom_mul (ζ η : A) (hζ : ζ ^ N = 1) (hη : η ^ N = 1) :
    (rootActionHom θ N ζ hζ).comp (rootActionHom θ N η hη) =
      rootActionHom θ N (ζ * η) (by rw [mul_pow, hζ, hη, one_mul]) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [rootActionHom]
  · simp only [RingHom.comp_apply, rootActionHom_root, map_mul, rootActionHom_of]
    ring

theorem rootActionHom_one :
    rootActionHom θ N 1 (one_pow N) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [rootActionHom]
  · simp [rootActionHom]

/-- The cover action is a ring automorphism (inverse given by `ζ⁻¹`). -/
def rootAction (ζ : Aˣ) (hζ : (ζ : A) ^ N = 1) : RootAlg θ N ≃+* RootAlg θ N :=
  RingEquiv.ofRingHom (rootActionHom θ N ζ hζ)
    (rootActionHom θ N ((ζ⁻¹ : Aˣ) : A) (by
      have hu : ζ ^ N = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ, Units.val_one])
      rw [← Units.val_pow_eq_pow_val, inv_pow, hu, inv_one, Units.val_one]))
    (by rw [rootActionHom_mul]; simp only [Units.mul_inv]; exact rootActionHom_one θ N)
    (by rw [rootActionHom_mul]; simp only [Units.inv_mul]; exact rootActionHom_one θ N)
end Action

/-- **Equivariance of the forward restriction** for the cover action. -/
theorem forwardRoot_action (ζ : A) (hζ : ζ ^ N = 1) :
    (forwardRoot f θ N).comp (rootActionHom θ N ζ hζ) =
      (rootActionHom (f θ) N (f ζ) (by rw [← map_pow, hζ, map_one])).comp
        (forwardRoot f θ N) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [rootActionHom, forwardRoot]
  · simp [rootActionHom, forwardRoot]

/-- **Equivariance of the backward restriction** for the cover action. -/
theorem backwardRoot_action (h : f θ = (u : B) ^ N * g θ') (ζ : A) (hζ : ζ ^ N = 1)
    (hfg : f ζ = g ζ) :
    (backwardRoot h).comp (rootActionHom θ' N ζ hζ) =
      (rootActionHom (f θ) N (f ζ) (by rw [← map_pow, hζ, map_one])).comp
        (backwardRoot h) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp [rootActionHom, backwardRoot]
  · simp only [RingHom.comp_apply, rootActionHom_root, backwardRoot_root, map_mul,
      backwardRoot_of, rootActionHom_of, hfg]
    ring

end Iut.SourceFaithful.GateACuspRootAlgebra

#print axioms Iut.SourceFaithful.GateACuspRootAlgebra.forwardRoot_root_eq
#print axioms Iut.SourceFaithful.GateACuspRootAlgebra.rootTransition
#print axioms Iut.SourceFaithful.GateACuspRootAlgebra.backwardRoot_eq
#print axioms Iut.SourceFaithful.GateACuspRootAlgebra.rootAction
#print axioms Iut.SourceFaithful.GateACuspRootAlgebra.forwardRoot_action
#print axioms Iut.SourceFaithful.GateACuspRootAlgebra.backwardRoot_action
