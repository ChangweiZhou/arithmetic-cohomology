
import Mathlib.RingTheory.AdjoinRoot

/-!
# Rescaled power maps of root algebras (standalone, Lean/Mathlib 4.28 scratch check)

`RootAlg a N := AdjoinRoot (X ^ N - C a)`.

For `f : A →+* B`, `a : A`, `b v : B`, and naturals `N M k` with `f a = v ^ N * b` and
`k * N = M`, we construct `rescaledPow f v hfa hkN : RootAlg a N →+* RootAlg b M`, sending
constants through `f` and `root ↦ of v * root ^ k`, by the universal property of `AdjoinRoot`.

Main results:
* `rescaledPow_of`, `rescaledPow_root` : generator equations;
* `rescaledPow_unique` : uniqueness from the generator equations;
* `rescaledPow_id` : the identity case;
* `rescaledPow_comp` : composition, as an equality of ring homomorphisms, with the composed
  coefficient relation `rescaledPow_comp_coeff` and degree relation `rescaledPow_comp_deg`
  *derived* from the inputs;
* `rescaledPow_congr` : explicit handling of the proof arguments / changed scalars;
* `rootAction`, `rootAction_comp`, `rootAction_one`, `rootActionEquiv` : root-of-unity actions;
* `rescaledPow_equivariant` : `Φ ∘ ρ_A(ζA) = ρ_B(ζB) ∘ Φ` when `f ζA = ζB ^ k`;
* `rescaledPow_factorization` : `Φ = powLift ∘ unitRescale ∘ baseLift`, and
  `unitRescaleEquiv` : when `v` is a unit the same-degree rescaling is a ring isomorphism.

Everything is over commutative rings; no positivity / nonvanishing premises are used.
This is a standalone algebraic lemma file; it does not construct any theta-root object.
-/

noncomputable section

namespace Iut.SourceFaithful.Algebra.RescaledRoot

open Polynomial

universe u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {T : Type u₃} [CommRing A] [CommRing B] [CommRing T]

/-- The root algebra `A[X]/(X^N - a)`, literally `AdjoinRoot (X ^ N - C a)`. -/
abbrev RootAlg (a : A) (N : ℕ) : Type u₁ := AdjoinRoot (X ^ N - C a : A[X])

/-- The adjoined root satisfies `root ^ N = of a`. -/
theorem root_pow (a : A) (N : ℕ) :
    (AdjoinRoot.root (X ^ N - C a : A[X])) ^ N = AdjoinRoot.of (X ^ N - C a : A[X]) a := by
  have h := AdjoinRoot.eval₂_root (X ^ N - C a : A[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- The defining relation is satisfied by `of v * root ^ k` in `RootAlg b M`. -/
theorem rescaledPow_aux (f : A →+* B) {a : A} {b : B} (v : B) {N M k : ℕ}
    (hfa : f a = v ^ N * b) (hkN : k * N = M) :
    (X ^ N - C a : A[X]).eval₂ ((AdjoinRoot.of (X ^ M - C b : B[X])).comp f)
      (AdjoinRoot.of (X ^ M - C b : B[X]) v * AdjoinRoot.root (X ^ M - C b : B[X]) ^ k) = 0 := by
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, hfa, map_mul, map_pow]
  rw [mul_pow, ← pow_mul, hkN, root_pow]
  ring

/-- The rescaled power map `RootAlg a N →+* RootAlg b M`: constants go through `f`,
and `root ↦ of v * root ^ k`.  Requires `f a = v ^ N * b` and `k * N = M`. -/
noncomputable def rescaledPow (f : A →+* B) {a : A} {b : B} (v : B) {N M k : ℕ}
    (hfa : f a = v ^ N * b) (hkN : k * N = M) : RootAlg a N →+* RootAlg b M :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp f)
    (AdjoinRoot.of (X ^ M - C b : B[X]) v * AdjoinRoot.root (X ^ M - C b : B[X]) ^ k)
    (rescaledPow_aux f v hfa hkN)

section Generators

variable (f : A →+* B) {a : A} {b : B} (v : B) {N M k : ℕ}
  (hfa : f a = v ^ N * b) (hkN : k * N = M)

@[simp]
theorem rescaledPow_of (x : A) :
    rescaledPow f v hfa hkN (AdjoinRoot.of _ x) = AdjoinRoot.of _ (f x) := by
  simp [rescaledPow]

@[simp]
theorem rescaledPow_root :
    rescaledPow f v hfa hkN (AdjoinRoot.root _) =
      AdjoinRoot.of _ v * AdjoinRoot.root (X ^ M - C b : B[X]) ^ k := by
  simp [rescaledPow]

theorem rescaledPow_comp_of :
    (rescaledPow f v hfa hkN).comp (AdjoinRoot.of _) = (AdjoinRoot.of _).comp f := by
  ext x; simp

/-- Uniqueness: any ring hom satisfying the two generator equations is `rescaledPow`. -/
theorem rescaledPow_unique (φ : RootAlg a N →+* RootAlg b M)
    (hof : ∀ x : A, φ (AdjoinRoot.of _ x) = AdjoinRoot.of _ (f x))
    (hroot : φ (AdjoinRoot.root _) =
      AdjoinRoot.of _ v * AdjoinRoot.root (X ^ M - C b : B[X]) ^ k) :
    φ = rescaledPow f v hfa hkN :=
  AdjoinRoot.ringHom_ext (by ext x; simp [hof]) (by simp [hroot])

end Generators

/-- Explicit handling of the equality-proof arguments: `rescaledPow` only depends on
`f`, `v`, `k` (and on the fixed source/target data), not on the proofs; moreover equal
scalars / exponents give equal maps. -/
theorem rescaledPow_congr (f : A →+* B) {a : A} {b : B} {v v' : B} {N M k k' : ℕ}
    (hfa : f a = v ^ N * b) (hkN : k * N = M) (hfa' : f a = v' ^ N * b) (hkN' : k' * N = M)
    (hv : v = v') (hk : k = k') :
    rescaledPow f v hfa hkN = rescaledPow f v' hfa' hkN' := by
  subst hv hk; rfl

/-- Identity: `rescaledPow (RingHom.id A) 1 _ (1 * N = N)` is the identity. -/
theorem rescaledPow_id (a : A) (N : ℕ) (h : (RingHom.id A) a = 1 ^ N * a) (hN : 1 * N = N) :
    rescaledPow (RingHom.id A) (1 : A) h hN = RingHom.id (RootAlg a N) :=
  (rescaledPow_unique _ _ _ _ _ (by simp) (by simp)).symm

section Composition

variable (f : A →+* B) (g : B →+* T) {a : A} {b : B} {c : T} (v : B) (w : T) {N M L k l : ℕ}

/-- Derived coefficient relation for the composite. -/
theorem rescaledPow_comp_coeff (hfa : f a = v ^ N * b) (hkN : k * N = M)
    (hgb : g b = w ^ M * c) :
    (g.comp f) a = (g v * w ^ k) ^ N * c := by
  rw [RingHom.comp_apply, hfa, map_mul, map_pow, hgb, ← hkN, mul_pow, pow_mul]
  ring

/-- Derived degree relation for the composite. -/
theorem rescaledPow_comp_deg (hkN : k * N = M) (hlM : l * M = L) : (l * k) * N = L := by
  rw [Nat.mul_assoc, hkN, hlM]

/-- Composition of rescaled power maps, as an equality of ring homomorphisms. -/
theorem rescaledPow_comp (hfa : f a = v ^ N * b) (hkN : k * N = M)
    (hgb : g b = w ^ M * c) (hlM : l * M = L) :
    (rescaledPow g w hgb hlM).comp (rescaledPow f v hfa hkN) =
      rescaledPow (g.comp f) (g v * w ^ k)
        (rescaledPow_comp_coeff f g v w hfa hkN hgb) (rescaledPow_comp_deg hkN hlM) := by
  apply rescaledPow_unique
  · intro x; simp
  · simp only [RingHom.comp_apply, rescaledPow_root, map_mul, map_pow, rescaledPow_of]
    rw [mul_pow, ← pow_mul, Nat.mul_comm l k]
    ring

/-- Pointwise form of `rescaledPow_comp`. -/
theorem rescaledPow_comp_apply (hfa : f a = v ^ N * b) (hkN : k * N = M)
    (hgb : g b = w ^ M * c) (hlM : l * M = L) (x : RootAlg a N) :
    rescaledPow g w hgb hlM (rescaledPow f v hfa hkN x) =
      rescaledPow (g.comp f) (g v * w ^ k)
        (rescaledPow_comp_coeff f g v w hfa hkN hgb) (rescaledPow_comp_deg hkN hlM) x := by
  rw [← rescaledPow_comp f g v w hfa hkN hgb hlM]; rfl

end Composition

/-! ### Root-of-unity actions -/

section RootAction

variable {a : A} {N : ℕ}

theorem rootAction_aux {ζ : A} (hζ : ζ ^ N = 1) : (RingHom.id A) a = ζ ^ N * a := by
  simp [hζ]

/-- The action of an `N`-th root of unity `ζ` on `RootAlg a N`, `root ↦ of ζ * root`,
defined through the `AdjoinRoot` universal property (as the rescaled map with `f = id`,
`v = ζ`, `k = 1`). -/
noncomputable def rootAction (a : A) (N : ℕ) (ζ : A) (hζ : ζ ^ N = 1) :
    RootAlg a N →+* RootAlg a N :=
  rescaledPow (RingHom.id A) ζ (rootAction_aux hζ) (one_mul N)

@[simp]
theorem rootAction_of (ζ : A) (hζ : ζ ^ N = 1) (x : A) :
    rootAction a N ζ hζ (AdjoinRoot.of _ x) = AdjoinRoot.of _ x := by
  simp [rootAction]

@[simp]
theorem rootAction_root (ζ : A) (hζ : ζ ^ N = 1) :
    rootAction a N ζ hζ (AdjoinRoot.root _) =
      AdjoinRoot.of _ ζ * AdjoinRoot.root (X ^ N - C a : A[X]) := by
  simp [rootAction]

theorem rootAction_one : rootAction a N 1 (one_pow N) = RingHom.id _ := by
  unfold rootAction
  exact rescaledPow_id a N _ _

/-- Action law: `ρ(ζ) ∘ ρ(ζ') = ρ(ζ' * ζ)` (a commutative action). -/
theorem rootAction_comp (ζ ζ' : A) (hζ : ζ ^ N = 1) (hζ' : ζ' ^ N = 1) :
    (rootAction a N ζ hζ).comp (rootAction a N ζ' hζ') =
      rootAction a N (ζ' * ζ) (by rw [mul_pow, hζ, hζ', one_mul]) := by
  unfold rootAction
  rw [rescaledPow_comp]
  exact rescaledPow_congr _ _ _ _ _ (by simp) rfl

/-- For a root of unity, the root action is a ring automorphism (inverse given by
any `ζ'` with `ζ' * ζ = 1`). -/
noncomputable def rootActionEquiv (ζ ζ' : A) (hζ : ζ ^ N = 1) (hζ' : ζ' ^ N = 1)
    (hinv : ζ' * ζ = 1) : RootAlg a N ≃+* RootAlg a N :=
  RingEquiv.ofRingHom (rootAction a N ζ hζ) (rootAction a N ζ' hζ')
    (by
      rw [rootAction_comp]
      have : rootAction a N (ζ' * ζ) (by rw [mul_pow, hζ, hζ', one_mul]) =
          rootAction a N 1 (one_pow N) := by
        unfold rootAction; exact rescaledPow_congr _ _ _ _ _ hinv rfl
      rw [this, rootAction_one])
    (by
      rw [rootAction_comp]
      have : rootAction a N (ζ * ζ') (by rw [mul_pow, hζ, hζ', one_mul]) =
          rootAction a N 1 (one_pow N) := by
        unfold rootAction
        exact rescaledPow_congr _ _ _ _ _ (by rw [mul_comm]; exact hinv) rfl
      rw [this, rootAction_one])

end RootAction

/-- Equivariance of the rescaled power map: if `f ζA = ζB ^ k` then
`Φ ∘ ρ_A(ζA) = ρ_B(ζB) ∘ Φ`. -/
theorem rescaledPow_equivariant (f : A →+* B) {a : A} {b : B} (v : B) {N M k : ℕ}
    (hfa : f a = v ^ N * b) (hkN : k * N = M) (ζA : A) (ζB : B)
    (hζA : ζA ^ N = 1) (hζB : ζB ^ M = 1) (hf : f ζA = ζB ^ k) :
    (rescaledPow f v hfa hkN).comp (rootAction a N ζA hζA) =
      (rootAction b M ζB hζB).comp (rescaledPow f v hfa hkN) := by
  apply AdjoinRoot.ringHom_ext
  · ext x; simp
  · simp only [RingHom.comp_apply, rootAction_root, map_mul, rescaledPow_of, rescaledPow_root,
      map_pow, hf, rootAction_of]
    ring

/-- Pointwise form of equivariance. -/
theorem rescaledPow_equivariant_apply (f : A →+* B) {a : A} {b : B} (v : B) {N M k : ℕ}
    (hfa : f a = v ^ N * b) (hkN : k * N = M) (ζA : A) (ζB : B)
    (hζA : ζA ^ N = 1) (hζB : ζB ^ M = 1) (hf : f ζA = ζB ^ k) (x : RootAlg a N) :
    rescaledPow f v hfa hkN (rootAction a N ζA hζA x) =
      rootAction b M ζB hζB (rescaledPow f v hfa hkN x) :=
  congrArg (fun φ : RootAlg a N →+* RootAlg b M => φ x)
    (rescaledPow_equivariant f v hfa hkN ζA ζB hζA hζB hf)

/-! ### Factorization into base lift, same-degree unit rescaling, and pure power lift -/

/-- Equal-degree unscaled base lift `RootAlg a N → RootAlg (f a) N`, `root ↦ root`. -/
noncomputable def baseLift (f : A →+* B) (a : A) (N : ℕ) : RootAlg a N →+* RootAlg (f a) N :=
  rescaledPow f (1 : B) (by simp) (one_mul N)

/-- Unscaled pure power lift `RootAlg b N → RootAlg b M`, `root ↦ root ^ k`, `k * N = M`. -/
noncomputable def powLift (b : B) {N M : ℕ} (k : ℕ) (hkN : k * N = M) :
    RootAlg b N →+* RootAlg b M :=
  rescaledPow (RingHom.id B) (1 : B) (by simp) hkN

/-- Same-degree rescaling `RootAlg c N → RootAlg b N`, `root ↦ of v * root`,
for `c = v ^ N * b`. -/
noncomputable def unitRescale {c b : B} (v : B) (N : ℕ) (h : c = v ^ N * b) :
    RootAlg c N →+* RootAlg b N :=
  rescaledPow (RingHom.id B) v h (one_mul N)

@[simp] theorem baseLift_root (f : A →+* B) (a : A) (N : ℕ) :
    baseLift f a N (AdjoinRoot.root _) = AdjoinRoot.root _ := by simp [baseLift]

@[simp] theorem powLift_root (b : B) {N M : ℕ} (k : ℕ) (hkN : k * N = M) :
    powLift b k hkN (AdjoinRoot.root _) = AdjoinRoot.root (X ^ M - C b : B[X]) ^ k := by
  simp [powLift]

@[simp] theorem unitRescale_root {c b : B} (v : B) (N : ℕ) (h : c = v ^ N * b) :
    unitRescale v N h (AdjoinRoot.root _) =
      AdjoinRoot.of _ v * AdjoinRoot.root (X ^ N - C b : B[X]) := by
  simp [unitRescale]

@[simp] theorem unitRescale_of {c b : B} (v : B) (N : ℕ) (h : c = v ^ N * b) (x : B) :
    unitRescale v N h (AdjoinRoot.of _ x) = AdjoinRoot.of _ x := by
  simp [unitRescale]

/-- Factorization: `rescaledPow f v = powLift k ∘ unitRescale v ∘ baseLift f`.
(No unit hypothesis is needed for the factorization itself; see `unitRescaleEquiv`
for the unit case, where the middle factor is an isomorphism.) -/
theorem rescaledPow_factorization (f : A →+* B) {a : A} {b : B} (v : B) {N M k : ℕ}
    (hfa : f a = v ^ N * b) (hkN : k * N = M) :
    rescaledPow f v hfa hkN =
      ((powLift b k hkN).comp (unitRescale v N hfa)).comp (baseLift f a N) := by
  symm
  apply rescaledPow_unique
  · intro x; simp [baseLift, powLift, unitRescale]
  · simp only [RingHom.comp_apply, baseLift_root, unitRescale_root, map_mul, powLift_root]
    simp [powLift]

/-- When `v` is a unit, the same-degree rescaling is a ring isomorphism, with inverse the
rescaling by `v⁻¹`. -/
noncomputable def unitRescaleEquiv {c b : B} (u : Bˣ) (N : ℕ) (h : c = (u : B) ^ N * b) :
    RootAlg c N ≃+* RootAlg b N :=
  RingEquiv.ofRingHom (unitRescale (u : B) N h)
    (unitRescale ((u⁻¹ : Bˣ) : B) N (by rw [h, ← mul_assoc, ← mul_pow]; simp))
    (by
      apply AdjoinRoot.ringHom_ext
      · ext x; simp
      · simp only [RingHom.comp_apply, unitRescale_root, map_mul, unitRescale_of, RingHom.id_apply]
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul])
    (by
      apply AdjoinRoot.ringHom_ext
      · ext x; simp
      · simp only [RingHom.comp_apply, unitRescale_root, map_mul, unitRescale_of, RingHom.id_apply]
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul])

@[simp] theorem unitRescaleEquiv_apply {c b : B} (u : Bˣ) (N : ℕ) (h : c = (u : B) ^ N * b)
    (x : RootAlg c N) : unitRescaleEquiv u N h x = unitRescale (u : B) N h x := rfl

/-- Factorization with a unit scalar: `rescaledPow f u = powLift k ∘ (unit iso) ∘ baseLift f`. -/
theorem rescaledPow_factorization_unit (f : A →+* B) {a : A} {b : B} (u : Bˣ) {N M k : ℕ}
    (hfa : f a = (u : B) ^ N * b) (hkN : k * N = M) :
    rescaledPow f (u : B) hfa hkN =
      ((powLift b k hkN).comp (unitRescaleEquiv u N hfa).toRingHom).comp (baseLift f a N) :=
  rescaledPow_factorization f (u : B) hfa hkN

end Iut.SourceFaithful.Algebra.RescaledRoot
