module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coordinate fractions `x_t = A/D`, `y_t = B/D^2` as an algebra map `R_t → R_s[1/D]`

Isolated kernel (namespace `GateAKernels.TateFraction`).  Over a field `K`, for Weierstrass
curves `Ws` (source) and `Wt` (target) and elements `A B D` of the source affine coordinate
ring `R_s`, we

* define the cleared relation `clearedRel Wt A B D` (the target cubic multiplied by `D^4`);
* show that a `K`-algebra map `R_t → R_s[1/D]` with `x ↦ A/D`, `y ↦ B/D^2` exists iff the
  cleared relation holds in `R_s` (for `D ≠ 0`), construct it, and prove uniqueness;
* record the induced morphism of affine schemes `Spec R_s[1/D] ⟶ Spec R_t`;
* give the faithful-evaluation criterion: if an injective ring map sends `A, B, D` to
  `X·D', Y·D'^2, D'` with `(X,Y)` on the target cubic, the cleared relation holds.
-/

@[expose] public section

namespace GateAKernels.TateFraction

open Polynomial

variable {K : Type*} [Field K]

/-- The cleared target relation for `x_t = A/D`, `y_t = B/D^2` in a `K`-algebra `R`:
`B² + a₁ABD + a₃BD² − (A³D + a₂A²D² + a₄AD³ + a₆D⁴)`, i.e. `D⁴` times the target cubic
evaluated at `(A/D, B/D²)`. -/
def clearedRel {R : Type*} [CommRing R] [Algebra K R] (Wt : WeierstrassCurve K)
    (A B D : R) : R :=
  B ^ 2 + algebraMap K R Wt.a₁ * A * B * D + algebraMap K R Wt.a₃ * B * D ^ 2
    - (A ^ 3 * D + algebraMap K R Wt.a₂ * A ^ 2 * D ^ 2 + algebraMap K R Wt.a₄ * A * D ^ 3
      + algebraMap K R Wt.a₆ * D ^ 4)

/-- The target cubic evaluated at a point `(x, y)` of a `K`-algebra. -/
def cubicAt {L : Type*} [CommRing L] [Algebra K L] (Wt : WeierstrassCurve K) (x y : L) : L :=
  y ^ 2 + algebraMap K L Wt.a₁ * x * y + algebraMap K L Wt.a₃ * y
    - (x ^ 3 + algebraMap K L Wt.a₂ * x ^ 2 + algebraMap K L Wt.a₄ * x + algebraMap K L Wt.a₆)

/-- Key clearing identity: `d⁴ · cubic(a·u, b·u²) = cleared(a,b,d)` whenever `d·u = 1`. -/
theorem pow_four_mul_cubicAt {L : Type*} [CommRing L] [Algebra K L] (Wt : WeierstrassCurve K)
    (a b d u : L) (h : d * u = 1) :
    d ^ 4 * cubicAt Wt (a * u) (b * u ^ 2) = clearedRel Wt a b d := by
  have e : d ^ 4 * cubicAt Wt (a * u) (b * u ^ 2) =
      b ^ 2 * (d * u) ^ 4 + algebraMap K L Wt.a₁ * a * b * d * (d * u) ^ 3
        + algebraMap K L Wt.a₃ * b * d ^ 2 * (d * u) ^ 2
        - (a ^ 3 * d * (d * u) ^ 3 + algebraMap K L Wt.a₂ * a ^ 2 * d ^ 2 * (d * u) ^ 2
          + algebraMap K L Wt.a₄ * a * d ^ 3 * (d * u) + algebraMap K L Wt.a₆ * d ^ 4) := by
    unfold cubicAt; ring
  rw [e, h]; unfold clearedRel; ring

/-- `clearedRel` commutes with `K`-algebra maps. -/
theorem map_clearedRel {R S : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (g : R →ₐ[K] S) (Wt : WeierstrassCurve K) (A B D : R) :
    g (clearedRel Wt A B D) = clearedRel Wt (g A) (g B) (g D) := by
  simp [clearedRel, map_sub, map_add, map_mul, map_pow, AlgHom.commutes]

variable (Wt : WeierstrassCurve K)

/-- Generator `x` of the target coordinate ring. -/
noncomputable def xGen : Wt.toAffine.CoordinateRing :=
  AdjoinRoot.of _ (X : K[X])
/-- Generator `y` of the target coordinate ring. -/
noncomputable def yGen : Wt.toAffine.CoordinateRing := AdjoinRoot.root _

theorem eval₂_polynomial {L : Type*} [CommRing L] [Algebra K L] (x y : L) :
    eval₂ (Polynomial.aeval x).toRingHom y Wt.toAffine.polynomial = cubicAt Wt x y := by
  simp [WeierstrassCurve.Affine.polynomial, cubicAt, Polynomial.aeval_def, eval₂_pow]
  ring

/-- The `K`-algebra map `R_t → L` attached to a point `(x, y)` of the target cubic in `L`. -/
noncomputable def liftPoint {L : Type*} [CommRing L] [Algebra K L] (x y : L)
    (h : cubicAt Wt x y = 0) : Wt.toAffine.CoordinateRing →ₐ[K] L :=
  { AdjoinRoot.lift (Polynomial.aeval x).toRingHom y ((eval₂_polynomial Wt x y).trans h) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (C c : K[X])) = _
      rw [AdjoinRoot.lift_of]; simp }

@[simp] theorem liftPoint_xGen {L : Type*} [CommRing L] [Algebra K L] (x y : L)
    (h : cubicAt Wt x y = 0) : liftPoint Wt x y h (xGen Wt) = x := by
  change AdjoinRoot.lift _ _ ((eval₂_polynomial Wt x y).trans h) (AdjoinRoot.of _ (X : K[X])) = x
  rw [AdjoinRoot.lift_of]; simp

@[simp] theorem liftPoint_yGen {L : Type*} [CommRing L] [Algebra K L] (x y : L)
    (h : cubicAt Wt x y = 0) : liftPoint Wt x y h (yGen Wt) = y := by
  change AdjoinRoot.lift _ _ ((eval₂_polynomial Wt x y).trans h) (AdjoinRoot.root _) = y
  rw [AdjoinRoot.lift_root]

/-- `K`-algebra maps out of `R_t` are determined by the images of `x` and `y`. -/
theorem algHom_ext {L : Type*} [CommRing L] [Algebra K L]
    {g₁ g₂ : Wt.toAffine.CoordinateRing →ₐ[K] L}
    (hx : g₁ (xGen Wt) = g₂ (xGen Wt)) (hy : g₁ (yGen Wt) = g₂ (yGen Wt)) : g₁ = g₂ := by
  have hb : g₁.toRingHom.comp (AdjoinRoot.of _) = g₂.toRingHom.comp (AdjoinRoot.of _) := by
    apply Polynomial.ringHom_ext'
    · ext c
      have h1 : (AdjoinRoot.of Wt.toAffine.polynomial (C c : K[X])) =
          algebraMap K Wt.toAffine.CoordinateRing c := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [h1, g₁.commutes, g₂.commutes]
    · exact hx
  apply AlgHom.coe_ringHom_injective
  exact AdjoinRoot.ringHom_ext hb hy

/-- The defining relation holds for the generators of `R_t`. -/
theorem cubicAt_gen : cubicAt Wt (xGen Wt) (yGen Wt) = 0 := by
  have hof : (Polynomial.aeval (xGen Wt)).toRingHom = AdjoinRoot.of Wt.toAffine.polynomial := by
    apply Polynomial.ringHom_ext'
    · ext c; simp; rfl
    · simp [xGen]
  rw [← eval₂_polynomial, hof]
  exact AdjoinRoot.eval₂_root _

/-- Any `K`-algebra map out of `R_t` sends `(x, y)` to a point of the target cubic. -/
theorem cubicAt_map {L : Type*} [CommRing L] [Algebra K L]
    (g : Wt.toAffine.CoordinateRing →ₐ[K] L) : cubicAt Wt (g (xGen Wt)) (g (yGen Wt)) = 0 := by
  have := congrArg g (cubicAt_gen Wt)
  simpa [cubicAt, map_sub, map_add, map_mul, map_pow, AlgHom.commutes] using this

section Fraction

variable (Ws : WeierstrassCurve K) (A B D : Ws.toAffine.CoordinateRing)

/-- `R_s[1/D]`. -/
abbrev Loc := Localization.Away D

/-- `x_t = A/D` in `R_s[1/D]`. -/
noncomputable def xFrac : Loc Ws D :=
  algebraMap _ (Loc Ws D) A * IsLocalization.Away.invSelf D

/-- `y_t = B/D²` in `R_s[1/D]`. -/
noncomputable def yFrac : Loc Ws D :=
  algebraMap _ (Loc Ws D) B * IsLocalization.Away.invSelf D ^ 2

/-- In `R_s[1/D]`: `D⁴ · cubic_t(A/D, B/D²) = cleared(A, B, D)`. -/
theorem pow_four_mul_cubicAt_frac :
    algebraMap _ (Loc Ws D) D ^ 4 * cubicAt Wt (xFrac Ws A D) (yFrac Ws B D) =
      algebraMap _ (Loc Ws D) (clearedRel Wt A B D) := by
  rw [xFrac, yFrac, pow_four_mul_cubicAt Wt _ _ _ _ (IsLocalization.Away.mul_invSelf D)]
  exact (map_clearedRel (IsScalarTower.toAlgHom K _ (Loc Ws D)) Wt A B D).symm

/-- **Necessary and sufficient cleared identity.** For `D ≠ 0`, the point
`(A/D, B/D²)` lies on the target cubic over `R_s[1/D]` iff
`B² + a₁ABD + a₃BD² = A³D + a₂A²D² + a₄AD³ + a₆D⁴` holds in `R_s`. -/
theorem cubicAt_frac_eq_zero_iff (hD : D ≠ 0) :
    cubicAt Wt (xFrac Ws A D) (yFrac Ws B D) = 0 ↔ clearedRel Wt A B D = 0 := by
  have hu : IsUnit (algebraMap _ (Loc Ws D) D ^ 4) :=
    (IsLocalization.Away.algebraMap_isUnit D).pow 4
  have hinj : Function.Injective (algebraMap Ws.toAffine.CoordinateRing (Loc Ws D)) :=
    IsLocalization.injective (Loc Ws D) (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  rw [← hu.mul_right_eq_zero, pow_four_mul_cubicAt_frac, map_eq_zero_iff _ hinj]

/-- **The algebra map** `R_t → R_s[1/D]`, `x ↦ A/D`, `y ↦ B/D²`, built from the cleared
identity. -/
noncomputable def fractionMap (h : clearedRel Wt A B D = 0) (hD : D ≠ 0) :
    Wt.toAffine.CoordinateRing →ₐ[K] Loc Ws D :=
  liftPoint Wt (xFrac Ws A D) (yFrac Ws B D) ((cubicAt_frac_eq_zero_iff Wt Ws A B D hD).2 h)

@[simp] theorem fractionMap_xGen (h : clearedRel Wt A B D = 0) (hD : D ≠ 0) :
    fractionMap Wt Ws A B D h hD (xGen Wt) = xFrac Ws A D := liftPoint_xGen ..

@[simp] theorem fractionMap_yGen (h : clearedRel Wt A B D = 0) (hD : D ≠ 0) :
    fractionMap Wt Ws A B D h hD (yGen Wt) = yFrac Ws B D := liftPoint_yGen ..

/-- **Existence criterion.** For `D ≠ 0`, a `K`-algebra map `R_t → R_s[1/D]` with
`x ↦ A/D`, `y ↦ B/D²` exists iff the cleared identity holds in `R_s`. -/
theorem exists_fractionMap_iff (hD : D ≠ 0) :
    (∃ g : Wt.toAffine.CoordinateRing →ₐ[K] Loc Ws D,
        g (xGen Wt) = xFrac Ws A D ∧ g (yGen Wt) = yFrac Ws B D) ↔
      clearedRel Wt A B D = 0 := by
  constructor
  · rintro ⟨g, hx, hy⟩
    rw [← cubicAt_frac_eq_zero_iff Wt Ws A B D hD, ← hx, ← hy]
    exact cubicAt_map Wt g
  · intro h
    exact ⟨fractionMap Wt Ws A B D h hD, by simp, by simp⟩

/-- **Uniqueness.** Any `K`-algebra map with these generator values is `fractionMap`. -/
theorem fractionMap_unique (h : clearedRel Wt A B D = 0) (hD : D ≠ 0)
    (g : Wt.toAffine.CoordinateRing →ₐ[K] Loc Ws D)
    (hx : g (xGen Wt) = xFrac Ws A D) (hy : g (yGen Wt) = yFrac Ws B D) :
    g = fractionMap Wt Ws A B D h hD :=
  algHom_ext Wt (by simp [hx]) (by simp [hy])

/-- The induced morphism of affine schemes `U = Spec R_s[1/D] ⟶ Spec R_t`
(`Spec R_t` is the affine chart `E_t ∖ {O_t}` of the projective target curve). -/
noncomputable def specMorphism (h : clearedRel Wt A B D = 0) (hD : D ≠ 0) :
    AlgebraicGeometry.Spec (CommRingCat.of (Loc Ws D)) ⟶
      AlgebraicGeometry.Spec (CommRingCat.of Wt.toAffine.CoordinateRing) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (fractionMap Wt Ws A B D h hD).toRingHom)

/-- The same morphism with source the basic open `D(D) ⊆ Spec R_s`, i.e. `U ⟶ Spec R_t`. -/
noncomputable def basicOpenMorphism (h : clearedRel Wt A B D = 0) (hD : D ≠ 0) :
    AlgebraicGeometry.Scheme.Opens.toScheme
        (X := AlgebraicGeometry.Spec (CommRingCat.of Ws.toAffine.CoordinateRing))
        (PrimeSpectrum.basicOpen (R := CommRingCat.of Ws.toAffine.CoordinateRing) D) ⟶
      AlgebraicGeometry.Spec (CommRingCat.of Wt.toAffine.CoordinateRing) :=
  CategoryTheory.CategoryStruct.comp
    (AlgebraicGeometry.basicOpenIsoSpecAway
      (R := CommRingCat.of Ws.toAffine.CoordinateRing) D).hom
    (specMorphism Wt Ws A B D h hD)

/-- **Faithful evaluation criterion.** If an injective `K`-algebra map `ev` (e.g. evaluation
into functions on a dense cusp complement) sends `A, B` to `X·ev D, Y·(ev D)²` for a point
`(X, Y)` of the target cubic, the cleared identity holds in `R_s`. No invertibility of
`ev D` is needed. -/
theorem clearedRel_eq_zero_of_eval {F : Type*} [CommRing F] [Algebra K F]
    (ev : Ws.toAffine.CoordinateRing →ₐ[K] F) (hinj : Function.Injective ev) (X Y : F)
    (hc : cubicAt Wt X Y = 0) (hA : ev A = X * ev D) (hB : ev B = Y * ev D ^ 2) :
    clearedRel Wt A B D = 0 := by
  apply hinj
  rw [map_clearedRel, hA, hB, map_zero]
  have e : clearedRel Wt (X * ev D) (Y * ev D ^ 2) (ev D) = ev D ^ 4 * cubicAt Wt X Y := by
    unfold clearedRel cubicAt; ring
  rw [e, hc, mul_zero]

end Fraction

end GateAKernels.TateFraction
