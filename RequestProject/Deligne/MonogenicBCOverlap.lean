import RequestProject.Deligne.MonogenicBCPoly

/-!
# Base change of the overlap of a monogenic cover (worker D, MG5)

For `F₁ ∈ R[y][r]` with `ovP F₁` monic of degree `n + 1` and `R → S`, given `S`-linear overlap
coordinates `Ee` of `S ⊗_R R[y^±][r]/(F₁)` (in `x = y⁻¹`, twisted by `x^{mi}`, e.g.
`P1Cover.eBC01`) with `y`- and `y⁻¹`-multiplication rules `hy`, `hx` and base-change rule `h1`:
* `uO`, `uO_zpow`, `kO`: `S[y^±] → S ⊗ A₀₁`, `y ↦ 1 ⊗ y`; `relO`;
* `EO`: the untwisted coordinates (power basis of `r₁` over `S[y^±]`); `Ee_T`, `kO_smul`,
  `EO_root_pow`, `EO_injective`;
* **`isoO`**: `S ⊗_R A₀₁ ≃ₐ[S] S[y^±][r₁]/(F₁_S)`, with **`isoO_coord`**.

**General.**
-/

noncomputable section
open Polynomial TensorProduct
open LaurentPolynomial (T T_add T_zero eval₂_T)
open scoped LaurentPolynomial
universe u

namespace ArithCoh.Deligne.Mgc

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (F1 : R[X][X])

/-- `y` as a unit of `S ⊗ A₀₁`. -/
def uO : (S ⊗[R] AdjoinRoot (ovP F1))ˣ where
  val := 1 ⊗ₜ AdjoinRoot.of _ (T 1)
  inv := 1 ⊗ₜ AdjoinRoot.of _ (T (-1))
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, ← T_add, add_neg_cancel, T_zero,
      map_one, Algebra.TensorProduct.one_def]
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, ← T_add, neg_add_cancel, T_zero,
      map_one, Algebra.TensorProduct.one_def]

theorem uO_zpow (k : ℤ) :
    ((uO S F1 ^ k : (S ⊗[R] AdjoinRoot (ovP F1))ˣ) : S ⊗[R] AdjoinRoot (ovP F1)) =
      1 ⊗ₜ AdjoinRoot.of _ (T k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero, map_one, Algebra.TensorProduct.one_def]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, show ((uO S F1 : _) : S ⊗[R] AdjoinRoot (ovP F1)) =
      1 ⊗ₜ AdjoinRoot.of _ (T 1) from rfl, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← map_mul, ← T_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, show (((uO S F1)⁻¹ : _) : S ⊗[R] AdjoinRoot (ovP F1)) =
      1 ⊗ₜ AdjoinRoot.of _ (T (-1)) from rfl, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← map_mul, ← T_add, sub_eq_add_neg]

/-- `S[y^±] → S ⊗ A₀₁`. -/
def kO : S[T;T⁻¹] →+* S ⊗[R] AdjoinRoot (ovP F1) :=
  LaurentPolynomial.eval₂ (algebraMap S _) (uO S F1)

theorem kO_C_mul_T (a : S) (k : ℤ) :
    kO S F1 (LaurentPolynomial.C a * T k) = algebraMap S _ a * (1 ⊗ₜ AdjoinRoot.of _ (T k)) := by
  rw [kO, map_mul, LaurentPolynomial.eval₂_C, eval₂_T, uO_zpow]

theorem relO : (ovP (F1.map (gmap R S))).eval₂ (kO S F1) (1 ⊗ₜ AdjoinRoot.root (ovP F1)) = 0 := by
  have hk : (kO S F1).comp (BC.lmap R S).toRingHom =
      (Algebra.TensorProduct.includeRight : AdjoinRoot (ovP F1) →ₐ[R] S ⊗[R] _).toRingHom.comp
        (AdjoinRoot.of (ovP F1)) := by
    refine RingHom.ext fun q => ?_
    induction q using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T k a =>
      change kO S F1 (BC.lmap R S (LaurentPolynomial.C a * T k)) = 1 ⊗ₜ AdjoinRoot.of _ (LaurentPolynomial.C a * T k)
      rw [BC.lmap_C_mul_T, kO_C_mul_T, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul,
        show AdjoinRoot.of (ovP F1) (LaurentPolynomial.C a) = algebraMap R _ a from rfl,
        Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one a,
        Algebra.algebraMap_eq_smul_one a, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul]
  have := Polynomial.hom_eval₂ (ovP F1) (AdjoinRoot.of (ovP F1))
    (Algebra.TensorProduct.includeRight : AdjoinRoot (ovP F1) →ₐ[R] S ⊗[R] _).toRingHom
    (AdjoinRoot.root (ovP F1))
  rw [AdjoinRoot.eval₂_root, map_zero] at this
  rw [ovP_map, eval₂_map, hk]
  exact this.symm


variable {F1} {n m : ℕ} (hF : (ovP F1).Monic) (hd : (ovP F1).natDegree = n + 1)
  (hF' : (ovP (F1.map (gmap R S))).Monic) (hd' : (ovP (F1.map (gmap R S))).natDegree = n + 1)
  (Ee : S ⊗[R] AdjoinRoot (ovP F1) ≃ₗ[S] (Fin (n + 1) → S[T;T⁻¹]))
  (hy : ∀ c, Ee ((1 ⊗ₜ AdjoinRoot.of _ (T 1)) * c) = (T (-1) : S[T;T⁻¹]) • Ee c)
  (hx : ∀ c, Ee ((1 ⊗ₜ AdjoinRoot.of _ (T (-1))) * c) = (T 1 : S[T;T⁻¹]) • Ee c)
  (h1 : ∀ a, Ee (1 ⊗ₜ a) = fun j : Fin (n + 1) => BC.lmap R S (LaurentPolynomial.invert
    (T ((m : ℤ) * (j : ℕ)) * (pb hF hd).repr a j)))

/-- Untwisted overlap coordinates: back to the power basis of `r₁` over `S[y^±]`. -/
def EO : S ⊗[R] AdjoinRoot (ovP F1) →+ (Fin (n + 1) → S[T;T⁻¹]) where
  toFun z i := T (-((m : ℤ) * (i : ℕ))) * LaurentPolynomial.invert (Ee z i)
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp [mul_add]

include hy hx in
theorem Ee_T (k : ℤ) (c : S ⊗[R] AdjoinRoot (ovP F1)) :
    Ee ((1 ⊗ₜ AdjoinRoot.of _ (T k)) * c) = (T (-k) : S[T;T⁻¹]) • Ee c := by
  induction k using Int.induction_on generalizing c with
  | zero => rw [T_zero, map_one, ← Algebra.TensorProduct.one_def, one_mul, neg_zero, T_zero, one_smul]
  | succ k ih =>
    rw [T_add, (AdjoinRoot.of _).map_mul, ← one_mul (1 : S), ← Algebra.TensorProduct.tmul_mul_tmul,
      mul_assoc, ih, hy, smul_smul, ← T_add]
    congr 2; ring
  | pred k ih =>
    rw [sub_eq_add_neg, T_add, (AdjoinRoot.of _).map_mul, ← one_mul (1 : S), ← Algebra.TensorProduct.tmul_mul_tmul,
      mul_assoc, ih, hx, smul_smul, ← T_add]
    congr 2; ring


include hy hx in
theorem kO_smul (b : S[T;T⁻¹]) (z : S ⊗[R] AdjoinRoot (ovP F1)) :
    EO S (m := m) Ee (kO S F1 b * z) = b • EO S (m := m) Ee z := by
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_smul]
  | C_mul_T k a =>
    funext i
    change T _ * LaurentPolynomial.invert (Ee _ i) = LaurentPolynomial.C a * T k *
      (T _ * LaurentPolynomial.invert (Ee z i))
    rw [kO_C_mul_T, mul_assoc, ← Algebra.smul_def, map_smul, Ee_T S Ee hy hx, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, LaurentPolynomial.smul_eq_C_mul, map_mul, map_mul,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]
    ring

include h1 in
theorem EO_root_pow (i : Fin (n + 1)) :
    EO S (m := m) Ee ((1 ⊗ₜ AdjoinRoot.root (ovP F1)) ^ (i : ℕ)) = Pi.single i 1 := by
  funext j
  change T _ * LaurentPolynomial.invert (Ee _ j) = _
  rw [Algebra.TensorProduct.tmul_pow, one_pow, h1]
  dsimp only
  rw [BC.lmap_invert, LaurentPolynomial.involutive_invert, map_mul,
    lmap_T, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, ← pb_apply hF hd,
    Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- The lift `AdjoinRoot (ovP F₁_S) → S ⊗ A₀₁`, `y ↦ 1 ⊗ y`, `r₁ ↦ 1 ⊗ r₁`. -/
def liftO : AdjoinRoot (ovP (F1.map (gmap R S))) →ₐ[S] S ⊗[R] AdjoinRoot (ovP F1) :=
  { AdjoinRoot.lift (kO S F1) (1 ⊗ₜ AdjoinRoot.root (ovP F1)) (relO S F1) with
    commutes' := fun s => by
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (ovP (F1.map (gmap R S)))
        (LaurentPolynomial.C s)) = _
      rw [AdjoinRoot.lift_of, kO, LaurentPolynomial.eval₂_C] }

include hy hx h1 in
theorem liftO_coord (w : AdjoinRoot (ovP (F1.map (gmap R S)))) :
    EO S (m := m) Ee (liftO S w) = (pb hF' hd').equivFun w :=
  coord_lift (Z := S ⊗[R] AdjoinRoot (ovP F1)) hF' hd' (kO S F1) _ (relO S F1) (EO S (m := m) Ee)
    (kO_smul S Ee hy hx) (EO_root_pow S hF hd Ee h1) w

theorem EO_injective : Function.Injective (EO S (m := m) Ee) := fun a b h => Ee.injective <|
  funext fun i => by
    have := congrFun h i
    change T _ * LaurentPolynomial.invert (Ee a i) = T _ * LaurentPolynomial.invert (Ee b i) at this
    have h2 := congrArg (fun p => LaurentPolynomial.invert (T ((m : ℤ) * (i : ℕ)) * p)) this
    simp only [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul] at h2
    rwa [LaurentPolynomial.involutive_invert, LaurentPolynomial.involutive_invert] at h2

include hy hx h1 hF' hd' in
theorem liftO_bijective : Function.Bijective (liftO S (F1 := F1)) := by
  have hc := liftO_coord S hF hd hF' hd' Ee hy hx h1
  refine ⟨fun a b hab => (pb hF' hd').equivFun.injective (by rw [← hc, ← hc, hab]), fun z => ?_⟩
  refine ⟨(pb hF' hd').equivFun.symm (EO S (m := m) Ee z), EO_injective S (m := m) Ee ?_⟩
  rw [hc, LinearEquiv.apply_symm_apply]

/-- **Base change of the overlap**: `S ⊗_R R[y^±][r₁]/(F₁) ≃ₐ[S] S[y^±][r₁]/(F₁_S)`. -/
def isoO : S ⊗[R] AdjoinRoot (ovP F1) ≃ₐ[S] AdjoinRoot (ovP (F1.map (gmap R S))) :=
  (AlgEquiv.ofBijective (liftO S (F1 := F1)) (liftO_bijective S hF hd hF' hd' Ee hy hx h1)).symm

include hy hx h1 in
theorem isoO_coord (a : S ⊗[R] AdjoinRoot (ovP F1)) :
    (pb hF' hd').equivFun (isoO S hF hd hF' hd' Ee hy hx h1 a) = EO S (m := m) Ee a := by
  rw [← liftO_coord S hF hd hF' hd' Ee hy hx h1]
  congr 1
  exact (AlgEquiv.ofBijective (liftO S (F1 := F1))
    (liftO_bijective S hF hd hF' hd' Ee hy hx h1)).apply_symm_apply a

end ArithCoh.Deligne.Mgc
