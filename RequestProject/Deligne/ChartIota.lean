import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Tower

/-!
# A06 M11a: `ι : k(X) ≃ k(X)`, `X ↦ 1/X`, and `k[x^±] → k(X)`

* `jinv : k[X] → k(X)`, `p ↦ p(1/X)`, injective (`eval₂_reverse_mul_pow`);
* **`iotaK`**: the involution `X ↦ 1/X` of `k(X)` (`iotaKHom_iotaKHom`);
* **`lmap`**: `k[T;T⁻¹] → k(X)`, `T ↦ X`, injective, with `lmap_invert_toLaurent` and
  **`lmap_twist`**: `lmap (x⁻² q(x⁻¹)) = X⁻² ι(q)`.
-/

noncomputable section
open Polynomial LaurentPolynomial
universe u
namespace ArithCoh.Deligne.A06.LC

variable (k : Type u) [Field k]

local notation "K" => FractionRing k[X]

/-- The image of `X` in `k(X)`. -/
abbrev XK : K := algebraMap k[X] K X

lemma XK_ne_zero : XK k ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero X_ne_zero)

lemma eval₂_XK (p : k[X]) : eval₂ (algebraMap k K) (XK k) p = algebraMap k[X] K p := by
  rw [← aeval_def, aeval_algebraMap_apply, aeval_X_left_apply]

lemma algebraMap_C_K (c : k) : algebraMap k[X] K (C c) = algebraMap k K c := by
  rw [IsScalarTower.algebraMap_apply k k[X] K, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- `p ↦ p(1/X)`, `k[X] → k(X)`. -/
def jinv : k[X] →+* K := eval₂RingHom (algebraMap k K) (XK k)⁻¹

lemma jinv_X : jinv k X = (XK k)⁻¹ := eval₂_X _ _
lemma jinv_C (c : k) : jinv k (C c) = algebraMap k K c := eval₂_C _ _

lemma jinv_injective : Function.Injective (jinv k) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  letI : Invertible (XK k)⁻¹ := invertibleOfNonzero (inv_ne_zero (XK_ne_zero k))
  have h := eval₂_reverse_mul_pow (algebraMap k K) (XK k)⁻¹ p
  rw [show ⅟((XK k)⁻¹) = XK k from by rw [invOf_eq_inv, inv_inv], eval₂_XK] at h
  change _ = jinv k p at h
  rw [hp, mul_eq_zero, IsFractionRing.to_map_eq_zero_iff, reverse_eq_zero] at h
  rcases h with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff'.mp h).1 (inv_ne_zero (XK_ne_zero k))

/-- The ring hom `ι : k(X) → k(X)`, `X ↦ 1/X`. -/
def iotaKHom : K →+* K := IsFractionRing.lift (jinv_injective k)

lemma iotaKHom_algebraMap (p : k[X]) : iotaKHom k (algebraMap k[X] K p) = jinv k p :=
  IsFractionRing.lift_algebraMap _ _

lemma iotaKHom_iotaKHom (q : K) : iotaKHom k (iotaKHom k q) = q := by
  have : (iotaKHom k).comp (iotaKHom k) = RingHom.id K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors k[X]) (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · simp only [RingHom.comp_apply, iotaKHom_algebraMap, jinv_C, RingHom.id_apply, ← algebraMap_C_K]
    · simp only [RingHom.comp_apply, iotaKHom_algebraMap, jinv_X, map_inv₀, RingHom.id_apply, inv_inv]
  exact congrArg (· q) this

/-- **`ι : k(X) ≃ k(X)`, `X ↦ 1/X`** (an involution). -/
def iotaK : K ≃+* K := RingEquiv.ofRingHom (iotaKHom k) (iotaKHom k)
  (RingHom.ext (iotaKHom_iotaKHom k)) (RingHom.ext (iotaKHom_iotaKHom k))

lemma iotaK_apply (q : K) : iotaK k q = iotaKHom k q := rfl
lemma iotaK_symm_apply (q : K) : (iotaK k).symm q = iotaKHom k q := rfl

/-- `k[x^±] → k(X)`, `T ↦ X`. -/
def lmap : k[T;T⁻¹] →+* K :=
  IsLocalization.Away.lift (X : k[X]) (S := k[T;T⁻¹]) (g := algebraMap k[X] K) (XK_ne_zero k).isUnit

lemma lmap_toLaurent (p : k[X]) : lmap k (toLaurent p) = algebraMap k[X] K p :=
  IsLocalization.Away.lift_eq (X : k[X]) _ p

lemma lmap_T (n : ℤ) : lmap k (T n) = XK k ^ n := by
  have h1 : lmap k (T 1) = XK k := by
    rw [← Polynomial.toLaurent_X, lmap_toLaurent]
  have hT : ∀ m : ℕ, lmap k (T m) = XK k ^ m := fun m => by
    rw [← Polynomial.toLaurent_X_pow, lmap_toLaurent, map_pow]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [hT, zpow_natCast]
  · have h : lmap k (T (-(m : ℤ))) * lmap k (T m) = 1 := by
      rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
    rw [hT] at h
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h

lemma lmap_injective : Function.Injective (lmap k) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  induction f using LaurentPolynomial.induction_on_mul_T with | _ p n
  rw [map_mul, lmap_toLaurent, lmap_T, mul_eq_zero, IsFractionRing.to_map_eq_zero_iff] at hf
  rcases hf with rfl | h
  · simp
  · exact absurd h (zpow_ne_zero _ (XK_ne_zero k))

lemma lmap_invert_toLaurent (p : k[X]) : lmap k (invert (toLaurent p)) = jinv k p := by
  have : (lmap k).comp ((invert (R := k)).toRingEquiv.toRingHom.comp Polynomial.toLaurent) = jinv k := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.toLaurent_C, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, invert_C, jinv_C]
      rw [← Polynomial.toLaurent_C, lmap_toLaurent, algebraMap_C_K]
    · simp [lmap_T, jinv_X]
  exact congrArg (· p) this

/-- `lmap (x⁻² · q(x⁻¹)) = X⁻² ι(q)`. -/
lemma lmap_twist (q : k[X]) :
    lmap k (T (-2) * invert (toLaurent q)) = (XK k ^ 2)⁻¹ * iotaK k (algebraMap k[X] K q) := by
  rw [map_mul, lmap_T, lmap_invert_toLaurent, iotaK_apply, iotaKHom_algebraMap, zpow_neg]
  rfl

end ArithCoh.Deligne.A06.LC
