import RequestProject.Deligne.RROmega

/-!
# The trace dual of a free chart algebra: `Hom_{R[x]}(A, R[x])` (worker I)

For an `R`-algebra `A` with an element `x` and coordinates `e : A ≅ R[x]^d` that are
`R[x]`-linear (`e(x a) = X · e a`, i.e. `A` is free over `R[x]` with frame `bⱼ = e⁻¹(eⱼ)`):
* `trD x`: `Hom_{R[x]}(A, R[x])`, the `R`-linear functionals commuting with `x`;
* `trD_expand`: such a functional is `φ(a) = Σⱼ (e a)ⱼ φ(bⱼ)`;
* `trDEv`: `Hom_{R[x]}(A, R[x]) ≅ R[x]^d`, `φ ↦ (φ(bⱼ))ⱼ`;
* `trDualMap x η hη`: `a ↦ η(a ·)`, `A → Hom_{R[x]}(A, R[x])`. The trace dual is **principal
  with generator `η`** iff this map is bijective;
* **`principal_iff`**: that holds iff the dual coordinates `cdual e η : a ↦ (η(a bᵢ))ᵢ` are
  bijective (perfectness of the pairing `(a, b) ↦ η(ab)`).

**General**: any commutative ring `R`, any such `A`.
-/

noncomputable section
open Polynomial Matrix
universe u

namespace ArithCoh.Deligne.RR.P1C.OP

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {d : ℕ}
  (x : A) (e : A ≃ₗ[R] (Fin d → R[X]))

/-- `Hom_{R[x]}(A, R[x])`, `x` acting on `A` through `x`: the `R`-linear functionals
commuting with `x`. -/
def trD : Submodule R (A →ₗ[R] R[X]) where
  carrier := {φ | ∀ a, φ (x * a) = X * φ a}
  add_mem' {φ ψ} hφ hψ a := by simp [hφ a, hψ a, mul_add]
  zero_mem' a := by simp
  smul_mem' c φ hφ a := by simp [hφ a]

/-- The frame `bⱼ = e⁻¹(eⱼ)` of the free module `A ≅ R[x]^d`. -/
abbrev fr (j : Fin d) : A := e.symm (Pi.single j 1)

/-- `a ↦ η(a · −)`: the `A`-module map `A → Hom_{R[x]}(A, R[x])` of the functional `η`. Principality
of the trace dual with generator `η` is the bijectivity of this map. -/
def trDualMap (η : A →ₗ[R] R[X]) (hη : η ∈ trD (R := R) x) : A →ₗ[R] trD (R := R) x :=
  LinearMap.codRestrict (trD (R := R) x) (LinearMap.llcomp R A A R[X] η ∘ₗ LinearMap.mul R A) fun a b => by
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mul_apply']
    rw [mul_left_comm, hη]

/-- The dual coordinates `δ(a)ᵢ = η(a bᵢ)` of `η`. -/
def cdual (η : A →ₗ[R] R[X]) : A →ₗ[R] (Fin d → R[X]) :=
  LinearMap.pi fun i => η ∘ₗ LinearMap.mulRight R (fr e i)

variable {x e}
variable (he : ∀ a, e (x * a) = (X : R[X]) • e a)
include he

theorem symm_X_smul (v : Fin d → R[X]) : e.symm ((X : R[X]) • v) = x * e.symm v :=
  e.injective (by rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

theorem symm_Xpow_smul (k : ℕ) (v : Fin d → R[X]) :
    e.symm (((X : R[X]) ^ k) • v) = x ^ k * e.symm v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ', SemigroupAction.mul_smul, symm_X_smul he, ih, pow_succ', mul_assoc]

omit he in
theorem trD_pow {φ : A →ₗ[R] R[X]} (hφ : φ ∈ trD x) (k : ℕ) (a : A) :
    φ (x ^ k * a) = X ^ k * φ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hφ, ih, pow_succ', mul_assoc]

theorem trD_smul {φ : A →ₗ[R] R[X]} (hφ : φ ∈ trD x) (p : R[X]) (v : Fin d → R[X]) :
    φ (e.symm (p • v)) = p * φ (e.symm v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, map_add, hp, hq, add_mul]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, SemigroupAction.mul_smul, ← algebraMap_eq, algebraMap_smul, map_smul,
      map_smul, symm_Xpow_smul he, trD_pow hφ, algebraMap_eq, smul_eq_C_mul, mul_assoc]

/-- **An `R[x]`-linear functional on `A ≅ R[x]^d` is determined by the frame**:
`φ(a) = Σⱼ (e a)ⱼ φ(bⱼ)`. -/
theorem trD_expand {φ : A →ₗ[R] R[X]} (hφ : φ ∈ trD x) (a : A) :
    φ a = ∑ j, e a j * φ (fr e j) := by
  have hv : e a = ∑ j, e a j • (Pi.single j 1 : Fin d → R[X]) := by
    funext i; simp [Pi.single_apply]
  conv_lhs => rw [← e.symm_apply_apply a, hv]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => trD_smul he hφ _ _

/-- **`Hom_{R[x]}(A, R[x]) ≅ R[x]^d`**, `φ ↦ (φ(bⱼ))ⱼ`, for `A` free over `R[x]` with frame `bⱼ`. -/
def trDEv : trD (R := R) x ≃ₗ[R] (Fin d → R[X]) where
  toFun φ j := φ.1 (fr e j)
  map_add' φ ψ := rfl
  map_smul' c φ := rfl
  invFun v := ⟨∑ j, LinearMap.mulRight R (v j) ∘ₗ LinearMap.proj j ∘ₗ e.toLinearMap, fun a => by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.proj_apply, LinearMap.mulRight_apply, he, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]⟩
  left_inv φ := Subtype.ext <| LinearMap.ext fun a => by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.proj_apply, LinearMap.mulRight_apply]
    exact (trD_expand he φ.2 a).symm
  right_inv v := funext fun i => by
    simp [fr, Pi.single_apply]

theorem cdual_eq (η : A →ₗ[R] R[X]) (hη : η ∈ trD x) (a : A) :
    cdual e η a = trDEv he (trDualMap x η hη a) := by
  funext i; simp [cdual, trDEv, trDualMap]

/-- **Principal trace dual ⟺ perfect dual coordinates**: `η` generates `Hom_{R[x]}(A, R[x])`
freely as an `A`-module iff `a ↦ (η(a bᵢ))ᵢ` is bijective. -/
theorem principal_iff (η : A →ₗ[R] R[X]) (hη : η ∈ trD x) :
    Function.Bijective (trDualMap x η hη) ↔ Function.Bijective (cdual e η) := by
  have h : ⇑(cdual e η) = ⇑(trDEv he) ∘ ⇑(trDualMap x η hη) := funext (cdual_eq he η hη)
  rw [h]
  exact ⟨fun hb => (trDEv he).bijective.comp hb, fun hb =>
    (Function.Bijective.of_comp_iff' (trDEv he).bijective _).mp hb⟩

end ArithCoh.Deligne.RR.P1C.OP
