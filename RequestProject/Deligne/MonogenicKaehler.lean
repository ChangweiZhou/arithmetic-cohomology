import RequestProject.Deligne.MonogenicAlg
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Kaehler.Basic

/-!
# A06 M6: Kähler differentials of a monogenic algebra with the Jacobian condition

For a `k`-algebra `A` with a `k`-derivation `d` and `x ∈ A` such that `d x = 1` and
`Ω_{A/k} = A dx` with `da = d(a) dx` (`hΩ`), and `B = A[X]/(f)`, `θ` the root:
* `mc d`: coefficientwise derivative `g ↦ g^d` on `A[X]`;
* `del d f`: the `k`-derivation `δ(g(θ)) = g^d(θ) f'(θ) − g'(θ) f^d(θ)` of `B` (`del_mk`),
  i.e. `δ = f'(θ) · d/dx` (well defined since `δ₀(f) = 0`);
* `psi d f : Ω_{B/k} → B`, `b • da ↦ b δ(a)` ("`ω ↦ f'(θ) ω/dx`");
* `D_mk`: `d(g(θ)) = g^d(θ) dx + g'(θ) dθ`; `rel`: `f^d(θ) dx + f'(θ) dθ = 0`;
* **`psiE`**: if `α f'(θ) + β f^d(θ) = 1` (the Jacobian condition), `ψ` is an isomorphism
  `Ω_{B/k} ≃ₗ[B] B` with inverse `b ↦ b (α dx − β dθ)` (`psi_iota`, `iota_psi`).

**General**: any commutative rings; no fields, no fraction rings, no smoothness.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.MK

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (d : Derivation k A A) (f : A[X])

/-- The coefficientwise derivative `g ↦ g^d`. -/
def mc : Derivation k A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

@[simp] lemma coeff_mc (g : A[X]) (i : ℕ) : (mc d g).coeff i = d (g.coeff i) := rfl

@[simp] lemma mc_C (a : A) : mc d (C a) = C (d a) := by
  ext i; simp [coeff_C]; split_ifs <;> simp

@[simp] lemma mc_X : mc d (X : A[X]) = 0 := by
  ext i; simp [coeff_X]; split_ifs <;> simp

/-- `δ₀(g) = g^d f' − g' f^d` on `A[X]`. -/
def del0 : Derivation k A[X] A[X] :=
  derivative f • mc d - mc d f • (derivative' : Derivation A A[X] A[X]).restrictScalars k

lemma del0_apply (g : A[X]) : del0 d f g = derivative f * mc d g - mc d f * derivative g := rfl

lemma del0_self : del0 d f f = 0 := by rw [del0_apply]; ring

lemma del0_hd : ∀ g, (AdjoinRoot.mkₐ f).restrictScalars k g = 0 →
    (AdjoinRoot.mkₐ f).restrictScalars k (del0 d f g) = 0 := fun g hg => by
  change AdjoinRoot.mk f g = 0 at hg
  change AdjoinRoot.mk f (del0 d f g) = 0
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hg
  rw [Derivation.leibniz, del0_self, smul_zero, add_zero, smul_eq_mul, map_mul,
    AdjoinRoot.mk_self, zero_mul]

/-- The derivation `δ` of `B = A[X]/(f)`: `δ(g(θ)) = g^d(θ) f'(θ) − g'(θ) f^d(θ)`, i.e.
`δ = f'(θ) · d/dx` where `d/dx` extends `d` with `dθ/dx = −f^d/f'`. -/
def del : Derivation k (AdjoinRoot f) (AdjoinRoot f) :=
  Derivation.liftOfSurjective (f := (AdjoinRoot.mkₐ f).restrictScalars k) (AdjoinRoot.mk_surjective (g := f)) (del0_hd d f)

lemma del_mk (g : A[X]) : del d f (AdjoinRoot.mk f g) =
    AdjoinRoot.mk f (derivative f) * AdjoinRoot.mk f (mc d g) -
      AdjoinRoot.mk f (mc d f) * AdjoinRoot.mk f (derivative g) := by
  have := Derivation.liftOfSurjective_apply (f := (AdjoinRoot.mkₐ f).restrictScalars k) (AdjoinRoot.mk_surjective (g := f)) (del0_hd d f) g
  simp only [AlgHom.coe_restrictScalars', AdjoinRoot.coe_mkₐ] at this
  rw [del, this, del0_apply, map_sub, map_mul, map_mul]


lemma mc_C_mul_X_pow (a : A) (n : ℕ) : mc d (C a * X ^ n) = C (d a) * X ^ n := by
  ext i; simp only [coeff_mc, coeff_C_mul_X_pow]; split_ifs <;> simp

section kaehler
variable {x : A} (hdx : d x = 1)
  (hΩ : ∀ a : A, KaehlerDifferential.D k A a = d a • KaehlerDifferential.D k A x)

local notation "B" => AdjoinRoot f
local notation "θ" => AdjoinRoot.root f
local notation "DB" => KaehlerDifferential.D k (AdjoinRoot f)

/-- `ψ : Ω_{B/k} → B`, `b • da ↦ b δ(a)`: "`ω ↦ f'(θ) · ω/dx`". -/
def psi : Ω[B⁄k] →ₗ[B] B := (del d f).liftKaehlerDifferential

lemma psi_D (a : B) : psi d f (DB a) = del d f a := Derivation.liftKaehlerDifferential_comp_D _ _

include hΩ in
lemma D_algebraMap (a : A) : DB (algebraMap A B a) = algebraMap A B (d a) • DB (algebraMap A B x) := by
  have h := congrArg (KaehlerDifferential.map k k A B) (hΩ a)
  rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D] at h
  rw [h, algebraMap_smul]

include hΩ in
/-- `d(g(θ)) = g^d(θ) dx + g'(θ) dθ` in `Ω_{B/k}`. -/
lemma D_mk (g : A[X]) : DB (AdjoinRoot.mk f g) =
    AdjoinRoot.mk f (mc d g) • DB (algebraMap A B x) + AdjoinRoot.mk f (derivative g) • DB θ := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_smul]; abel
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mc_C_mul_X_pow, derivative_C_mul_X_pow]
    simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_natCast]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rw [show AdjoinRoot.of f a = algebraMap A B a from rfl, D_algebraMap d f hΩ]
    rw [show AdjoinRoot.of f (d a) = algebraMap A B (d a) from rfl, add_comm]
    congr 1
    · rw [smul_smul, mul_comm]
    · rw [mul_smul, ← Nat.cast_smul_eq_nsmul B n, smul_smul]

local notation "Fd" => AdjoinRoot.mk f (derivative f)
local notation "Gd" => AdjoinRoot.mk f (mc d f)

include hdx in
lemma psi_x : psi d f (DB (algebraMap A B x)) = Fd := by
  rw [psi_D, show algebraMap A B x = AdjoinRoot.mk f (C x) from rfl, del_mk, mc_C, hdx,
    derivative_C, map_zero, mul_zero, sub_zero, map_one, map_one, mul_one]

lemma psi_root : psi d f (DB θ) = -Gd := by
  rw [psi_D, ← AdjoinRoot.mk_X, del_mk, mc_X, derivative_X, map_zero, mul_zero, map_one, mul_one,
    zero_sub]

include hΩ in
/-- The relation `f^d(θ) dx + f'(θ) dθ = d(f(θ)) = 0`. -/
lemma rel : Gd • DB (algebraMap A B x) + Fd • DB θ = 0 := by
  rw [← D_mk d f hΩ, AdjoinRoot.mk_self, map_zero]


/-- The inverse `b ↦ b (α dx − β dθ)` of `ψ` under the unimodularity `α f'(θ) + β f^d(θ) = 1`. -/
def iota (α β : B) : B →ₗ[B] Ω[B⁄k] :=
  LinearMap.toSpanSingleton B _ (α • DB (algebraMap A B x) - β • DB θ)

include hdx in
lemma psi_iota {α β : B} (hαβ : α * Fd + β * Gd = 1) (b : B) : psi d f (iota (k := k) (x := x) f α β b) = b := by
  rw [iota, LinearMap.toSpanSingleton_apply, map_smul, map_sub, map_smul, map_smul, psi_x d f hdx,
    psi_root, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_neg, sub_neg_eq_add, hαβ, mul_one]

include hΩ in
lemma iota_psi {α β : B} (hαβ : α * Fd + β * Gd = 1) (ω : Ω[B⁄k]) : iota (k := k) (x := x) f α β (psi d f ω) = ω := by
  suffices h : iota (k := k) (x := x) f α β ∘ₗ psi d f = LinearMap.id from
    congrArg (fun F => F ω) h
  ext a
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  change iota (k := k) (x := x) f α β (psi d f (DB (AdjoinRoot.mk f g))) = DB (AdjoinRoot.mk f g)
  rw [psi_D, del_mk, iota, LinearMap.toSpanSingleton_apply]
  rw [D_mk d f hΩ]
  have hr := rel d f hΩ
  set P := DB (algebraMap A B x)
  set Q := DB θ
  set u := AdjoinRoot.mk f (mc d g)
  set v := AdjoinRoot.mk f (derivative g)
  have e1 : u • P + v • Q = (u * (α * Fd + β * Gd)) • P + (v * (α * Fd + β * Gd)) • Q := by
    rw [hαβ, mul_one, mul_one]
  rw [e1]
  linear_combination (norm := module) (-(v * α + u * β)) • hr

/-- **`Ω_{B/k} ≅ B`** for `B = A[X]/(f)` when `Ω_{A/k} = A dx` and `(f'(θ), f^d(θ)) = B`:
`ω ↦ f'(θ) · ω/dx`. -/
def psiE {α β : B} (hαβ : α * Fd + β * Gd = 1) : Ω[B⁄k] ≃ₗ[B] B where
  __ := psi d f
  invFun := iota (k := k) (x := x) f α β
  left_inv := iota_psi d f hΩ hαβ
  right_inv := psi_iota d f hdx hαβ

lemma psiE_apply {α β : B} (hαβ : α * Fd + β * Gd = 1) (ω : Ω[B⁄k]) :
    psiE d f hdx hΩ hαβ ω = psi d f ω := rfl

end kaehler

end ArithCoh.Deligne.A06.MK
