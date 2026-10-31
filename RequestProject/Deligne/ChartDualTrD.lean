import RequestProject.Deligne.ChartKaehlerDual
import RequestProject.Deligne.OmegaPrincipalChart

/-!
# A06 M11d: `Hom_{k[X]}(A, k[X]) = trD x`, and the `k[X]`-linear chart Kähler dual

* `trD_poly`, **`dualTrD`**: `Module.Dual k[X] A ≃ₗ[k] trD x` (`x = algebraMap X`; restriction of
  scalars, `p • a = p(x) a`);
* **`kdualX`**: M10's `chartKaehlerDual` as a `k[X]`-linear equivalence, including `A = 0`, with
  `kdualX_apply : algebraMap (kdualX ω c) = Tr_{L/k(X)}(c · ω/dx)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.RR.P1C.OP

section dual
variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [IsScalarTower k k[X] A]

/-- A `k`-linear functional commuting with `x` is `k[X]`-linear. -/
lemma trD_poly {η : A →ₗ[k] k[X]} (hη : η ∈ trD (R := k) (algebraMap k[X] A X)) (p : k[X]) (a : A) :
    η (p • a) = p * η a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_mul]
  | monomial n c =>
    have h : (C c * X ^ n : k[X]) • a = c • ((algebraMap k[X] A X) ^ n * a) := by
      rw [Algebra.smul_def, map_mul, map_pow, mul_assoc, Algebra.smul_def (A := A) c,
        IsScalarTower.algebraMap_apply k k[X] A c, Polynomial.algebraMap_eq]
    rw [← C_mul_X_pow_eq_monomial, h, map_smul, trD_pow hη, smul_eq_C_mul, mul_assoc]

/-- **`Hom_{k[X]}(A, k[X]) = trD x`** (restriction of scalars). -/
def dualTrD : Module.Dual k[X] A ≃ₗ[k] trD (R := k) (algebraMap k[X] A X) where
  toFun φ := ⟨φ.restrictScalars k, fun a => by
    change φ (algebraMap k[X] A X * a) = X * φ a
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]⟩
  invFun η :=
    { toFun := η.1
      map_add' := η.1.map_add
      map_smul' := fun p a => by rw [RingHom.id_apply, smul_eq_mul]; exact trD_poly η.2 p a }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma dualTrD_apply (φ : Module.Dual k[X] A) (a : A) : (dualTrD φ).1 a = φ a := rfl

end dual
section kdual
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [Module.Free k[X] A] (hA : LocCyc k A)

local notation "K" => FractionRing k[X]

theorem exists_kdualX : ∃ e : Ω[A⁄k] ≃ₗ[k[X]] Module.Dual k[X] A, ∀ ω c,
    algebraMap k[X] K (e ω c) = Algebra.trace K (Lf k A) (algebraMap A (Lf k A) c * nu hA ω) := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · haveI : Subsingleton Ω[A⁄k] := Module.subsingleton A _
    haveI : Subsingleton (Module.Dual k[X] A) :=
      ⟨fun φ ψ => LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
    refine ⟨LinearEquiv.ofBijective (0 : Ω[A⁄k] →ₗ[k[X]] Module.Dual k[X] A)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩, fun ω c => ?_⟩
    rw [Subsingleton.elim c 0, map_zero, map_zero, map_zero, zero_mul, map_zero]
  · exact ⟨LinearEquiv.ofBijective (Phi hA) (Phi_bijective hA), algebraMap_Phi hA⟩

/-- **The chart Kähler dual, `k[X]`-linearly**: `Ω_{A/k} ≃ Hom_{k[X]}(A, k[X])`,
`ω ↦ (c ↦ Tr_{L/k(X)}(c · ω/dx))`. -/
def kdualX : Ω[A⁄k] ≃ₗ[k[X]] Module.Dual k[X] A := (exists_kdualX hA).choose

theorem kdualX_apply (ω : Ω[A⁄k]) (c : A) :
    algebraMap k[X] K (kdualX hA ω c) = Algebra.trace K (Lf k A) (algebraMap A (Lf k A) c * nu hA ω) :=
  (exists_kdualX hA).choose_spec ω c

end kdual

end ArithCoh.Deligne.A06.LC
