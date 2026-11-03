import RequestProject.Deligne.MonogenicKaehler
import RequestProject.Deligne.MonogenicTrace

/-!
# A06 M6: the fundamental local isomorphism `Ω_{B/k} ≅ Hom_A(B, A)` for monogenic `B`

* `ellE`: `A[X]/(f) ≅ Hom_A(A[X]/(f), A)`, `z ↦ ℓ(z ·)` (Euler's functional, `Mgc.deltaE`);
* **`kaehlerDual`**: for `f` monic, `Ω_{A/k} = A dx` and `α f'(θ) + β f^d(θ) = 1`,
  `Ω_{B/k} ≃ₗ[k] Hom_A(B, A)`, `ω ↦ ℓ(ψ(ω) ·)` (`kaehlerDual_apply`, `kaehlerDual_D`);
* **`trace_eq_kaehlerDual`**: `Φ(ω)(f'(θ) c) = Tr_{B/A}(c ψ(ω))`, i.e. `Φ(ω) = Tr(· ω/dx)`;
* `polynomial_D_eq`: `dp = p' dX` in `Ω_{k[X]/k}` (the hypothesis `hΩ` for `A = k[X]`).

**General**: any commutative rings.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.MK

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (d : Derivation k A A) (f : A[X])

section dual
variable {B : Type u} [CommRing B] {f : B[X]} (hf : f.Monic) {n : ℕ} (hd : f.natDegree = n + 1)

/-- **The trace dual of a monogenic algebra is free on Euler's functional**:
`z ↦ ℓ(z ·)`, `A[X]/(f) ≅ Hom_A(A[X]/(f), A)`. -/
def ellE : AdjoinRoot f ≃ₗ[B] Module.Dual B (AdjoinRoot f) :=
  (Mgc.deltaE hf hd).trans ((Mgc.pb hf hd).constr B)

lemma ellE_apply (z c : AdjoinRoot f) : ellE hf hd z c = Mgc.ell hf hd (z * c) := by
  change ((Mgc.pb hf hd).constr B (Mgc.delta hf hd z)) c = _
  have h : (Mgc.pb hf hd).constr B (Mgc.delta hf hd z) =
      Mgc.ell hf hd ∘ₗ LinearMap.mulLeft B z :=
    (Mgc.pb hf hd).ext fun i => by
      rw [Module.Basis.constr_basis, Mgc.delta_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Mgc.pb_apply]
  rw [h, LinearMap.comp_apply, LinearMap.mulLeft_apply]

end dual

section main
variable {x : A} (hdx : d x = 1)
  (hΩ : ∀ a : A, KaehlerDifferential.D k A a = d a • KaehlerDifferential.D k A x)
  (hf : f.Monic) {n : ℕ} (hd : f.natDegree = n + 1)
  {α β : AdjoinRoot f}
  (hαβ : α * AdjoinRoot.mk f (derivative f) + β * AdjoinRoot.mk f (mc d f) = 1)

/-- **The fundamental local isomorphism, monogenic case**: `Ω_{B/k} ≅ Hom_A(B, A)`,
`ω ↦ (c ↦ Tr_{B/A}(c · ω/dx))`, for `B = A[X]/(f)`, `f` monic, `Ω_{A/k} = A dx` and the
Jacobian condition `(f'(θ), f^d(θ)) = B`. -/
def kaehlerDual : Ω[AdjoinRoot f⁄k] ≃ₗ[k] Module.Dual A (AdjoinRoot f) :=
  ((psiE d f hdx hΩ hαβ).restrictScalars k).trans ((ellE hf hd).restrictScalars k)

lemma kaehlerDual_apply (ω : Ω[AdjoinRoot f⁄k]) (c : AdjoinRoot f) :
    kaehlerDual d f hdx hΩ hf hd hαβ ω c = Mgc.ell hf hd (psi d f ω * c) :=
  ellE_apply hf hd _ c

lemma kaehlerDual_D (b a c : AdjoinRoot f) :
    kaehlerDual d f hdx hΩ hf hd hαβ (b • KaehlerDifferential.D k (AdjoinRoot f) a) c =
      Mgc.ell hf hd (b * del d f a * c) := by
  rw [kaehlerDual_apply, map_smul, psi_D, smul_eq_mul]

/-- **Trace form**: `Φ(ω)(f'(θ) c) = Tr_{B/A}(c · ψ(ω))`, i.e. `Φ(ω) = Tr(· ω/dx)` with
`ω/dx = ψ(ω)/f'(θ)` (Euler, `Mgc.trace_eq_ell`). -/
lemma trace_eq_kaehlerDual (ω : Ω[AdjoinRoot f⁄k]) (c : AdjoinRoot f) :
    Algebra.trace A (AdjoinRoot f) (c * psi d f ω) =
      kaehlerDual d f hdx hΩ hf hd hαβ ω (AdjoinRoot.mk f (derivative f) * c) := by
  rw [Mgc.trace_eq_ell hf hd, kaehlerDual_apply]; ring_nf

end main

/-- `Ω_{k[X]/k} = k[X] dX` with `dp = p' dX`: the hypothesis of `kaehlerDual` for `A = k[X]`. -/
lemma polynomial_D_eq (k : Type u) [CommRing k] (p : k[X]) :
    KaehlerDifferential.D k k[X] p =
      (derivative' : Derivation k k[X] k[X]) p • KaehlerDifferential.D k k[X] X := by
  have h : KaehlerDifferential.D k k[X] =
      (LinearMap.toSpanSingleton k[X] _ (KaehlerDifferential.D k k[X] X)).compDer derivative' :=
    Polynomial.derivation_ext (by
      change _ = (derivative' : Derivation k k[X] k[X]) X • KaehlerDifferential.D k k[X] X
      rw [derivative'_apply, derivative_X, one_smul])
  exact congrArg (fun D : Derivation k k[X] Ω[k[X]⁄k] => D p) h

end ArithCoh.Deligne.A06.MK
