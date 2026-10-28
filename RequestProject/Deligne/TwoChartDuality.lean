import RequestProject.Deligne.TwoChart
import RequestProject.Deligne.DualComplex
import RequestProject.Deligne.TwoTermComp

/-!
# Serre duality in two-chart Čech form, from a residue pairing (D4b-2, part 2)

Over any commutative ring `R`. We have two line bundles on a two-chart relative curve: `L` with
Čech data `(M₀, M₁, M₀₁; r₀, r₁)`, and `L' = ω ⊗ L^{-1}` with Čech data `(N₀, N₁, N₀₁; s₀, s₁)`.
A **residue pairing** is `β : M₀₁ × N₀₁ → R`, `β(c, c') = Res(c · c')`. It must satisfy the
residue theorem in the form it takes on the cover:

* `β(r₀ m, s₀ n) = 0`: a form regular on `U₀` has no residue;
* `β(r₁ m, s₁ n) = 0`: the same on `U₁`.

On `ℙ¹_R` this is `Res_{x=0}(c c' dx)` (`P1Duality.lean`).

* **`phi_chain`**: the cup product followed by the residue,
  `Φ⁰(n)(c) = β(c, s₀ n₀)` and `Φ¹(c')(m) = β(r₁ m₁, c')`, is a chain map
  `Φ : C(L') → C(L)^∨[−1]`.
* For a perfect model `u : P → C(L)`, the composite `u^∨ ∘ Φ : C(L') → P^∨[−1]` is a chain map
  (`dualComp_chain`). **Serre duality** for the data is the statement that it is a
  quasi-isomorphism (`IsSerreDuality`).
* **`serreDet`**: given Serre duality and a perfect model `v : P' → C(L')`,
  `det Rf_* L' ≅ det Rf_* L`, i.e. `det P' ≃ det P`. It is built from D1's `detQ` of the
  quasi-isomorphism `P' → P^∨[−1]`, followed by `detDual`. This is the determinant form of Serre
  duality used in Deligne (7.5): `det Rf_* F ≅ det Rf_* Hom(F, ω)`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

universe u

variable {R : Type u} [CommRing R]
  {M0 M1 M01 N0 N1 N01 : Type u} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
  [AddCommGroup M01] [Module R M01] [AddCommGroup N0] [Module R N0] [AddCommGroup N1]
  [Module R N1] [AddCommGroup N01] [Module R N01]
  (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) (s0 : N0 →ₗ[R] N01) (s1 : N1 →ₗ[R] N01)
  (β : M01 →ₗ[R] N01 →ₗ[R] R)

/-- `Φ⁰ : C⁰(L') → C¹(L)^∨`, `n ↦ (c ↦ β(c, s₀ n₀))`. -/
def phi0 : N0 × N1 →ₗ[R] Module.Dual R M01 := β.flip ∘ₗ s0 ∘ₗ LinearMap.fst R N0 N1

/-- `Φ¹ : C¹(L') → C⁰(L)^∨`, `c' ↦ (m ↦ β(r₁ m₁, c'))`. -/
def phi1 : N01 →ₗ[R] Module.Dual R (M0 × M1) :=
  LinearMap.lcomp R R (r1 ∘ₗ LinearMap.snd R M0 M1) ∘ₗ β.flip

@[simp] lemma phi0_apply (n : N0 × N1) (c : M01) : phi0 (N1 := N1) s0 β n c = β c (s0 n.1) := rfl

@[simp] lemma phi1_apply (c' : N01) (m : M0 × M1) : phi1 (M0 := M0) r1 β c' m = β (r1 m.2) c' := rfl

/-- **The residue pairing is a chain map** `C(L') → C(L)^∨[−1]` (the differential of the dual
complex is `−d^∨`). -/
theorem phi_chain (van0 : ∀ m n, β (r0 m) (s0 n) = 0) (van1 : ∀ m n, β (r1 m) (s1 n) = 0) :
    dualD (cech2 r0 r1) ∘ₗ phi0 (N1 := N1) s0 β = phi1 (M0 := M0) r1 β ∘ₗ cech2 s0 s1 := by
  refine LinearMap.ext fun n => LinearMap.ext fun m => ?_
  simp only [dualD, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
    phi0_apply, cech2_apply, phi1_apply, map_sub, LinearMap.sub_apply, van0, van1]
  ring

/-! ### Serre duality against a perfect model -/

variable {P0 P1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  (dP : P0 →ₗ[R] P1) (u0 : P0 →ₗ[R] M0 × M1) (u1 : P1 →ₗ[R] M01)

/-- The composite `u^∨ ∘ Φ : C(L') → P^∨[−1]` is a chain map. -/
theorem dualComp_chain (van0 : ∀ m n, β (r0 m) (s0 n) = 0) (van1 : ∀ m n, β (r1 m) (s1 n) = 0)
    (hu : u1 ∘ₗ dP = cech2 r0 r1 ∘ₗ u0) :
    dualD dP ∘ₗ (u1.dualMap ∘ₗ phi0 (N1 := N1) s0 β) = u0.dualMap ∘ₗ phi1 (M0 := M0) r1 β ∘ₗ cech2 s0 s1 := by
  rw [← LinearMap.comp_assoc, ← phi_chain r0 r1 s0 s1 β van0 van1]
  refine LinearMap.ext fun n => LinearMap.ext fun p => ?_
  simp only [dualD, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]
  rw [← LinearMap.comp_apply u1 dP, hu, LinearMap.comp_apply]

/-- **Serre duality for the two-chart data**, against the model `u : P → C(L)`: the residue
pairing induces a quasi-isomorphism `C(L') → P^∨[−1]`. -/
def IsSerreDuality : Prop :=
  IsQIso (cech2 s0 s1) (dualD dP) (u1.dualMap ∘ₗ phi0 (N1 := N1) s0 β) (u0.dualMap ∘ₗ phi1 (M0 := M0) r1 β)

variable {Q0 Q1 : Type*} [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {dQ : Q0 →ₗ[R] Q1} {v0 : Q0 →ₗ[R] N0 × N1} {v1 : Q1 →ₗ[R] N01}

/-- **Serre duality on determinant lines**: `det Rf_*(ω ⊗ L^{-1}) ≅ det Rf_* L`, as
`det P' ≃ det P` for perfect models `P' → C(L')` and `P → C(L)`. -/
def serreDet [Nontrivial R] (hS : IsSerreDuality r1 s0 s1 β dP u0 u1)
    (hv : IsQIso dQ (cech2 s0 s1) v0 v1) {q0 q1 p0 p1 : ℕ}
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hD1 : HasRank (R := R) (Module.Dual R P1) p1) (hD0 : HasRank (R := R) (Module.Dual R P0) p0) :
    detCx (R := R) Q0 Q1 q0 q1 ≃ₗ[R] detCx (R := R) P0 P1 p0 p1 :=
  (detQ (hv.comp hS) hQ0 hQ1 hD1 hD0).trans (detDual p0 p1)

end ArithCoh.Deligne
