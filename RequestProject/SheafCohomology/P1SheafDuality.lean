module

public import RequestProject.SheafCohomology.P1SheafLinear
public import RequestProject.Geometry.P1ArithmeticCohomology

/-!
# Round 3B: actual sheaf cohomology of `O(n)` on `ℙ¹_R` — computation, packaging, Serre duality

Throughout, `H^q(ℙ¹_R, O(n))` is Mathlib's derived-functor sheaf cohomology
`(twistAb R n).H' q ⊤` of the Round-3A sheaf `P1Twist R n` on `Proj R[X₀,X₁]`, with the geometric
`R`-module structure of `P1ScalarAction.lean`.

## (A3) Explicit computation
* `sheafH0_coeff`, `sheafH1_coeff`: `R`-linear isomorphisms `H⁰ ≃ R^{(n+1)₊}`, `H¹ ≃ R^{(-n-1)₊}`;
  they are the composites of the sheaf/Čech identification with the Round-2 coefficient maps
  `h0Equiv`, `h1Equiv` (`sheafH0_coeff_apply`, `sheafH1_coeff_apply`, both `rfl`).
* `sheafCohomology_nonneg`, `sheafCohomology_neg_one`, `sheafCohomology_le_neg_two`: the three cases,
  including `H² = 0`.

## (IV) Global-section packaging
Mathlib has no derived global-section functor `RΓ`, so no theorem here is named `RΓ`. We use the
two-term complex `p1GlobalCohomologyComplex R n := P_n = [R^{(n+1)₊} --0--> R^{(-n-1)₊}]` and prove
that its cohomology is the actual sheaf cohomology (`p1GlobalCohomologyComplex_H0`, `_H1`, `_H2`,
bundled in `p1GlobalCohomologyComplex_computes_sheafCohomology`).

## (A4) Serre duality on actual sheaf cohomology
* `sheafSerrePairing R n : H⁰(O(n)) × H¹(O(-n-2)) → R`, the Round-2 residue pairing transported
  through the `R`-linear identifications (`sheafSerrePairing_mk`: it is `Res(f η dx)` on
  representatives);
* `sheafSerreDualityH1 R n : H¹(O(-n-2)) ≃ₗ[R] Hom_R(H⁰(O(n)), R)` with
  `sheafSerreDualityH1_apply : sheafSerreDualityH1 R n η s = sheafSerrePairing R n s η`, so the
  isomorphism *is* the map induced by the pairing;
* `sheafSerreDualityH0 R n : H⁰(O(-n-2)) ≃ₗ[R] Hom_R(H¹(O(n)), R)`, the complementary statement.

## (A5) Absolute codifferent duality
`sheafAbsoluteSerreDuality R n : H¹(ℙ¹_R, O(-n-2)) ⊗_R Dinv ≃ₗ[ℤ] Hom_ℤ(H⁰(ℙ¹_R, O(n)), ℤ)`,
built only from A4, `Hom_R(H, R) ⊗_R N ≃ Hom_R(H, N)` (for `H` finite free) and the Round-1
`codifferentDualEquiv`; explicitly `η ⊗ d ↦ (s ↦ d(⟨s, η⟩))` (`sheafAbsoluteSerreDuality_tmul`).

**Coefficients.** Mathlib has no tensor product of a sheaf of modules with an `R`-module, so the
sheaf `O(m) ⊗ Dinv` is not available. The notation `H^j(ℙ¹_R, O(m) ⊗ Dinv)` is realised by
`sheafH_Dinv R j m := H^j(ℙ¹_R, O(m)) ⊗_R Dinv`, the base change of actual sheaf cohomology. The
flat-base-change theorem identifying this with the cohomology of a tensored sheaf is **not**
proved.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace TensorProduct
  ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.P1Cech

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-! ### (A3) Explicit computation -/

/-- `H⁰(ℙ¹_R, O(n)) ≃ₗ[R] R^{(n+1)₊}`: the Round-2 coefficient map of `1, x, …, xⁿ`. -/
def sheafH0_coeff (n : ℤ) : (twistAb R n).H' 0 ⊤ ≃ₗ[R] (Fin (h0rank n) → R) :=
  (P1Twist_sheafH0_linearEquiv R n).trans (h0Equiv R R n)

/-- `H¹(ℙ¹_R, O(n)) ≃ₗ[R] R^{(-n-1)₊}`: the Round-2 coefficient map of `x⁻¹, …, x^{n+1}`. -/
def sheafH1_coeff (n : ℤ) : (twistAb R n).H' 1 ⊤ ≃ₗ[R] (Fin (h1rank n) → R) :=
  (P1Twist_sheafH1_linearEquiv R n).trans (h1Equiv R R n)

/-- The coefficient map on `H⁰` is the Round-2 map `h0Equiv` applied to the Čech class. -/
lemma sheafH0_coeff_apply (n : ℤ) (x : (twistAb R n).H' 0 ⊤) :
    sheafH0_coeff R n x = h0Equiv R R n (P1Twist_sheafH0_linearEquiv R n x) := rfl

/-- The coefficient map on `H¹` is the Round-2 map `h1Equiv` applied to the Čech class. -/
lemma sheafH1_coeff_apply (n : ℤ) (x : (twistAb R n).H' 1 ⊤) :
    sheafH1_coeff R n x = h1Equiv R R n (P1Twist_sheafH1_linearEquiv R n x) := rfl

/-- **(A3), `n ≥ 0`.** `H⁰(ℙ¹_R, O(n)) ≃ₗ[R] R^{n+1}`, `H¹ = 0`, `H² = 0`. -/
theorem sheafCohomology_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Nonempty ((twistAb R n).H' 0 ⊤ ≃ₗ[R] (Fin (n.toNat + 1) → R)) ∧
      Subsingleton ((twistAb R n).H' 1 ⊤) ∧ Subsingleton ((twistAb R n).H' 2 ⊤) := by
  have h : h0rank n = n.toNat + 1 := by unfold h0rank; omega
  exact ⟨⟨(sheafH0_coeff R n).trans (LinearEquiv.funCongrLeft R R (finCongr h.symm))⟩,
    P1Twist_sheafH1_eq_zero R (by omega), P1Twist_sheafH2_eq_zero R n⟩

/-- **(A3), `n = -1`.** `H⁰ = H¹ = H² = 0`. -/
theorem sheafCohomology_neg_one :
    Subsingleton ((twistAb R (-1)).H' 0 ⊤) ∧ Subsingleton ((twistAb R (-1)).H' 1 ⊤) ∧
      Subsingleton ((twistAb R (-1)).H' 2 ⊤) :=
  ⟨P1Twist_sheafH0_eq_zero R le_rfl, P1Twist_sheafH1_eq_zero R le_rfl, P1Twist_sheafH2_eq_zero R _⟩

/-- **(A3), `n ≤ -2`.** `H⁰ = 0`, `H¹(ℙ¹_R, O(n)) ≃ₗ[R] R^{-n-1}`, `H² = 0`. -/
theorem sheafCohomology_le_neg_two {n : ℤ} (hn : n ≤ -2) :
    Subsingleton ((twistAb R n).H' 0 ⊤) ∧
      Nonempty ((twistAb R n).H' 1 ⊤ ≃ₗ[R] (Fin (-n - 1).toNat → R)) ∧
      Subsingleton ((twistAb R n).H' 2 ⊤) :=
  ⟨P1Twist_sheafH0_eq_zero R (by omega), ⟨sheafH1_coeff R n⟩, P1Twist_sheafH2_eq_zero R n⟩

/-! ### (IV) The geometric global cohomology complex -/

/-- **The geometric two-term representative** `P_n = [R^{(n+1)₊} --0--> R^{(-n-1)₊}]` of the
global sections of `O(n)` (the Round-2 finite free complex). It is *not* a derived-category
object; its relation to sheaf cohomology is the content of
`p1GlobalCohomologyComplex_computes_sheafCohomology`. -/
abbrev p1GlobalCohomologyComplex (n : ℤ) : Pn0 R n →ₗ[R] Pn1 R n := PnD R R n

/-- `H⁰(P_n) ≃ₗ[R] H⁰(ℙ¹_R, O(n))` (actual sheaf cohomology). -/
def p1GlobalCohomologyComplex_H0 (n : ℤ) :
    LinearMap.ker (p1GlobalCohomologyComplex R n) ≃ₗ[R] (twistAb R n).H' 0 ⊤ :=
  (LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 rfl)).trans (sheafH0_coeff R n).symm

/-- `H¹(P_n) ≃ₗ[R] H¹(ℙ¹_R, O(n))` (actual sheaf cohomology). -/
def p1GlobalCohomologyComplex_H1 (n : ℤ) :
    (Pn1 R n ⧸ LinearMap.range (p1GlobalCohomologyComplex R n)) ≃ₗ[R] (twistAb R n).H' 1 ⊤ :=
  (Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.2 rfl)).trans (sheafH1_coeff R n).symm

/-- `H²(ℙ¹_R, O(n)) = 0`, matching the absence of a degree-2 term in `P_n`. -/
theorem p1GlobalCohomologyComplex_H2 (n : ℤ) : Subsingleton ((twistAb R n).H' 2 ⊤) :=
  P1Twist_sheafH2_eq_zero R n

/-- **The cohomology of `p1GlobalCohomologyComplex R n` is the actual sheaf cohomology of `O(n)`
on `ℙ¹_R`** in degrees `0, 1, 2` (the complex vanishes in degree `2`). -/
theorem p1GlobalCohomologyComplex_computes_sheafCohomology (n : ℤ) :
    Nonempty (LinearMap.ker (p1GlobalCohomologyComplex R n) ≃ₗ[R] (twistAb R n).H' 0 ⊤) ∧
      Nonempty ((Pn1 R n ⧸ LinearMap.range (p1GlobalCohomologyComplex R n)) ≃ₗ[R]
        (twistAb R n).H' 1 ⊤) ∧
      Subsingleton ((twistAb R n).H' 2 ⊤) :=
  ⟨⟨p1GlobalCohomologyComplex_H0 R n⟩, ⟨p1GlobalCohomologyComplex_H1 R n⟩,
    p1GlobalCohomologyComplex_H2 R n⟩

/-! ### (A4) Serre duality on actual sheaf cohomology -/

/-- **The residue pairing on actual sheaf cohomology**
`H⁰(ℙ¹_R, O(n)) × H¹(ℙ¹_R, O(-n-2)) → R`: the Round-2 residue pairing `serrePairing`
transported through the `R`-linear identifications. -/
def sheafSerrePairing (n : ℤ) :
    (twistAb R n).H' 0 ⊤ →ₗ[R] (twistAb R (-n - 2)).H' 1 ⊤ →ₗ[R] R :=
  (serrePairing R R n).compl₁₂ (P1Twist_sheafH0_linearEquiv R n).toLinearMap
    (P1Twist_sheafH1_linearEquiv R (-n - 2)).toLinearMap

lemma sheafSerrePairing_apply (n : ℤ) (s : (twistAb R n).H' 0 ⊤)
    (η : (twistAb R (-n - 2)).H' 1 ⊤) :
    sheafSerrePairing R n s η =
      serrePairing R R n (P1Twist_sheafH0_linearEquiv R n s)
        (P1Twist_sheafH1_linearEquiv R (-n - 2) η) := rfl

/-- **The pairing is the residue.** If the Čech class of `η` is represented by the Laurent
polynomial `e` (coefficients of the actual section on `U₀ ⊓ U₁` in the frame `e₀`), then
`⟨s, η⟩ = Res_{x=0}(f(x) e(x) dx)`, where `f` is the chart polynomial of `s` on `U₀`. -/
theorem sheafSerrePairing_mk (n : ℤ) (s : (twistAb R n).H' 0 ⊤)
    (η : (twistAb R (-n - 2)).H' 1 ⊤) (e : C1 R)
    (he : P1Twist_sheafH1_linearEquiv R (-n - 2) η = Submodule.Quotient.mk e) :
    sheafSerrePairing R n s η = resPairC R R (P1Twist_sheafH0_linearEquiv R n s : C0 R).1 e := by
  rw [sheafSerrePairing_apply, he, serrePairing_mk]

/-- **(A4) Serre duality on actual sheaf cohomology:**
`H¹(ℙ¹_R, O(-n-2)) ≃ₗ[R] Hom_R(H⁰(ℙ¹_R, O(n)), R)`. -/
def sheafSerreDualityH1 (n : ℤ) :
    (twistAb R (-n - 2)).H' 1 ⊤ ≃ₗ[R] ((twistAb R n).H' 0 ⊤ →ₗ[R] R) :=
  (P1Twist_sheafH1_linearEquiv R (-n - 2)).trans ((serreDualityH1 R R n).trans
    (LinearEquiv.arrowCongr (P1Twist_sheafH0_linearEquiv R n).symm (LinearEquiv.refl R R)))

/-- **(A4) is induced by the residue pairing** (not by a rank comparison):
`sheafSerreDualityH1 R n η = (s ↦ ⟨s, η⟩)`. -/
theorem sheafSerreDualityH1_apply (n : ℤ) (η : (twistAb R (-n - 2)).H' 1 ⊤)
    (s : (twistAb R n).H' 0 ⊤) : sheafSerreDualityH1 R n η s = sheafSerrePairing R n s η := by
  simp [sheafSerreDualityH1, sheafSerrePairing_apply]

/-- The residue pairing on actual sheaf cohomology is perfect on the `H¹` side. -/
theorem sheafSerrePairing_flip_bijective (n : ℤ) :
    Function.Bijective (sheafSerrePairing R n).flip := by
  have : (sheafSerrePairing R n).flip = (sheafSerreDualityH1 R n).toLinearMap := by
    ext η s
    exact (sheafSerreDualityH1_apply R n η s).symm
  rw [this]
  exact (sheafSerreDualityH1 R n).bijective

/-- The complementary residue pairing `H⁰(O(-n-2)) × H¹(O(n)) → R` on actual sheaf cohomology. -/
def sheafSerrePairing' (n : ℤ) :
    (twistAb R (-n - 2)).H' 0 ⊤ →ₗ[R] (twistAb R n).H' 1 ⊤ →ₗ[R] R :=
  (serrePairing' R R n).compl₁₂ (P1Twist_sheafH0_linearEquiv R (-n - 2)).toLinearMap
    (P1Twist_sheafH1_linearEquiv R n).toLinearMap

/-- **(A4), complementary statement:** `H⁰(ℙ¹_R, O(-n-2)) ≃ₗ[R] Hom_R(H¹(ℙ¹_R, O(n)), R)`. -/
def sheafSerreDualityH0 (n : ℤ) :
    (twistAb R (-n - 2)).H' 0 ⊤ ≃ₗ[R] ((twistAb R n).H' 1 ⊤ →ₗ[R] R) :=
  (P1Twist_sheafH0_linearEquiv R (-n - 2)).trans ((serreDualityH0 R R n).trans
    (LinearEquiv.arrowCongr (P1Twist_sheafH1_linearEquiv R n).symm (LinearEquiv.refl R R)))

/-- The complementary duality is induced by the complementary residue pairing. -/
theorem sheafSerreDualityH0_apply (n : ℤ) (s : (twistAb R (-n - 2)).H' 0 ⊤)
    (η : (twistAb R n).H' 1 ⊤) : sheafSerreDualityH0 R n s η = sheafSerrePairing' R n s η := by
  simp [sheafSerreDualityH0, sheafSerrePairing']

/-! ### Bases and the Gram matrix -/

/-- The monomial basis `1, x, …, xⁿ` of `H⁰(ℙ¹_R, O(n))`. -/
def sheafH0Basis (n : ℤ) : Module.Basis (Fin (h0rank n)) R ((twistAb R n).H' 0 ⊤) :=
  (h0Basis R n).map (P1Twist_sheafH0_linearEquiv R n).symm

/-- The basis `[x⁻¹], …, [x^{n+1}]` of `H¹(ℙ¹_R, O(n))`. -/
def sheafH1Basis (n : ℤ) : Module.Basis (Fin (h1rank n)) R ((twistAb R n).H' 1 ⊤) :=
  (h1Basis R n).map (P1Twist_sheafH1_linearEquiv R n).symm

/-- **Gram matrix of the residue pairing on actual sheaf cohomology**: `⟨xⁱ, [x^{-1-j}]⟩ = δᵢⱼ`. -/
theorem sheafSerrePairing_basis (n : ℤ) (i : Fin (h0rank n)) (j : Fin (h1rank (-n - 2))) :
    sheafSerrePairing R n (sheafH0Basis R n i) (sheafH1Basis R (-n - 2) j) =
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [sheafSerrePairing_apply, sheafH0Basis, sheafH1Basis, Module.Basis.map_apply,
    Module.Basis.map_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    serrePairing_basis]

instance sheafH0_free (n : ℤ) : Module.Free R ((twistAb R n).H' 0 ⊤) :=
  Module.Free.of_basis (sheafH0Basis R n)

instance sheafH0_finite (n : ℤ) : Module.Finite R ((twistAb R n).H' 0 ⊤) :=
  Module.Finite.of_basis (sheafH0Basis R n)

instance sheafH1_free (n : ℤ) : Module.Free R ((twistAb R n).H' 1 ⊤) :=
  Module.Free.of_basis (sheafH1Basis R n)

instance sheafH1_finite (n : ℤ) : Module.Finite R ((twistAb R n).H' 1 ⊤) :=
  Module.Finite.of_basis (sheafH1Basis R n)

/-! ### (A5) Absolute codifferent duality -/

/-- **`H^j(ℙ¹_R, O(m) ⊗ Dinv)`, realised as the base change `H^j(ℙ¹_R, O(m)) ⊗_R Dinv`** of actual
sheaf cohomology (see the module docstring). -/
abbrev sheafH_Dinv (j : ℕ) (m : ℤ) : Type u := (twistAb R m).H' j ⊤ ⊗[R] Dinv ℤ R

/-- **(A5) Absolute codifferent duality on actual sheaf cohomology:**
`H¹(ℙ¹_R, O(-n-2)) ⊗_R Dinv ≃ₗ[ℤ] Hom_ℤ(H⁰(ℙ¹_R, O(n)), ℤ)`. It is the composite of A4
(`sheafSerreDualityH1`), `Hom_R(H, R) ⊗_R Dinv ≃ Hom_R(H, Dinv)` (`dualTensorHomEquiv`, `H` finite
free), and the Round-1 equivalence `codifferentDualEquiv`. -/
def sheafAbsoluteSerreDuality (n : ℤ) :
    sheafH_Dinv R 1 (-n - 2) ≃ₗ[ℤ] ((twistAb R n).H' 0 ⊤ →ₗ[ℤ] ℤ) :=
  ((TensorProduct.congr (sheafSerreDualityH1 R n) (LinearEquiv.refl R (Dinv ℤ R))).trans
    (dualTensorHomEquiv R ((twistAb R n).H' 0 ⊤) (Dinv ℤ R))).restrictScalars ℤ |>.trans
    codifferentDualEquiv

/-- **Explicit form of (A5):** `η ⊗ d ↦ (s ↦ d(⟨s, η⟩))`, where `⟨s, η⟩ ∈ R` is the residue
pairing. -/
theorem sheafAbsoluteSerreDuality_tmul (n : ℤ) (η : (twistAb R (-n - 2)).H' 1 ⊤) (d : Dinv ℤ R)
    (s : (twistAb R n).H' 0 ⊤) :
    sheafAbsoluteSerreDuality R n (η ⊗ₜ d) s = d (sheafSerrePairing R n s η) := by
  simp [sheafAbsoluteSerreDuality, dualTensorHomEquiv, dualTensorHomEquivOfBasis,
    sheafSerreDualityH1_apply]

end ArithCoh.P1Geom
