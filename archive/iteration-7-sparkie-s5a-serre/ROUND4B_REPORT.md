# Round 4B report: the number-field codifferent and unconditional duality on ℙ¹ over 𝓞_K

## Build and audit

* Full `lake build` succeeds (8146 jobs).
* A search of `RequestProject/` finds no `sorry`, `admit`, user `axiom`, `unsafe` or `implemented_by`. In `Audit.lean` the only matches are the `#print axioms` lines and a comment.
* `RequestProject/Audit.lean` imports the five new modules and has 44 new `#print axioms` lines covering N1–N7, the tests and supporting lemmas.
* `AXIOM_AUDIT.txt` has been regenerated from the build output. Its first 490 lines are unchanged. Each of the 44 new entries depends only on `[propext, Classical.choice, Quot.sound]`.

## Files (new this round)

| File | LOC | Content |
|---|---|---|
| `RequestProject/NumberField/CodifferentAudit.lean` | 93 | Part II API audit, with every listed declaration type-checked |
| `RequestProject/NumberField/Codifferent.lean` | 289 | trace pairing, codifferent, N1, N2, N3, rank one, N4 |
| `RequestProject/SheafCohomology/CoeffLinear.lean` | 178 | N5: R-action on coefficient sheaves, R-linear comparison |
| `RequestProject/NumberField/P1Duality.lean` | 185 | P1OK, N5 for Dinv, N6, N7 |
| `RequestProject/NumberField/Tests.lean` | 190 | Part XIV tests, plus the reduction for K = ℚ |
| total | 935 | |

Modified: `RequestProject/Audit.lean` (imports and receipts) and `AXIOM_AUDIT.txt`. No Round 1–4A Lean file was changed.

## Results

All results are in namespace `ArithCoh.NF` unless stated otherwise. `K` is an arbitrary number field and `𝓞 K` is Mathlib's `NumberField.RingOfIntegers K`.

* **Base objects.** `DinvK K := Dinv ℤ (𝓞 K)` is the Round-1 module `Hom_ℤ(𝓞 K, ℤ)` with the Round-1 action `(a • φ)(b) = φ(ab)`. It is an `abbrev`, so there is no second module structure.

* **Trace pairing.** `tracePairing K : 𝓞 K →ₗ[ℤ] 𝓞 K →ₗ[ℤ] ℤ` is defined through Mathlib's `Algebra.intTrace`. `tracePairing_apply` proves that `(Tr(ab) : ℚ) = Tr_{K/ℚ}(ab)`.

* **Codifferent.**
  * `codifferent K := FractionalIdeal.dual ℤ ℚ 1` is Mathlib's codifferent, a fractional ideal.
  * `mem_codifferent_iff` proves it is the trace-dual lattice `{x | ∀ a ∈ 𝓞 K, Tr(xa) ∈ ℤ}`.

* **N1** `codifferentEquivZDual K : codifferent K ≃ₗ[𝓞 K] Dinv ℤ (𝓞 K)`, given by `x ↦ (a ↦ Tr_{K/ℚ}(xa))`.
  * The values are integral by the definition of the trace dual.
  * Additivity and `𝓞 K`-linearity are proved in the construction.
  * `traceFunctional_injective` uses nondegeneracy of the trace form.
  * `traceFunctional_surjective` builds an explicit preimage from an integral basis and its trace-dual basis. The basis appears only inside this proof; the map shown to be surjective is the canonical one.

* **N2** `dinv_invertible : Module.Invertible (𝓞 K) (DinvK K)` and `dinv_projective : Module.Projective (𝓞 K) (DinvK K)`.
  * Route B: the codifferent is nonzero, so it is a unit among the fractional ideals of a Dedekind domain (`codifferent_isUnit`).
  * Its underlying submodule is therefore an invertible submodule. Mathlib's `Module.Invertible` instance for unit submodules applies, and the result is transported along N1.
  * No principality or generator hypothesis is used.
  * Rank one: `dinv_rank_eq_one`, `dinv_finrank_eq_one`, and `dinv_finrank_baseChange` (`dim_K (K ⊗ Dinv) = 1`).

* **N3** `dinv_finite` and `dinv_finitePresentation`. Finiteness comes from invertibility: Mathlib proves that invertible modules are finite and projective.

* **N4** `numberField_codifferentDualEquiv : Hom_{𝓞 K}(M, Dinv K) ≃ₗ[ℤ] Hom_ℤ(M, ℤ)` is the Round-1 `codifferentDualEquiv` itself.
  * Regression: `traceDualEquiv_eq_round1` shows that the trace-dual route `f ↦ (m ↦ Tr(f m))` (`traceDualToZDual`) equals the Round-1 map applied to `N1 ∘ f`. So there is one codifferent duality.

* **N5** `ArithCoh.P1Geom.P1TwistCoeff_sheafH_linearEquiv : H^j(ℙ¹_R, O(n) ⊗ M) ≃ₗ[R] H^j(ℙ¹_R, O(n)) ⊗_R M`, for **every** finite projective `M` and every `j`.
  * The `R`-module structure on the left is not invented. `r` acts by functoriality of `Ext` through an actual sheaf endomorphism `coeffAct r` of the coefficient sheaf, `φ ↦ φ ∘ (r • ·)`.
  * The underlying additive map is the Round-4A `P1TwistCoeff_sheafH_equiv`.
  * The case `M = Dinv` over `𝓞 K` is `sheafH_DinvOK_linearEquiv`.

* **N6** `p1_numberField_arithmetic_duality (K) [Field K] [NumberField K] (n : ℤ)`:
  `ContChar(H^i_ar(ℙ¹_{𝓞 K}, O(n))) ≃+ H^{2-i}(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)` for i = 0, 1, 2.
  * It has no codifferent-projectivity hypothesis. The Round-4A hypothesis is discharged by the instance `dinv_projective`.
  * Following the Round-1/2 convention, `𝓞 K` is given the discrete topology (`letI : TopologicalSpace (𝓞 K) := ⊥`).
  * `p1_numberField_arithmetic_duality_of_topology` states the same result for an arbitrary topology on `𝓞 K`.
  * The three maps are `p1NFDuality_h0/h1/h2`.
  * As in previous rounds, the statement is a conjunction over i = 0, 1, 2 rather than being indexed by `i : Fin 3`.

* **N7** `p1NFDuality_h1_symm_codifferent` takes `η ∈ H¹(O(-n-2))` and `x` in the codifferent.
  * The character attached to the class `η ⊗ N1(x)` sends the class of a cone cocycle `(q, y)` to `φ_ℝ(y) mod ℤ`.
  * Here `φ = traceResidueFunctional n η x`, and `φ(c) = Tr_{K/ℚ}(x · ⟨s_c, η⟩)` (`traceResidueFunctional_apply`).
  * Agreement with earlier rounds:
    * the Round-2 Laurent residue (`traceResidueFunctional_laurent`);
    * the Round-3B sheaf residue pairing `sheafSerrePairing` (used in the definition);
    * the Round-1 character-duality map (`traceResidueFunctional_eq_round1`).

## Tests (`NumberField/Tests.lean`)

1. `dinvRatEquiv : Dinv ℚ ≃ₗ[𝓞 ℚ] 𝓞 ℚ` and `dinvRatIntEquiv : Dinv ℚ ≃+ ℤ`. The latter is evaluation at 1 (`dinvRatIntEquiv_apply`).
2. `Dinv ℚ` is projective (by the general instance), and also free of `finrank` 1.
3. N4 for `M = 𝓞 K`, together with the trace-dual regression.
4. N4 for `M = 𝓞 K²`.
5. The duality for n = 0.
6. The duality for n = −2.
7. The duality for n = 2 and n = −4, and the `O(2) × O(-4)` Gram matrix over `𝓞 K` (identity).
8. N7 at n = 2.
9. The previous generic-ring test files are imported and rebuilt, and the full build passes.
10. No generator of the codifferent is used in the general number-field files. The only generator (`dinvRatGen`) is in the K = ℚ test.

For K = ℚ, `p1_rat_arithmetic_duality` reduces N6 to `ContChar(H^i_ar(ℙ¹_{𝓞 ℚ}, O(n))) ≃+ H^{2-i}(ℙ¹_{𝓞 ℚ}, O(-n-2))`, which is the shape of the Round-3B ℤ-based theorem. Transporting the whole sheaf-cohomology statement along the ring isomorphism `𝓞 ℚ ≅ ℤ` to the literal ℤ-theorem is **not** formalized.

The optional test K = ℚ(i) was not attempted.

## Limitations and Mathlib notes

* `ContChar` and `H^i_ar` carry no `𝓞 K`-module structure, so N6 is an additive equivalence `≃+`. The sheaf side does carry the geometric `𝓞 K`-structure, and N5 is `𝓞 K`-linear.
* Mathlib has no ready-made identification between `FractionalIdeal.dual ℤ ℚ 1` and `Module.Dual ℤ (𝓞 K)`; N1 provides it.
* All the other ingredients exist in Mathlib, so nothing was blocked:
  * `Module.Invertible` with its `Finite`/`Projective` instances;
  * invertible submodules are invertible modules;
  * nonzero fractional ideals of a Dedekind domain are units.
* The Round-4A docstring of `SheafCohomology/P1TwistDinv.lean`, which says the projectivity hypothesis is needed, was left unchanged; Round-4A files were not edited. Its hypothesis is now discharged for every ring of integers by `ArithCoh.NF.dinv_projective`.
