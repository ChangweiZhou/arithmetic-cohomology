# Deligne, "Le déterminant de la cohomologie": formalization map

Reference: `docs/references/deligne_determinant_cohomology_en.tex`.

Scope:
- The algebraic parts D1–D6 are done on `codex/mumford-branch`.
- The analytic parts (§1.2–1.4, §5, §10, §11) belong to the separate "Jorgenson" agent and are
  not done here.

Status values:
- **general**: proved over a general base `S`;
- **Weierstrass**: proved only on the Weierstrass chart model, as a seed and regression test;
- **open**: not yet done.

| Paper | Target | Lean declarations (seed or general) | Status |
|---|---|---|---|
| §1.1 | `det` of finite projective modules of constant rank; multiplicativity for short exact sequences, independence of the splitting, naturality, associativity, base change | `Deligne/ProjDet.lean` (`det`, `HasRank`, `hasRank_det`); `Deligne/ExteriorBaseChange.lean` (`extBCEquiv`); `Deligne/DetExact.lean` (`detMulEquiv`, `detMul_indep`); `Deligne/DetCompat.lean` (`detMulEquiv_natural`, `detMul_assoc`, `detMulEquiv_baseChange`) | **general** (D1a, any commutative ring) |
| §1.1 | `det` of two-term complexes (free seed) | `Infrastructure/DetLine.lean`, `Infrastructure/DetStep.lean`, `Infrastructure/CechPointStep.lean` | free modules; perfect complexes **open** |
| §1.1 | `det Rf_*` from a Čech model, independence of the model, base change | `UniversalWeierstrass/Lambda*.lean`, `BaseChangeIso.lean` (`lambdaBCIso`) | Weierstrass |
| §4 | Picard categories, `V(X)`, `det` on `V(X)` | — | open |
| §6 | `⟨L, M⟩`, norms `N_{D/S}`, symbols, Weil reciprocity, `⟨𝒪(D), M⟩ ≅ N_{D/S}(M)` | `Deligne.lean`, `NormLine.lean`, `NormMap.lean`, `DeligneSymbols.lean`, `WeilReciprocity.lean`, `DivisorNorm.lean` | Weierstrass |
| §7 | VAR2: `det Rf_*L ⊗ det Rf_*𝒪^{-1}` is a square root of `⟨L, L ⊗ ω⁻¹⟩` | `Infrastructure/Var2Step.lean` (`var2Up`, `var2Down`); `Var2Uniform.lean`, `DRRUniform.lean`, `DRRUniformY.lean` | Weierstrass: `𝒪(n·O)` and `𝒪(n·O − Q)` |
| §9 | `I_{X/S}c²`; Mumford `(det Rf_*𝒪)^{12} ≅ ⟨ω, ω⟩`; Theorem 9.9 | `C2.lean` (localized `c₂`), `Lambda.lean`/`Closing.lean` (Mumford, Weierstrass), `DRRIso.lean` … | Weierstrass |
| Problems 2.1–2.2 | additivity, exact sequences, semisimplification | — | open |
| §8 | higher relative dimension | — | optional, open |

## D1a details (2026-10-28): determinants of finite projective modules

Everything here is over an arbitrary commutative ring `R`; no freeness or locality is assumed.

- **Definition.** `HasRank P n` says `rankAtStalk P p = n` for all primes `p`, and
  `det P n := ⋀[R]^n P`.
  - `hasRank_exteriorPower`: `⋀^k P` has rank `C(n, k)`.
  - `subsingleton_exteriorPower_of_lt`: `⋀^k P = 0` for `k > n`.
  - `hasRank_det`: `det P n` is a line bundle (rank 1).
- **Base change of exterior powers.** `extBCEquiv : S ⊗[R] ⋀[R]^n M ≃ ⋀[S]^n (S ⊗[R] M)` for `M`
  finite projective, with naturality (`extBC_naturality`).
  - It is proved first for free modules (bases) and then for retracts.
- **Multiplicativity.** Let `0 → A → B → C → 0` be exact (`ShortExact i π`), with `A` and `C`
  finite projective of ranks `a` and `c`, and let `σ` be any section.
  - `detMul i a c σ : ⋀^a A ⊗ ⋀^c C → ⋀^{a+c} B` sends `α ⊗ γ` to `(⋀i)α ∧ (⋀σ)γ`.
  - `detMul_indep`: it does not depend on `σ`. The key lemma `wedge_map_indep` says that
    `(⋀i)α ∧ (⋀g')γ = (⋀i)α ∧ (⋀g)γ` when `g' − g` takes values in `i(A)`. This holds because
    `(⋀i)α ∧ i(z)` lies in the image of `⋀^{a+1}A = 0`, and degree-one elements anticommute.
  - `detMul_surjective`: the products `ιMulti(i∘u)·ιMulti(σ∘w)` of total degree `m` span a
    module containing every `ιMulti` of degree `m`. Mixed degrees `(k, l) ≠ (a, c)` with
    `k + l = a + c` vanish because `⋀^{>a}A = 0` or `⋀^{>c}C = 0`.
  - `bijective_of_surjective_of_rankAtStalk`: a surjection between finite projective modules
    with equal rank functions is bijective. The kernel splits off and has rank 0.
  - `detMulEquiv : det A ⊗ det C ≃ det B`. By `detMulEquiv_apply_eq`, it can be computed with any
    section.
- **Compatibilities.**
  - `detMulEquiv_natural`: naturality for isomorphisms of short exact sequences.
  - `detMul_assoc`: for `A ⊂ B ⊂ D` with `C = B/A`, `F = D/A` and `E = D/B`, the two composites
    `det A ⊗ det C ⊗ det E → det D` agree. This holds for any choice of sections, and the
    equality is stated in `ExteriorAlgebra R D` to absorb `a + (c + e) = (a + c) + e`.
  - `ShortExact.baseChange`, `HasRank.baseChange` and `detMulEquiv_baseChange`: base change along
    any `R → S`, through `extBCR` (`extBCR_map`, `extBCR_wedge`).
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1a_detMul.txt`: 25 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

Still open in D1:
- the graded-line version and the commutativity sign `(-1)^{ac}`;
- `det` of perfect complexes and independence of the model;
- `det Rf_*` for proper flat `f`.
