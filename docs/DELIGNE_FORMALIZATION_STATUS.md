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
| §1.1 | `det` of two-term perfect complexes `Hom(det P¹, det P⁰)`; determinant of quasi-isomorphisms, functorial, homotopy invariant | `Deligne/LineInvertible.lean` (`invertible_of_hasRank_one`); `Deligne/TwoTermDet.lean` (`detCx`, `IsQIso`, `conePhi`, `pushQ`); `Deligne/TwoTermComp.lean` (`detQ`, `detQ_comp`, `detQ_id`, `detQ_homotopy`, `detQ_iso`) | **general** (D1b, any nontrivial commutative ring, constant ranks) |
| §1.1 | comparison with the finite Hermitian lines over `ℂ`; class-level statements | `Deligne/HermitianCompare.lean` (`toDetCx`, `toDetCx_detLineMap`, `acyclicContraction_eq`); `Deligne/PicClass.lean` (`pic_det_exact`, `pic_det_cone`) | **general** (D1b) |
| §1.1 | free seed (Weierstrass) | `Infrastructure/DetLine.lean`, `Infrastructure/DetStep.lean`, `Infrastructure/CechPointStep.lean` | free modules |
| §1.1 | `det` of a two-term complex `C` (for instance a Čech complex of `Rf_*F`) through perfect models; independence of the model; base change | `Deligne/TwoTermModel.lean` (`exists_lift`, `lift_homotopic`, `modelIso`, `modelIso_self`, `modelIso_trans`); `Deligne/TwoTermBaseChange.lean` (`IsQIso.baseChange`, `detQ_baseChange`, `modelIso_baseChange`); `Deligne/CohModel.lean` (`cohModel_isQIso`) | **general** (D1c); existence of universal perfect models for proper flat `f` **open** |
| §1.1 | regression: Weierstrass Čech complex of `𝒪` | `Deligne/CohModel.lean` (`weierstrass_cohModel_isQIso`, `weierstrass_H0_rank`, `weierstrass_H1_rank`); older `UniversalWeierstrass/Lambda*.lean`, `BaseChangeIso.lean` | Weierstrass |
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

## D1b details (2026-10-28): two-term perfect complexes and quasi-isomorphisms

Here `R` is any nontrivial commutative ring. A two-term complex is `d : P⁰ → P¹` with `P⁰`, `P¹`
finite projective of constant ranks `p₀`, `p₁`.

- **Lines.** `invertible_of_hasRank_one` shows that a finite projective module of rank 1 is
  `Module.Invertible`. The proof is global:
  - `⋀² L = 0` gives `f x • y = f y • x`;
  - a dual basis then gives injectivity of `Lᵛ ⊗ L → R`;
  - `1 − t` is idempotent and nilpotent, so `t = 1`, which gives surjectivity.
- **Determinant.** `detCx P = Hom(det P¹, det P⁰) ≅ det P⁰ ⊗ (det P¹)⁻¹`, in the cohomological
  indexing.
- **Quasi-isomorphisms.** `IsQIso d d' f₀ f₁` says that the cone `0 → P⁰ → P¹ × Q⁰ → Q¹ → 0` is
  exact. This forces `f₁ d = d' f₀` (`IsQIso.comm`), and `IsQIso.comp` shows that composites are
  again quasi-isomorphisms.
- **The cone isomorphism.** `conePhi : det Q¹ ⊗ det P⁰ ≃ det P¹ ⊗ det Q⁰` combines the
  multiplicativity of the cone with that of the split sequence. In `⋀(P¹ × Q⁰)` it is
  characterized by `inl γ ∧ inr δ = σβ ∧ coneIn α` for any section `σ` (`conePhi_spec`).
- **The determinant of a quasi-isomorphism.**
  - `pushQ` cancels the invertible lines (`lTE`), with characterization `pushQ_spec` and
    uniqueness `pushQ_unique`.
  - `detQ = (-1)^{q₀(p₀+1)} • pushQ` is strictly functorial: `detQ_comp`, `detQ_id`.
  - `detQ_homotopy`: homotopic maps give the same `detQ`. The proof uses the unipotent
    automorphism `(y, q) ↦ (y, q − h y)`.
  - `detQ_iso`: for an isomorphism of complexes, `detQ φ = ⋀f₀ ∘ φ ∘ (⋀f₁)⁻¹`.
- **Composition** (`TwoTermComp.lean`).
  - `conePhi_cocycle` relates the three cone isomorphisms, with sign
    `(-1)^{p₀q₁+p₀s₁+q₀+s₀q₀}`.
  - It is proved in `⋀(P¹ × Q⁰ × S⁰)`. One top-degree element is evaluated in two ways, using
    explicit sections, three vanishing steps and graded commutativity.
  - `comp_of_cocycle` is an abstract lemma for lines that turns the cocycle into the composition
    law. The rank sign then makes `detQ` strict.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1b_twoTerm.txt`: 25 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`; the source scan is clean.

### Reuse survey for D1 (main and `codex/drr-branch`)

- **Reused, unchanged.** `FiniteHermitian/{DeterminantLine,DeterminantMap,AcyclicTransport,AcyclicNaturality}.lean`
  (canonical two-term lines over `ℂ` with Hermitian norms). The copies on this branch are
  byte-identical to `main` and build at this pin. `Deligne/HermitianCompare.lean` identifies
  them with the general lines:
  - `toDetCx : DetLine n m V W ≃ detCx`;
  - `toDetCx_detLineMap`: their transport `detLineMap` is `detQ` of the isomorphism of complexes;
  - `acyclicContraction_eq`: their `acyclicContraction` is the ring-level trivialization
    `acyclicDet`.

  So the metric results there apply to these lines; nothing in them was rebuilt.
- **Not duplicated.**
  - `DRR/LambdaClass.lean`, `DRR/ModuleDet.lean` and `DRR/Divisor/NormMultiplicative.lean` work
    in `Pic R` over Dedekind domains (Steinitz classes). `Deligne/PicClass.lean` derives the
    analogous class identities from the canonical isomorphisms, over any ring: `pic_det_exact`
    (compare `stClass_exact`) and `pic_det_cone` (compare `stClass_cone` and
    `lambdaClass_eq_of_qiso`).
  - The identification `Pic.mk (det P) = stClass P` is **open**, since it is not cheap.
- **Surveyed, not reused.** `codex/drr-branch`, `DRR/InsertionMaps/ExactRowDeterminantCore.lean`
  and the `original-extension-core-20261017` cores. These are lattice-level determinant scalars
  (`rowScalar`) of exact rows over a fraction field, with section independence on the generic
  fibre. They are a different framework, and D1a/D1b prove section independence at the ring
  level.

## D1c details (2026-10-28): models, independence of the model, base change

- **Models.** `C = (C⁰ → C¹)` is an arbitrary two-term complex. A model is a two-term perfect
  complex `K` with a quasi-isomorphism `u : K → C`.
  - `IsQIso.of_homotopy`: being a quasi-isomorphism is homotopy invariant.
  - `IsQIso.of_comp`: two out of three.
- **Lifts.**
  - `exists_lift` (needs `P¹` projective): a model lifts along any other model up to homotopy.
    `Q⁰` is identified with the kernel of the cone map (`coneKerEquiv`).
  - `lift_homotopic`: two lifts are homotopic.
  - `IsLift.isQIso`: a lift is a quasi-isomorphism.
- **The canonical isomorphism.** `modelIso : detCx K ≃ detCx K'` is `detQ` of any lift
  (`modelIso_eq`), with `modelIso_self` and the cocycle `modelIso_trans`. So `det C` is well
  defined independently of the model.
- **Base change.**
  - `bcAlg`: the map `⋀_R → ⋀_S` induced by an `R`-linear map.
  - `IsQIso.baseChange`: the cone of perfect complexes splits, so it stays exact.
  - `bcDet`, characterized by `bcDet φ (extBCR γ) = extBCR (φ γ)`.
  - `conePhi_baseChange`, `pushQ_baseChange`, `detQ_baseChange`.
  - `modelIso_baseChange`, for universal models: those that stay quasi-isomorphisms after
    base change.
- **Cohomology model.** `cohModel_isQIso`: when `H¹` has a section `s : H¹ → C¹`,
  `(H⁰ →0 H¹) → C` is a quasi-isomorphism. So `det C ≅ det H⁰ ⊗ (det H¹)⁻¹` when the cohomology
  is finite projective.
- **Regression.** `weierstrass_cohModel_isQIso`: the Weierstrass Čech complex `cechD W` of `𝒪`,
  over any nontrivial ring, has this perfect model. `H⁰` and `H¹` are free of rank 1.
- **Receipt.** `verification/universal_weierstrass/RECEIPT_2026-10-28_D1c_models.txt`: 22 axiom
  reports. Twenty are `[propext, Classical.choice, Quot.sound]` and two are
  `[propext, Quot.sound]`; the source scan is clean.

Still open in D1:
- **Existence of universal perfect models for proper flat `f`.** This is coherence and
  flatness of `Rf_*`. Here `det Rf_*` is defined from a given universal model of a given Čech
  complex.
- Bounded perfect complexes of length > 2, which are not needed for curves.
- The graded-line formalism with the commutativity sign `(-1)^{ac}` (this belongs with D2).
