# DRR determinant API audit (S5-DRR-A, section I)

**Status clarification (2026-10-10).** The initial API inventory at
`eb1ca9d` was a *source-only historical audit*, and the quoted sandbox
network limitation applied to its first authoring pass. Its later §0.1
documents obtaining a Lean 4.28 compiler. More importantly, the
current repository has separate, date-and-source-scoped focused
compilation and axiom receipts for many S4/C7, determinant, Serre and
horizontal-DRR layers. Those later receipts supersede any suggestion
that the entire development remains uncompiled. They do NOT establish
general geometric MUM-global, arbitrary-line pairing, GAGA, or the
metrized Quillen/Deligne isometry. The original source-reading inventory
and its exact old tree remain historical evidence, not a current
full-proof acceptance certificate.

| Item | Value |
|---|---|
| Repository tree audited | `ChangweiZhou/arithmetic-cohomology` @ `eb1ca9d` (tip of `iteration-6-sparkie-s4-c7`; accepted S4/C7 tree) |
| Mathlib | rev `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (`lake-manifest.json`, `inputRev v4.28.0`), read from a depth-1 checkout of exactly that commit |
| Toolchain | `leanprover/lean4:v4.28.0` (`lean-toolchain`) |
| Mathlib pin changed? | No |

Evidence legend used in this and the companion documents:
**[S]** read in source (file:line given); **[P]** read in the supplied preprint source
(arXiv 2509.05077v2, label given); **[T]** read in `zhou_arithmetic_cohomology.tex`;
**[D]** derived by hand in the companion documents, not machine checked;
**[M]** recalled from the literature, not checked against a source in this session.

---

## 0.1 Lean environment provenance (added after the network change)

The audit above was first written without a compiler. A compiler was obtained afterwards:

| Item | Value |
|---|---|
| Toolchain | official `leanprover/lean4` release `v4.28.0`, `lean-4.28.0-linux.zip` from GitHub releases (`release.lean-lang.org`, Reservoir and the Mathlib cache host were still denied by the egress policy, so elan could not be used) |
| Archive SHA-256 | `b02b74bb23e93e5b05f03f51ad06274814337d107718a02b6f89dc4db1387416` |
| `lean --version` | `Lean (version 4.28.0, x86_64-unknown-linux-gnu, commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b, Release)` |
| Mathlib | the pinned rev `8f9d9cff…`, built **from source** (no cache); only the import closure each target needs |
| ProofWidgets | `v0.0.87` prebuilt release archive fetched by Lake from GitHub releases (its JS target refuses to build inside a dependent package) |
| Consequence for the S4 tree | `RequestProject.Lattice.Defs` and `Arith.Codifferent` import bare `Mathlib`, so **every S4-facing module needs the full Mathlib build**; modules importing only specific `Mathlib.*` files do not |

## 1. Pinned Mathlib

| Need | Present [S] | Absent or unusable [S] | Consequence |
|---|---|---|---|
| **Exterior powers** | `⋀[R]^n M` is an `abbrev` for a **submodule of `ExteriorAlgebra R M`**, namely `(range ι)^n` (`LinearAlgebra/ExteriorAlgebra/Basic.lean:79`). `ιMulti` (`ExteriorPower/Basic.lean:56`), universal property `alternatingMapLinearEquiv` (:209), functoriality `exteriorPower.map` with `map_id` (:290), `map_comp` (:295), `zeroEquiv` (:411), `oneEquiv` (:430), `Module.Finite` (`ExteriorPower/Basis.lean:30`), `Module.Free` and `finrank_eq` **for free modules** (:152, :161), ℕ-grading `GradedAlgebra (fun i ↦ ⋀[R]^i M)` (`ExteriorAlgebra/Grading.lean:72`), `pairingDual` (`ExteriorPower/Pairing.lean:64`), functor `ModuleCat.exteriorPower` | `⋀^n` of a direct sum; any `Module.Projective` or invertibility instance for `⋀^n P`; localisation or base change of `⋀^n`; bijectivity of `pairingDual` beyond bases | Everything about `⋀^r P` for projective `P` must be built. See G2–G4 |
| **Base change of Clifford / exterior algebras** | `CliffordAlgebra.equivBaseChange` (`CliffordAlgebra/BaseChange.lean:183`) | It sits under `variable [Invertible (2 : R)]` (:40). That fails for `R = 𝓞_K` in general (e.g. `ℤ`) | Not usable for `𝓞_K`. A direct proof from `ExteriorAlgebra.lift` is needed |
| **Exterior algebra of a sum** | `CliffordAlgebra.equivProd : CliffordAlgebra (Q₁.prod Q₂) ≃ₐ evenOdd Q₁ ᵍ⊗ evenOdd Q₂` (`CliffordAlgebra/Prod.lean`, the Koszul-signed graded tensor product); the file's `variable` block (:33–36) has no `Invertible 2` | It is only ℤ/2-graded (file TODO: "upgrade to a graded algebra equivalence"), so the bidegree `(a,b)` piece `⋀^a ⊗ ⋀^b → ⋀^{a+b}` is not extracted | The wedge isomorphism for `P ⊕ Q` must be built (G3); `equivProd` is a possible sign cross-check, not a shortcut |
| **Determinant** | `LinearMap.det` (`LinearAlgebra/Determinant.lean:172`), `Basis.det` | `LinearMap.det` is an endomorphism invariant and is defined as the junk value `1` when `M` has no finite basis (definition and docstring, `Determinant.lean:168–174`), in particular for nonfree projective `M`. No determinant **line** of a module | Do not use `LinearMap.det` for nonfree projective modules |
| **Invertible modules, Picard group** | `Module.Invertible` (`RingTheory/PicardGroup.lean:78`); evaluation `Module.Invertible.linearEquiv : Dual R M ⊗ M ≃ₗ R` (:84); instances for `R`, `Dual`, `⊗` (:169, :171); `free_iff_linearEquiv` (:237); `CommRing.Pic` (:407) with `mk_tensor` (:480), `mk_dual` (:487), `mapRingHom` (:554), `ClassGroup.equivPic`; fractional-ideal units are invertible (:697). **`tensorProductComm_eq_refl` (:605): the swap on `M ⊗ M` is the identity for invertible `M`** | The converse "finite projective of constant rank one ⇒ `Module.Invertible`" is an explicit **TODO** in the file header (:51–58) | Invertibility of `⋀^r P` needs a local-to-global proof (G2). Ingredients exist: `bijective_of_isLocalized_maximal` (`LocalProperties/Exactness.lean:72`), `free_of_flat_of_isLocalRing` (`LocalRing/Module.lean:301`) |
| **Rank of a finite projective module** | `Module.rankAtStalk` (`Spectrum/Prime/FreeLocus.lean:184`), `isLocallyConstant_rankAtStalk` (:225, hypotheses `FinitePresentation`, `Flat`), `PrimeSpectrum.irreducibleSpace` for domains (`Spectrum/Prime/Topology.lean:275`), `IsLocallyConstant.apply_eq_of_preconnectedSpace` (`Topology/LocallyConstant/Basic.lean:137`) | `Module.finrank` is junk for nonfree modules | For a domain, irreducible ⇒ preconnected ⇒ one constant rank `r`. Use `rankAtStalk`, never `finrank`, for nonfree `P` |
| **Evaluation / coevaluation** | evaluation (above) | named coevaluation `R → M ⊗ Mᵛ`; triangle identities | Derive from the inverse of evaluation and `TensorProduct.lid` |
| **Complexes, determinant functors** | `HomologicalComplex`, `ShortComplex`, `HomotopyCategory`, `DerivedCategory`, `HomologicalComplex.eulerChar` (`Homology/EulerCharacteristic.lean`, ℤ-valued, uses `finrank`) | any determinant functor, Picard category, virtual category, Knudsen–Mumford construction, `K₀` of a ring | The project's own two-term calculus (section 2.1) is the only usable homological layer |
| **Sheaves of modules** | `Scheme.Modules := SheafOfModules` (`AlgebraicGeometry/Modules/Sheaf.lean:37`), abelian, pushforward ⊣ pullback, `restrict`; `tilde` (`Modules/Tilde.lean`); **presheaf** tensor `PresheafOfModules.tensorObj` (`ModuleCat/Presheaf/Monoidal.lean:54`) | monoidal structure on `SheafOfModules` (no `Sheaf/Monoidal.lean`), internal Hom, dual, invertible-sheaf predicate, `Ext` sheaves, dualizing sheaf | `L ⊗ M`, `L^∨`, `ω` on `X` must be constructed by the project (G1) |
| **Cotangent complex, lci, regularity** | `Algebra.Extension.cotangentComplex` (`RingTheory/Extension/Cotangent/Basic.lean:62`), `Algebra.Generators`, `Algebra.Presentation`, `Kaehler/JacobiZariski.lean`; morphism properties `Smooth`, `Etale`, `Flat`, `FinitePresentation`, `ClosedImmersion`, `Proper`; weakly regular sequences (`RingTheory/Regular/*`) | lci morphisms, Koszul-regular immersions, **regular local rings** (no `IsRegularLocalRing`), scheme-level cotangent complex | "regular + flat ⇒ lci" is true mathematically [M] but not derivable from the pin. See `DRR_MUMFORD_ROUTE_AUDIT.md` |
| **Steinitz / structure of projective modules over Dedekind rings** | none | `Steinitz` appears only in field theory (`PrimitiveElement.lean`) | no shortcut `P ≅ 𝔞 ⊕ 𝓞^{r-1}` |
| **Fitting ideals, characteristic ideals, length** | `Module.length` (`RingTheory/Length.lean:32`) with `LinearEquiv.length_eq` (:121), `Module.length_eq_add_of_exact` (:153), `length_submodule`/`length_quotient` (:110/:115), `Module.length_ne_top` for Artinian + Noetherian (:106). Primary decomposition over a Dedekind domain: `Submodule.isInternal_prime_power_torsion`, `exists_isInternal_prime_power_torsion` (`Algebra/Module/DedekindDomain.lean:64/:76`). Prime factorisation: `finprod_heightOneSpectrum_factorization` (`RingTheory/DedekindDomain/Factorization.lean:192`), `FractionalIdeal.count` (:292). Norms only: `Submodule.cardQuot` (`Ideal/Norm/AbsNorm.lean:57`), `FractionalIdeal.absNorm` (`FractionalIdeal/Norm.lean:60`) | **No Fitting ideal of a module** (the only `fitting` hits are Lie-algebra weight spaces and Fitting's lemma in `Artinian/Module.lean`), no characteristic ideal, no `IsArtinian` instance for finitely generated torsion modules over a Dedekind domain, no computation `length (R ⧸ 𝔭^e) = e` found | The torsion correction of `λ` cannot be quoted from Mathlib. A **project-local characteristic ideal** is needed (G11); `absNorm`/`cardQuot` see only the norm, which suffices for degrees but **not** for the class-level statement |

## 2. The accepted S4 tree

### 2.1 Two-term calculus (`Arith/TwoTermQuasiIso.lean`) [S]

`TwoTermHom dP dQ` (:40, fields `f0 f1 comm`), `id`/`comp` (:66/:72), `H0map`/`H1map` with
`_id`/`_comp` (:88–117), `TwoTermHomotopy f g` (:129, a map `h : P¹ → Q⁰` with
`f⁰-g⁰ = h∘d` and `f¹-g¹ = d∘h`) with `refl/symm/trans/compRight/compLeft` (:148–181),
`H0map_eq_of_homotopy`/`H1map_eq_of_homotopy` (:197/:206), `IsQuasiIso` (:218, both induced maps
bijective), `IsQuasiIso.comp`/`.of_homotopy`, `TwoTermHomotopyEquiv` (:266).

**Absent**: direct sums of two-term complexes (a `stabilize` of a model exists only in
`BaseLinear/Round4DTests.lean:79`), the algebraic mapping cone of a chain map, three-term
complexes, short exact sequences of complexes with connecting data, any horseshoe lemma.
(`Arith/TwoTermCone.lean` is the *compact arithmetic cone* `Cone(P• → P•_ℝ)[-1]`, not the
algebraic cone.)

### 2.2 Finite projective models (`BaseLinear/ProjectiveModel.lean`) [S]

`FiniteProjectiveModel R δ` is a two-term complex `d : P0 →ₗ[R] P1` of finite projective
modules, with `toC : TwoTermHom d δ` and `quasiIso : IsQuasiIso toC`. Existence over a Dedekind
domain: `exists_finiteProjectiveModel`. Comparison: `projectiveModel_comparison` is **defined as
the `choose` of an existence statement** (`exists_comparison`), so it is *not* a canonical map. The
canonical content is: `projectiveModel_comparison_unique` (any chain map over `C` is homotopic to
it), `projectiveModel_cmp_refl`, `projectiveModel_cmp_trans` (both **up to homotopy**), and for
compact cohomology `cmp_eq_of_over`, `cmpEquiv_refl`, `cmpEquiv_trans`.

> **Consequence (G6).** A determinant isomorphism built from `projectiveModel_comparison` is only
> canonical once one proves that it depends only on the homotopy class of the chain map. That lemma
> does not exist and is not a formality (see `docs/DRR_PROOF_ARCHITECTURE.md`, step A2).

### 2.3 Geometric inputs [S]

* `ProjectiveFlatRelativeCurve K` (`Round4E/ProjectiveCurve.lean:84`) has exactly the fields
  `X, f, dimension, embedding, closed, overBase, flat, relDimOne` (the last is
  `∀ s, topologicalKrullDim (f.fiber s) = 1`). **No** regularity, integrality, reducedness,
  geometric connectedness, lci or Gorenstein data. Disjoint unions and non-Cohen–Macaulay fibres
  satisfy it. DRR cannot be stated at this generality (`ω` need not be invertible).
* An invertible sheaf is not a Mathlib notion here: `LineBundleAtlas L 𝔘 := ∀ i, ModuleTrivialOn L (𝔘.U i)`
  (`Curves/FiniteAffineCover.lean`), i.e. *frames on a finite affine cover*.
* S4 endpoints: `arithmeticCurve_Hq_finite` (`ProjectiveFiniteness/ArithmeticCurve.lean:17`),
  `projectiveCurve_OKModel` (`ArithmeticModel.lean:19`), `projectiveCurveOKModel` (:28, a `choose`),
  `projectiveCurve_OK_codifferentDuality` (:34). The model type is
  `OKGeomModel φ L 𝔘 := FiniteProjectiveModel (𝓞 K) (cechComplexR φ L 𝔘)` (`BaseLinear/OKModel.lean:151`).
* Torsion in `H¹` is retained (`FiniteProjectiveModel.H1_equiv`), as required for `λ_π`.

### 2.4 Coefficient tensoring and the P¹ benchmark [S]

* `projectiveCoefficient φ F P` (`TwistGeneration/ProjectiveCoefficientSheaf.lean:50`) is the module
  sheaf `P ⊗_R F` for finite projective `P`; `P1TwistCoeff` (`SheafCohomology/P1TwistCoeff.lean`)
  gives `H^j(ℙ¹_R, 𝒪(n) ⊗ M) ≃ H^j(ℙ¹_R, 𝒪(n)) ⊗_R M`. This is what makes the base-twist
  regression (`DRR_NORMALIZATION_AUDIT.md`, section 6) formalisable without any new sheaf tensor.
* `p1OKModel K n` (`BaseLinear/P1Regression.lean`) is the explicit complex
  `[𝓞_K^{(n+1)₊} --0--> 𝓞_K^{(-n-1)₊}]`, free with **zero differential**.

### 2.5 Existing group-level DRR shadow [S]

`Lattice/DeligneRR.lean`: `quad_zero`, `quad_neg`, `relative_drr` (`q` quadratic with cross-effect `b`
and Serre symmetry `q(ω-L)=q(L)` ⇒ `2•q L = b L L - b ω L`), `quad_zsmul`, `quad_zsmul_degree`,
`absolute_drr_degree` (Mumford input carries `degΔ`). `Lattice/Determinant.lean`: R.01 torsion
calibration. These are *numerical shadows* over abelian groups, with no coherence. They fix the
sign `+6` (see `DRR_NORMALIZATION_AUDIT.md`).

## 3. Gaps, ranked

| ID | Gap | Needed for | Size | Notes |
|---|---|---|---|---|
| G1 | `L ⊗ M`, `L^∨`, `O(D)` for line bundles on `X` as `X.Modules` with atlases and Čech models | Deligne pairing `⟨L,M⟩`, `ω^{-1} ⊗ L` | **large** | No sheaf tensor in the pin. Čech-cocycle level construction (tensor = product of transition data) is the likely route |
| G2 | `⋀^r P` invertible for `P` finite projective of constant rank `r` | Part II | medium | Local-to-global over maximal ideals; needs `⋀` localisation (G2a) |
| G2a | `⋀^n` commutes with localisation / base change without `Invertible 2` | G2 | medium | Direct proof from `ExteriorAlgebra.lift`; `equivBaseChange` cannot be used |
| G3 | wedge isomorphism `⋀^a P ⊗ ⋀^b Q ≃ ⋀^{a+b}(P ⊕ Q)` with Koszul sign bookkeeping | `det(P ⊕ Q)` | medium | Prove for free modules over local rings, then localise |
| G4 | `det(P^∨) ≃ (det P)^∨` | duality, `λ` of dual complex | medium | Via `pairingDual` + local freeness |
| G5 | cone and short-exact calculus for two-term complexes (acyclic ⇒ trivialisation; quasi-iso ⇒ induced iso; horseshoe) | DET1, additivity | **large** | New; modelled on `exists_lift_of_quasiIso` |
| G6 | independence of the induced determinant iso from the homotopy class | DET1 canonicity | medium–large | See architecture step A2 |
| G7 | relative effective Cartier divisor `D ⊂ X` finite flat over `S`, norm functor, sequence `0→M→M(D)→M(D)|_D→0` | cube structure / `⟨O(D),M⟩ = N_{D/S}(M|_D)` | **large** | Horizontal divisors are finite flat; vertical divisors are not |
| G8 | chain-level trace and perfect pairing (GD1) | Serre symmetry | **large** | Belongs to DRR-B |
| G9 | `ω_π`, lci data, regular ⇒ lci | `ω` | **large** | Belongs to DRR-B |
| G10 | graded vs ungraded determinant lines (Koszul sign) | coherence | conceptual | See normalization audit, section 3 |
| G11 | project-local characteristic ideal `charIdeal T` of a finitely generated torsion `𝓞_K`-module `T`, later identified with `Fitt₀` | torsion factor of `λ` (COHFORM) | medium | See section 4.1 |
| G12 | a lattice in an **abstract** one-dimensional `K`-space is `Module.Invertible` | invertibility of `Det M` | small | `PicardGroup.lean:697` is for `(Submodule R A)ˣ` with `A` an algebra: transport along a chosen `V ≃ₗ[K] K`; the choice must not leak into canonicity statements |

## 4. What this audit changes in the plan

1. **Start with class-level (`CommRing.Pic`) statements, then upgrade.** `Pic` is in Mathlib with its
   group structure, so every identity can first be proved as an equation in the finite group
   `Pic(𝓞_K)`. This is non-vacuous (the class group is finite but not trivial), unlike
   statements in `Pic ⊗ ℚ`. Canonical isomorphisms with coherence come second.
2. **The determinant layer is purely algebraic and self-contained** (G2–G6): it needs no geometry
   and no sheaf tensor. It can be built and tested on `p1OKModel` immediately.
3. **Everything geometric (G1, G7, G8, G9) is the real cost**, and none of it is a formality in
   the pinned library.

### 4.1 The characteristic ideal (engineering issue raised in review)

The Dedekind-lattice route needs, for each finitely generated torsion `𝓞_K`-module `T`, an ideal
`charIdeal T` with: (a) invariance under `≃ₗ`, (b) multiplicativity on short exact sequences,
(c) `charIdeal (𝓞_K ⧸ 𝔞) = 𝔞` for `𝔞 ≠ 0`, (d) `Nat.card T = absNorm (charIdeal T)`, and later (e) agreement with `Fitt₀`.
Candidate definitions, in decreasing order of preference:

| Option | Definition | Obligations beyond Mathlib [S] |
|---|---|---|
| C1 | `∏ᶠ v : HeightOneSpectrum 𝓞_K, v.asIdeal ^ (Module.length 𝓞_K (v-primary part of T)).toNat` | finiteness of length of the primary parts (no `IsArtinian` instance found); additivity of the primary-part functor on exact sequences of torsion modules; `length (𝓞_K ⧸ 𝔭^e) = e` |
| C2 | lattice index `Det(B)·Det(B')^{-1}` for a presentation `0 → B → B' → T → 0` by projectives | independence of the presentation (Schanuel-type) |
| C3 | ideal generated by the determinant of a square presentation matrix | existence and independence of presentation |

C1 is the recommended definition (it matches the review's suggestion); it makes (a) immediate from
`LinearEquiv.length_eq`, (b) a statement about exactness of primary components (available through the
`isInternal_prime_power_torsion` decomposition or through localisation), and (d) a comparison with `cardQuot`.

## 5. Compile probes (run; results)

Run with Lean 4.28.0 against the pinned Mathlib. Sources and outputs: `Probes/` (README has the table).
**The route is cheap at the level of basic definitions; the real costs are further down (section 6).**

| Probe | Goal | Result |
|---|---|---|
| P1 | finite length of f.g. torsion modules over `𝓞 K` | step 1 **compiles** (`exists_nonzero_smul_eq_zero`); step 2 waits for `Mathlib.LinearAlgebra.FreeModule.IdealQuotient` (not in the built closure); step 3 is `Module.length_ne_top` from `Finite M`. No general-Dedekind `IsArtinian` instance exists; for `𝓞 K` the route via finite quotients is short |
| P2 | `length (R ⧸ p^e) = e` | elaborates; **needs `p ≠ ⊥`** (false for a field); proof not attempted (≈80–150 lines) |
| P3 | invertibility of lattices | **all compile**: instance for `(Submodule R K)ˣ`; nonzero fractional ideal is a unit; nonzero f.g. `R`-submodule of `K` is invertible; same for a lattice in an abstract `K`-line given `K ≃ₗ[K] V` (G12 resolved) |
| P4 | `FractionalIdeal` to units | **compiles** via `FractionalIdeal.coeSubmoduleHom` (a ring hom) and the `Semifield (FractionalIdeal A⁰ K)` instance |
| P5 | top exterior power of a vector space is a line | **compiles** |
| P6 | wedge of exterior powers as a bilinear map | **compiles** (needs `unfold exteriorPower` before `pow_add`) |
| P7 | `exteriorPower.map` of an equivalence | **compiles** (`map_id` has `n` implicit) |
| P8 | constant rank over `𝓞 K` | **compiles** |
| P9 | `p1OKModel` | pending the full build |

## 6. What the probes say about cost

* **Cheap (verified):** definitions of `Det` as a lattice, its invertibility (G12), the wedge bilinear map (A7 first
  half), functoriality of `⋀^n` for equivalences, constant rank (P8).
* **Characteristic ideal (G11):** option C2 (lattice index by a presentation, independence by Schanuel and a
  fibre-product argument) avoids lengths, Artinian instances and Smith normal form altogether; option C1 needs P1
  step 2 and P2 (each moderate). C2 is now preferred for the first milestone.
* **Still expensive, not probed:** the product formula `Det(M × N) = Det M · Det N` (needs a Laplace-type expansion;
  the cheapest route found is a reference-form formalism with `AlternatingMap.domCoprod`, where both inclusions
  are immediate), the canonical `K`-level wedge calculus for short exact sequences (A7), and everything geometric.
* **Mistakes found by the compiler in my own probe code** (kept as a record): `Module.IsTorsion` is a `Prop`
  (not an instance binder); `⋀`-notation hides `pow_add` until `unfold exteriorPower`; `exteriorPower.map_id` has `n`
  implicit; `Module.Invertible.congr` goes from an invertible module to anything equivalent to it.
