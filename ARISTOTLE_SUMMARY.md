# Summary of changes for run e31961a1-cff9-40f9-987a-07b99a8d0714
Round 4D is finished, with one gap: no specific number field with a nonfree codifferent was formalized (test 2 below). The geometric models now keep their 𝓞_K-linearity all the way from actual sheaf cohomology to the compact cone. They plug into the Round-1 codifferent duality, and the result does not depend on which model is chosen. C7 (finiteness of H⁰ and H¹) is still an explicit hypothesis and is not claimed as solved.

The full `lake build` succeeds (8168 jobs) with no warnings in the new files. A search finds no `sorry`, `admit`, user `axiom`, `unsafe` or `implemented_by`. `Audit.lean` now has 71 `#print axioms` lines for B1–B13, the main theorem and the tests; all depend only on `propext`, `Classical.choice` and `Quot.sound`. That output is appended to `AXIOM_AUDIT.txt`. Full details, line counts and limitations are in `ROUND4D_REPORT.md`.

All new code is in `RequestProject/BaseLinear/` (9 files, 2285 lines):

- **R-action (B1–B4):** For any scheme over Spec R, R acts on the sections and on Mathlib's sheaf cohomology of an 𝒪_X-module, reusing the Round-4B scalar-action mechanism. Restriction, Mayer–Vietoris, the Čech-to-sheaf H⁰/H¹ equivalences and refinement are all R-linear.
- **R-linear Čech complex (B5, B6):** `cechComplexR` is the R-linear Čech complex. Restricting it to ℤ gives the Round-4C complex by `rfl`, so the Čech theory is not duplicated. The trivialized complex and the frame changes are R-linear too.
- **Projective models (B7, B8):** `FiniteProjectiveModel` exists over any Dedekind domain when H⁰ is finite and torsion-free and H¹ is finite. H¹ is not assumed projective or torsion-free, and the quasi-isomorphism is proved on kernel and cokernel. Models come with comparison maps, which are quasi-isomorphisms, unique up to R-linear homotopy, and coherent under identity and composition.
- **𝓞_K-model (B9):** `OKGeomModel` exists given 𝓞_K-finiteness of H⁰ and H¹. Torsion-freeness comes from flatness, and the old ℤ-finiteness conditions are derived rather than assumed.
- **Comparison with the old ℤ-models (VII, B10):** Restricting an 𝓞_K-model to ℤ gives a valid Round-4C model. Its compact cone is literally the same (`rfl`) and is canonically identified with that of every old ℤ-model, so no earlier calculation changes.
- **Codifferent duality (B11, B12):** The actual Round-1 theorem, applied to the 𝓞_K-linear differential, gives duality in all three degrees with the number-field codifferent. It is compatible with model comparisons, via the Round-4A naturality theorem.
- **Main theorem:** `curve_OK_codifferentDuality` applies to a proper flat relative curve with C7 over 𝓞_K. It gives an 𝓞_K-model P_L → Čech(X, L), duality in all three degrees, and compatibility with every other model. The duality and independence parts are packaged as two named statements with discrete topologies on the terms, to keep compilation fast.
- **ℙ¹ regression (B13):** I built the map 𝓞_K → Γ(ℙ¹, 𝒪) and proved that the general action on O(n) equals the Round-3B scalar action. The Round-4B isomorphisms of `p1_numberField_arithmetic_duality` are *equal* to the new model duality followed by the already proved identification of the dual complex (degrees 1 and 2 by `rfl`; degree 0 is trivial). The same agreement holds for an arbitrary 𝓞_K-model of ℙ¹.
- **Cleanup (XI):** Comments in `Curves/RelativeCurve.lean` now say that `proper` is used only for separatedness, `flat` only for torsion-freeness, and `relDimOne` is not used. `relDimOne` was kept, and no statement changed.
- **Tests (`Round4DTests.lean`):** all ten required items are present:
  - R = ℤ reproduces the old models.
  - Test 2 is weaker than asked: the codifferent (rank one, not necessarily free) is accepted as a model term without choosing a basis, but no field where it is actually nonfree was formalized.
  - Torsion in H¹ stays visible (δ = 2 on ℤ).
  - 𝓞_K → ℤ gives the same compact cone.
  - ℙ¹ with O(0), O(−2) and O(2)/O(−4).
  - B11 in all three degrees.
  - B12 for a genuine model change (adding a summand 𝓞_K → 𝓞_K by the identity).
  - B13 against the existing ℙ¹ theorem.

Other limitations:
- B11 is abstract duality of the model; identifying the reversed dual with ω ⊗ L⁻¹ ⊗ d_K⁻¹ is left for Round 5.
- ℙ¹ over 𝓞_K is still not shown to be a `ProperFlatRelativeCurve`.
- The ℙ¹ map 𝓞_K → Γ(ℙ¹, 𝒪) is built directly by gluing the chart constants; it is not shown to come from Mathlib's structure morphism.
- `P1RegressionModels.lean` takes about 3–4 minutes to build.

# Summary of changes for run 4e316fe8-c936-43cf-979c-d3fd58d0e4ac
Round 4C is partly done. The chain (X, L) → finite affine trivializing cover → actual Čech complex → actual sheaf H⁰/H¹ → finite free two-term model P_L → H^i_ar(X, L), with independence of the chosen model, is formalized and builds. But the principal theorem still assumes the finiteness result C7, which is unproved in general.

All new code is in `RequestProject/Curves/` (13 files, 2461 lines). A full `lake build` succeeds with no `sorry`, `admit`, user `axiom` or `unsafe`. Throughout, H^q is Mathlib's derived-functor sheaf cohomology; it is never defined as Čech cohomology. `Audit.lean` now has 73 more `#print axioms` lines (also recorded in `AXIOM_AUDIT.txt`), all using only `propext`, `Classical.choice` and `Quot.sound`. The P¹ regression tests are kept. `ROUND4C_REPORT.md` has the full report, including results by C-label, limitations and exact line counts per file.

**What was proved:**
- **Covers:** `FiniteAffineCover` has no acyclicity data. Trivialization is a separate condition (`ModuleTrivialOn`, `LineBundleAtlas`, `Trivializes`).
- **C1:** in a separated scheme, the intersection of two affine opens is affine (`isAffineOpen_inf_of_isSeparated`).
- **C2:** H¹ = H² = 0 on an affine open, but only for modules that are trivial on that open.
- **C3:** the Mayer–Vietoris sequence is exact for any two opens and any abelian sheaf, in all degrees.
- **C4:** H⁰ = ker δ and H¹ = coker δ for two affine trivializing opens.
- **C5 (Route A, general Čech):** Čech H⁰ and H¹ equal sheaf H⁰ and H¹ for any finite cover with H¹(Uᵢ) = 0. This is degrees 0 and 1 only; d¹ ∘ d⁰ = 0 is also proved.
- **C6:** `TrivializedLineBundleCechComplex`, built from transition functions. Proved: the cocycle identity, agreement with the actual sheaf Čech differential, and an explicit isomorphism under change of local frames.
- **C8:** the finite free model `FiniteFreeModel` exists via `exists_finiteFreeModel` (the request's Level 3). It keeps torsion in H¹ visible.
- **C9:** canonical comparison isomorphisms between any two models, unique up to homotopy, transitive and the identity on a single model (`arithCohomology_model_independent`).
- **Refinement:** refining the cover does not change the arithmetic cohomology.
- **Principal theorem:** `ProperFlatRelativeCurve.curve_finiteModel` (proper, flat, fibres of dimension 1). It defines H^i_ar(X, L) := H^i_cmp(P_L) and proves independence of the chosen model.

**Tests:**
1. P¹ with O(n) gives back the earlier rounds' H^i_ar.
2. A three-open refinement of P¹ gives the same arithmetic cohomology.
3. H¹(P¹, O(−2)) is nonzero, both as sheaf cohomology and in every model.
4. C7 holds for P¹.
5. A model keeps 2-torsion in H¹.

**Limitations:**
- **C7 is unproved in general.** Mathlib has no coherence or finiteness theorem for cohomology along proper morphisms (checked in `CoherenceAudit.lean`). So the principal theorem takes "H⁰(X, L) and H¹(X, L) are finitely generated" as explicit hypotheses, not structure fields. This is the main remaining blocker.
- **C2 is narrow:** only q = 1, 2, and only for sheaves trivial on the affine open. Vanishing for general quasicoherent sheaves is not proved.
- **P¹ over 𝓞_K is not shown to be a `ProperFlatRelativeCurve`.** Its properness, flatness and relative dimension are not proved, so the P¹ tests use the cover, Čech and model results directly rather than the principal theorem.
- **The trivial family C × Spec 𝓞_K was not formalized.**
- **The torsion example is purely algebraic** (the complex ℤ → ℤ, multiplication by 2), not geometric.
- **Models are over ℤ, not 𝓞_K:** they are finite free ℤ-modules, and 𝓞_K-linearity is not tracked.

# Summary of changes for run ef73dc25-7fff-46af-86d4-8dccbea87ba4
Round 4B is finished. For an arbitrary number field `K`, the arithmetic duality on ℙ¹ over `𝓞 K` (N6) is now proved with no hypothesis that the codifferent is projective. The full `lake build` succeeds (8146 jobs). A search finds no `sorry`, `admit`, user `axiom`, `unsafe` or `implemented_by`. All 44 new axiom receipts show only `propext`, `Classical.choice` and `Quot.sound`. The full write-up, with per-file line counts, is in `ROUND4B_REPORT.md`.

**The codifferent** (`NumberField/Codifferent.lean`)
- **Objects:** `Dinv K` is the existing Round-1 module `Hom_ℤ(𝓞 K, ℤ)`, so no second module structure is introduced. The codifferent is Mathlib's own trace-dual fractional ideal, `FractionalIdeal.dual ℤ ℚ 1`.
- **Trace pairing:** `tracePairing` is built from Mathlib's integral trace, so Tr(ab) ∈ ℤ is proved rather than assumed.
- **N1:** `codifferentEquivZDual` is an `𝓞 K`-linear equivalence from the codifferent onto `Hom_ℤ(𝓞 K, ℤ)`, sending x to (a ↦ Tr(xa)). Injectivity and surjectivity are proved separately. An integral basis is used only inside the surjectivity proof, to build a preimage.
- **N2:** `Dinv` is an invertible module, hence projective. The route is: a nonzero fractional ideal of a Dedekind domain is invertible, and this transfers along N1. No generator or principality assumption is made. `Dinv` has rank one over `𝓞 K`, and `K ⊗ Dinv` is one-dimensional.
- **N3:** `Dinv` is finite and finitely presented; both follow from invertibility.
- **N4:** `numberField_codifferentDualEquiv` is the Round-1 map specialised to `𝓞 K`. `traceDualEquiv_eq_round1` shows that going through the trace dual gives the same map, so there is one codifferent duality.

**N5** (`SheafCohomology/CoeffLinear.lean`)
- Ring elements act on the coefficient sheaf by actual sheaf endomorphisms. This gives a genuine module structure on its sheaf cohomology.
- `P1TwistCoeff_sheafH_linearEquiv` is the `R`-linear equivalence H^j(O(n) ⊗ M) ≃ H^j(O(n)) ⊗ M, for every finite projective M and every j. Its underlying additive map is the Round-4A comparison.

**N6 and N7** (`NumberField/P1Duality.lean`)
- **N6:** `p1_numberField_arithmetic_duality` gives ContChar(H^i_ar(ℙ¹_{𝓞K}, O(n))) ≃+ H^{2−i}(ℙ¹_{𝓞K}, O(−n−2) ⊗ d_K⁻¹) for i = 0, 1, 2.
  - The former hypothesis `[Module.Projective (𝓞 K) Dinv]` is now supplied by the N2 theorem.
  - As in earlier rounds, `𝓞 K` is given the discrete topology. `..._of_topology` proves the same result for any topology on `𝓞 K`.
  - The statement is three conjoined equivalences, one per degree, rather than being indexed by `i : Fin 3`.
- **N7:** in degree 1, the character attached to η ⊗ x sends a cone class [(q, y)] to φ_ℝ(y) mod ℤ, where φ(c) = Tr_{K/ℚ}(x·⟨s_c, η⟩). It is shown to agree with the Round-2 Laurent residue, the Round-3B sheaf residue pairing, and the Round-1 character map.

**Tests** (`NumberField/Tests.lean`): all 10 required tests are covered.
- Dinv ℚ ≃ ℤ (evaluation at 1); Dinv ℚ is projective and free of rank one.
- N4 for 𝓞 K and 𝓞 K².
- N6 for n = 0, −2, 2 and −4, plus the O(2) × O(−4) Gram matrix over 𝓞 K.
- N7 at n = 2.
- The earlier tests still build.
- The only explicit generator of the codifferent is in the ℚ test, not in the general theorem.

For K = ℚ, N6 reduces to the untwisted duality over 𝓞 ℚ. Transporting that statement along 𝓞 ℚ ≅ ℤ to the literal Round-3B theorem over ℤ is **not** formalized. The optional ℚ(i) test was not attempted.

**Audit:** `NumberField/CodifferentAudit.lean` type-checks the APIs that were used. `Audit.lean` and `AXIOM_AUDIT.txt` are extended; the first 490 lines of `AXIOM_AUDIT.txt` are unchanged. The 5 new Lean files total 935 lines. No Round 1–4A Lean file was changed, so the Round-4A docstring in `P1TwistDinv.lean` still describes projectivity as an assumption.

**Mathlib:** nothing blocked this round. The one missing piece was an identification of Mathlib's codifferent with `Hom_ℤ(𝓞 K, ℤ)`, which N1 now provides. N6 is an additive equivalence only, because the character side has no `𝓞 K`-module structure.

# Summary of changes for run f0a7d233-65da-4fe8-8402-99b8ba9939be
Round 4A is done for both mandatory targets; the optional Kähler target (Part VI) was not attempted. The full `lake build` succeeds. A search finds no `sorry`, `admit`, user `axiom`, `unsafe` or `implemented_by` anywhere in `RequestProject/`. In the regenerated `AXIOM_AUDIT.txt`, every result depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Target A: representative independence** (`Arith/TwoTermQuasiIso.lean`, `Arith/CompactConeQuasiIso.lean`, `Arith/QuasiIsoDuality.lean`)
- **Basic theory:** chain maps of two-term complexes with induced maps on `H⁰ = ker` and `H¹ = coker`, proved functorial. Chain homotopies give equal induced maps. `IsQuasiIso` means the induced maps on `H⁰` and `H¹` are bijective, and it is closed under identity and composition.
- **Cone map:** a chain map induces a chain map of compact cones, hence maps `cmp0/1/2` on `H^i_cmp`. These agree with the Round-1 formulas in each degree.
- **D1** (`compactCone_equiv_of_quasiIso`): for a quasi-isomorphism, the maps on `H^i_cmp` (`i = 0, 1, 2`) are bijective. The equivalences come from these maps, not from counting arguments. In degree 1 they respect the torsion extension without splitting it.
- **Coherence and corollaries:** `compactConeEquiv_id` and `compactConeEquiv_comp`. A chain-homotopy equivalence gives compact-cone equivalences. In degrees 1 and 2 the equivalences are also homeomorphisms.
- **D2** (`compactCone_duality_quasiIso_natural`): the duality square with `dual(f_*)` and `H(f†)` commutes in degrees 1 and 2, and all its maps are bijective.

**Target B: an actual coefficient sheaf** (`SheafCohomology/CoeffSheaf.lean`, `CoeffModule.lean`, `P1TwistCoeff.lean`, `P1TwistDinv.lean`)
- `P1TwistCoeff R M n` is an actual sheaf of `𝒪`-modules, with the sheaf axiom proved.
- **C1:** `P1TwistCoeff R R n ≅ P1Twist R n`.
- **Sections and differential:** the chart sections are identified and the Čech differential computed. Cohomology on the standard opens vanishes in degrees 1 and 2.
- **C2:** `H^j(O(n) ⊗ M) ≃+ H^j(O(n)) ⊗_R M` for every `j`, `H²` vanishes, and the free case `M = R^r` is covered.
- **C3:** `sheafH_Dinv_geometric` proves the comparison for `Dinv`.
- **C4:** `p1_arithmetic_serre_duality_coeff` now lands in the cohomology of the actual sheaf. The degree-1 residue + codifferent formula is `p1ArithDualityCoeff_h1_symm_tensorWith`.

**M1** (`SheafCohomology/P1ModelIndependence.lean`): `p1_arithmeticCohomology_independent_of_model`. `p1GlobalCohomologyComplex` is documented, via the alias `p1FinitePerfectModel`, as one finite model; no `RΓ` is defined.

**Tests** (`Arith/QuasiIsoTests.lean`, `SheafCohomology/P1Round4ATests.lean`): VIII.A 1–5, the Round-2 ℙ¹ Čech retract as a homotopy equivalence, VIII.B 6–10, and M1 for the model with a contractible summand added.

**Audit and report:** `RequestProject/Audit.lean` now prints axioms for D1, D2, C1–C4, M1 and the supporting lemmas. To fix a name clash with `Lattice/Poisson.lean`, two new declarations were renamed to `coneTorusMap`/`coneTorusEquiv`. The 10 new files total 2690 lines; per-file counts are in `ROUND4A_REPORT.md`.

**Scope limitations:**
1. **K1/K2 not done.** `P1KaehlerSheaf` is still only the glued sheaf with `≅ O(-2)`; it is not called Ω¹. A proof would need derivations of the structure sheaf on every open set, which is not available.
2. **Sheaf built as a Hom.** Mathlib has no tensor product on sheaves of modules, so the coefficient sheaf is `Hom_R(M^∨, O(n))`. For finite projective `M`, its sections are canonically `O(n)(U) ⊗_R M`; the chart identifications go through this.
3. **Not `R`-linear.** C2 and C3 are additive equivalences (`≃+`) only.
4. **`Dinv` projectivity is a hypothesis.** C3, C4 and M1 assume `[Module.Projective R (Dinv ℤ R)]`, because Mathlib lacks this for Dedekind domains. It is discharged whenever `Dinv` is free of rank one. Test 8 is stated in that generality because for `R = ℤ` two competing `ℤ`-module structures on `Dinv ℤ ℤ` clash. Test 10 is likewise stated for general `R` with `n = 0`, not for `R = ℤ`.
5. **Two-term scope only.** D1, D2 and M1 cover two-term complexes of finitely generated free abelian groups; D2 and M1 also need discrete degree-1 terms. No general derived-category theorem is claimed, and no localisation category is built.

All of this is committed.

# Summary of changes for run 0dc8f2a2-c01e-48cc-947e-3bd01ba68613
Round 3B is done. The principal endpoint (A6) is proved: for `R` finite free over ℤ and every `n`, `ContChar(H^i_ar(ℙ¹_R, O(n))) ≃+ H^{2-i}(ℙ¹_R, O(-n-2)) ⊗_R Dinv` for i = 0, 1, 2. Here `H^j` is Mathlib's derived-functor sheaf cohomology (`Sheaf.H'`) of the actual twisting sheaf on `Proj R[X₀,X₁]`, not a Čech group. No affine-acyclicity or Čech-comparison hypothesis appears in any final statement. Full `lake build` succeeds (8131 jobs). There is no `sorry`, `admit`, user axiom, `unsafe` or `implemented_by` anywhere under `RequestProject/`.

**Two limitations to know first:**
- **Degrees:** affine vanishing is proved only for H¹ and H², and `H^q(ℙ¹_R, O(n)) = 0` only for q = 2, not for all q > 0. A6 only needs q ≤ 2, so it is unaffected.
- **Coefficients:** Mathlib has no way to tensor a sheaf of modules with an `R`-module. So `H^j(O(m) ⊗ Dinv)` is realised as the base change `H^j(O(m)) ⊗_R Dinv` (`sheafH_Dinv`). The flat-base-change comparison with a tensored sheaf is not proved.

**By section** (all files are in `RequestProject/SheafCohomology/`):
- **I. Affine acyclicity.** Degree 1 was already proved. New in degree 2:
  - Injective sheaves are flasque (`Flasque.lean`).
  - Degree-2 Čech vanishing of 𝒪 on basic-open covers (`AffineCech2.lean`).
  - `H2_subsingleton_of_trivialOn_affine` (`H2Vanishing.lean`): H² vanishes on an affine open for a sheaf trivialised there. The proof shifts dimension through an injective embedding, using the long exact Ext sequence.
  - This covers sheaves trivialised on the open, which includes O(n) on U₀, U₁, U₀∩U₁. It is not the general quasi-coherent theorem.
- **II. Mayer–Vietoris.** Built on Mathlib's Mayer–Vietoris long exact sequence (`MayerVietorisNaturality.lean`):
  - H⁰ = ker δ and H¹ = coker δ, natural in the sheaf.
  - `H2_union_subsingleton`: H² of the union vanishes if H¹ vanishes on U∩V and H² vanishes on U and V.
- **III. Computations (A3).**
  - `P1Twist_sheafH2_eq_zero` proves H²(ℙ¹_R, O(n)) = 0.
  - Scalar multiplication on O(n) makes the sheaf cohomology groups `R`-modules, and the identifications with Round-2 Čech cohomology are `R`-linear (`P1Twist_sheafH0/H1_linearEquiv`).
  - `sheafH0_coeff` and `sheafH1_coeff` are, by definition, those identifications followed by the Round-2 coefficient maps.
  - The three cases are `sheafCohomology_nonneg`, `sheafCohomology_neg_one` and `sheafCohomology_le_neg_two`.
  - Multiplication by monomials acts on H⁰ and H¹ as the Round-2 maps (`sheafH0_geomMul`, `sheafH1_geomMul`).
- **IV. Packaging.** Mathlib has no derived global-section functor, so no name uses `RΓ`. `p1GlobalCohomologyComplex` is the two-term complex P_n, and `p1GlobalCohomologyComplex_computes_sheafCohomology` proves its cohomology is the actual sheaf cohomology.
- **V. Serre duality (A4).**
  - `sheafSerreDualityH1_apply` shows the isomorphism is `η ↦ (s ↦ ⟨s, η⟩)`, where the pairing is the transported residue pairing; it is not a rank comparison.
  - The complementary statement is `sheafSerreDualityH0`.
  - `sheafSerrePairing_basis` gives the Gram matrix in the monomial bases.
- **VI. Codifferent duality (A5).** `sheafAbsoluteSerreDuality`, built from A4 and the Round-1 codifferent equivalence. It sends η ⊗ d to s ↦ d(⟨s, η⟩).
- **VII. Arithmetic cohomology (A6)** (`P1SheafArithmetic.lean`).
  - `H0ar`, `H1ar`, `H2ar` are the Round-1 compact cone of the geometric complex, and they equal the Round-2 `p1Hicmp` by definition.
  - `p1_arithmetic_serre_duality` is the endpoint.
  - `p1ArithDuality_h1_symm_tmul` shows the degree-1 duality is induced by the residue pairing on actual sheaf cohomology.
- **VIII. Tests** (`P1SheafRound3BTests.lean`), all on actual sheaf cohomology:
  - O(0), O(1), O(-1), O(-2), O(-4);
  - the H¹(O(-2)) generator has coefficient (1) and Čech class [x⁻¹];
  - ⟨1, [x⁻¹]⟩ = +1;
  - the O(2) × O(-4) Gram matrix is the identity;
  - multiplication naturality on H⁰ and H¹;
  - over ℤ[i], the absolute pairing of a·1 with [x⁻¹] ⊗ Re is Re(a);
  - A6 in degrees 0, 1, 2 for n = 0, 1, −1, −2, −4, plus the case R = ℤ.

**Acceptance gate.**
- `RequestProject/Audit.lean` now imports all 20 sheaf-cohomology files and has 55 new `#print axioms` lines.
- The receipts are in `AXIOM_AUDIT.txt`: every entry depends only on `propext`, `Classical.choice` and `Quot.sound`.
- No Round-1, Round-2 or Round-3A file was changed.
- `ROUND3B_REPORT.md` has been rewritten. It covers the proof method, the limitations above, and the per-file line counts: 2627 lines of Lean across the 20 files, 10 of which (1,659 lines) are new this round.

# Summary of changes for run 17c25f7f-7989-4bcd-bb57-f95cecce0f48
Round 2 is complete. G1–G12 are proved for the standard two-chart Čech model of ℙ¹_R, and that model now feeds the unchanged Round-1 compact cone. The one gap is that this Čech cohomology is **not** identified with sheaf cohomology, because the installed Mathlib lacks the pieces needed for that (section 13 below). The full technical report, in your sections 1–13, is in `ROUND2_REPORT.md`.

**1. Mathlib audit (`Geometry/P1MathlibAudit.lean`, in the build).**
- Found and type-checked: `Scheme`, `Spec`, `Proj` with its affine charts, `Scheme.Modules`, `tilde`, `IsQuasicoherent`, `Sheaf.H`, a Mayer–Vietoris sequence, an abstract Čech complex, ring-level Kähler differentials, and Laurent polynomials.
- Not found: a named ℙ¹/ℙⁿ, `O(n)` or line bundles, affine vanishing, a Čech-to-sheaf comparison, `RΓ`, direct images, a sheaf Ω¹, dualizing sheaves, Serre or Grothendieck duality.
- So I took Path B. Every object is named `P1Cech.*`; nothing is called `RΓ`.

**2. Build.**
- Full `lake build` succeeds (8097 jobs).
- A search for sorry/admit/axiom/unsafe matches only the `#print axioms` lines and one comment in `Audit.lean`.
- New Lean code is 2322 lines: 11 new files plus 79 lines in `Audit.lean`. 14 files changed in total; Round-1 files are untouched.

**3. The Čech model.**
- Cover `U₀ = Spec R[x]`, `U∞ = Spec R[y]`, `y = x⁻¹`; the fixed convention is `e∞ = x^n e₀`.
- `δ_n(f,g) = x^n g(x⁻¹) − f(x)`, for any coefficient module M.
- The criterion "η is in the image of δ_n ⟺ η_k = 0 for n < k < 0" is proved.
- For M = R, `ringCechD_eq` shows the model is the complex built from the actual rings `Polynomial R` and `LaurentPolynomial R`.

**4. H⁰/H¹ of O(n) (G1–G3), for every n ∈ ℤ.**
- Explicit isomorphisms: H⁰ ≃ M^{(n+1)₊} via the coefficients of 1, x, …, xⁿ, and H¹ ≃ M^{(−n−1)₊} via the classes of x⁻¹, …, x^{n+1}.
- These are genuine bases, so independence and spanning are proved, not counted.
- The finite free complex P_n is a deformation retract of the Čech complex, with an explicit homotopy.

**5. Dualizing line (G4).** In Mathlib's actual Kähler differential modules, dy = −x⁻² dx. Under e₀ ↦ dx and e∞ ↦ −dy, the Čech complex of Ω¹ *is* the Čech complex of O(−2). Consequently H⁰(Ω¹) = 0, and H¹(Ω¹) ≃ R by a trace that equals the residue.

**6. Residue pairing and relative duality (G5, G6).**
- ⟨s,[η]⟩ = Res(fη dx). It is independent of the Čech representative, and it equals the T⁻¹ coefficient of the product in R[T;T⁻¹].
- In the monomial bases, ⟨xⁱ,[x^{−1−j}]⟩ = δ_ij, so the Gram matrix is the identity.
- Left and right nondegeneracy are proved, giving H¹(O(−n−2)⊗M) ≃ Hom_R(H⁰(O(n)),M) and the complementary H⁰ statement. Both are proved from the coefficient computations, not from a named duality theorem.

**7. Absolute duality (G7).** H¹(O(−n−2)⊗Dinv) ≃ Hom_ℤ(H⁰(O(n)),ℤ), obtained through the Round-1 `codifferentDualEquiv`. The same holds in the tensor form H¹(O(−n−2))⊗_R Dinv.

**8. Compact cohomology (G8–G10).** H^i_cmp(ℙ¹_R,O(n)) is defined as H^i_cmp(P_n), using the Round-1 cone. For R free over ℤ:
- H⁰_cmp = 0;
- H¹_cmp ≃ H⁰(O(n))_ℝ/H⁰(O(n));
- H²_cmp ≃ H¹(O(n))_ℝ/H¹(O(n)).

The cases n ≥ 0, n = −1 and n ≤ −2 follow, with no torsion contribution.

**9. Geometric duality (G11), `p1Cech_compact_duality`.** For R finite free over ℤ (e.g. 𝓞_K), ContChar(H^i_cmp(ℙ¹_R,O(n))) ≃ H^{2−i}_Čech(ℙ¹_R, O(−n−2)⊗Dinv) for i = 0, 1, 2. Explicit formulas show the pairing is the residue pairing in degrees 1 and 2.

**10. Naturality (G12).** Round-1 AC8 is natural for any commuting square of two-term complexes. It is instantiated for multiplication by xʲ from O(n) to O(n+k), which is proved to be a chain map.

**11. Regression tests (`Geometry/P1Tests.lean`, in the build).**
- O(0), O(1) (basis {1,x}), O(−1) and O(−2) behave as expected, and ⟨1,[x⁻¹]⟩ = +1.
- The 3×3 matrix for O(2) against O(−4) is `!![1,0,0;0,1,0;0,0,1]`.
- The compact cone for n = 0, 1, −1, −2, −4.
- The i ↔ 2−i duality for those n, over rings finite free over ℤ and over any 𝓞_K.
- ℤ[i]: the absolute pairing gives Re(a).
- Ω¹, and naturality under multiplication by x.

**12. Axiom audit.** All 66 new endpoints depend only on [propext, Classical.choice, Quot.sound]. `AXIOM_AUDIT.txt` is the exact build output (289 lines).

**13. What blocks actual sheaf cohomology and arithmetic surfaces.** Mathlib is missing:
1. O(n) as a sheaf of modules on Proj;
2. vanishing of higher cohomology of quasi-coherent sheaves on affine schemes;
3. a comparison between Čech (or Mayer–Vietoris) cohomology of the cover and `Sheaf.H`;
4. a sheaf of relative differentials Ω¹_{X/S};
5. for general curves over a Dedekind ring, cohomology and base change, and Grothendieck duality.

No general theorem was added in place of these. All results are registered in the Properties table.

# Summary of changes for run e16c38a0-62b5-4c1f-9ebd-d8e48bc4a0cf
AC1–AC8 are now proved in Lean for two-term complexes of free abelian groups (P₁ finitely generated). The headline duality is an isomorphism of groups; I did not put a topology on the character groups. The full technical report, in your sections 1–8, is in `ROUND1_REPORT.md`, and the complete axiom listing is in `AXIOM_AUDIT.txt`.

**1. Build status.** Full `lake build`: "Build completed successfully (8086 jobs)." A search of every `.lean` file for `sorry`, `admit`, `axiom` and `unsafe` finds no proof escapes; the only matches are the `#print axioms` lines in `RequestProject/Audit.lean` and one comment there. 3246 new Lean lines across 14 files.
- **Files created:**
  - 10 modules in `RequestProject/Arith/`: `Codifferent`, `RealChar`, `TwoTermCone`, `ReversedDual`, `ConeDuality`, `CodifferentDuality`, `TorsionDuality`, `MatrixDuality`, `ConeTopology`, `Tests`;
  - `RequestProject/Lattice/HonestEndpoints.lean` and `RequestProject/Audit.lean`;
  - `AXIOM_AUDIT.txt` and `ROUND1_REPORT.md`.
- **Files changed:** `Lattice/FreyModel.lean` and `Lattice/FiniteDuality.lean` (docstring only).

**2. Audit corrections.**
- **Frey:** the old `frey_exists_stable_test_tuple` is kept, with a docstring that now says what it actually proves (with `b = 0` the tuple is not pairwise distinct). The new `frey_exists_stable_test_tuple_pairwise` assumes 0<a and 0<b and proves the tuple `(0, a, -b, a-b+j)` is pairwise distinct for some j in [0,3]. Regression examples cover b=0 and a=3, b=5.
- **Aliases:** the five names you listed (`relative_drr_from_quadraticity`, `soule_canonical_from_soule_input`, `frey_genus_from_riemann_hurwitz`, `frey_stability_from_max_subline_input`, `quillen_nogo_from_anomaly_formula`) now exist; the old names are unchanged.
- **Audit module:** `Audit.lean` imports every module and runs 224 `#print axioms` checks. It covers all the areas you listed plus every new endpoint.

**3. Arithmetic-curve duality.**
- **AC1 `codifferentDualEquiv`:** an explicit linear equivalence Hom_R(M, Hom_S(R,S)) ≃ Hom_S(M,S) with your forward and backward maps. It uses no basis; naturality and compatibility with the R-action are proved.
- **AC2 `torus_character_equiv_dual`:** continuous characters of (ℝ⊗M)/M ≃ Hom(M,ℤ), for any abelian group M. Well-definedness, lifting to a real functional, the triviality criterion, injectivity and surjectivity are all proved.
- **AC3 `torus_character_equiv_codifferentDual`:** the same with M†; self-duality M ≃ M† is not assumed.
- **AC4 `torsion_character_equiv`:** an actual isomorphism Hom(T, ℝ/ℤ) ≃ coker d^∨, with the explicit pairing ψ(p)/n. The matrix form `matrix_torsion_character_equiv` upgrades the old result, which only compared orders.

**4. Compact cone cohomology.** The cone P₀ → P₁⊕P₀_ℝ → P₁_ℝ is defined directly, and its cohomology is computed from it.
- **AC5 `compactCone_h0`:** H⁰ = 0 when P₀ is torsion-free.
- **AC6 `compactCone_h1_exact`:** the canonical sequence 0 → A_ℝ/A → H¹ → T → 0, exact at every term, with no splitting chosen, for arbitrary abelian groups.
- **AC7 `compactCone_h2`:** H² ≃ F_ℝ/F, upgraded to a homeomorphism.
- **Topology:** H¹ and H² are compact Hausdorff (for finitely generated free terms), the torus embeds in H¹ as a closed subgroup, and all maps are continuous.

**5. Degree-reversing duality.**
- **Reversed complex:** the differential is r ↦ −(r∘d), with chain-adjointness proved. H⁰(R•) ≃ F† (`revH0_equiv_codifferentDual_free`), and 0 → T^∧ → H¹(R•) → A^∨ → 0 (`revH1_exact`).
- **Headline `compactCone_pontryagin_duality`:** ContChar(H^i_cmp) ≃ H^{2-i}(R•) for i = 0, 1, 2. The maps are the explicit `_h0/_h1/_h2` constructions from the chain-level pairing. The middle degree includes the torsion and is proved directly, not by counting.

**6. Sanity tests** (`Arith/Tests.lean`), all passing: zero complex; [ℤ→0]; [0→ℤ]; multiplication by n, where |H¹| = |H¹(R•)| = |n| and the pairing gives 1/n; the zero map; the rectangular map p↦(2p,0), which has both torsion and free cokernel; and number-ring checks (AC1 over ℤ[i], AC8 over 𝓞_K).

**7. Axiom audit.**
- `codifferentDualEquiv`, `codifferentDual_equiv_zDual` and `chain_adjoint` use [propext, Quot.sound].
- Every other new endpoint, including all AC2–AC8 results and both Frey theorems, uses [propext, Classical.choice, Quot.sound].
- Whole repository: 204 × [propext, Classical.choice, Quot.sound], 17 × [propext, Quot.sound], 2 × [propext]. No other axioms appear.

**8. Reduced generality and blockers.**
- **Groups, not topological groups:** AC8 is not a homeomorphism of dual groups, because Mathlib has no compact-open Pontryagin-duality setup for ℝ/ℤ-valued characters.
- **Built over ℤ:** the cone is built on the underlying abelian groups; the O_K structure enters only through AC1.
- **Extra hypotheses:** degree 1 needs P₁ finitely generated free, and degree 0 needs P₀ torsion-free. Finite projective 𝓞_K-modules satisfy both (`free_int_of_projective`).
- **Naturality:** naturality of AC8 in morphisms of complexes is not stated as a theorem.
- **Next stage, not started:** constructing RΓ(X, L) and the residue pairing.

# Summary of changes for run 3ce2bc51-0ad0-4c60-8b47-dfdc81a506aa
I compared every numbered result in `zhou_arithmetic_cohomology.tex` against the existing Lean files. Only one had no formalization at all, V.01. I formalized it, along with V.04 (which was only mentioned in a comment) and two parts earlier summaries had listed as missing: the field degree in Frey.06 and the finite torsion part of C.10. Everything is in three new files under `RequestProject/Lattice/`. The full `lake build` succeeds, a search finds no `sorry`, and `#print axioms` on the new main theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

**New results**
- **V.01, algebraic form** (`SmallGenerators.lean`, `small_generators`): multiplication by the generating sections of `L^k` shrinks norms by a factor `q ∈ (0,1)`. If that multiplication `M_n^N → M_{n+k}` is onto for `n ≥ N₀`, then every `M_n` with `n ≥ N₀` has a finite generating family whose norms are at most `C e^{-δn}`, where `δ = -log q / k > 0`. This is the manuscript's induction on `n`.
  - **Assumed, not proved:** that multiplication is onto (the manuscript gets this from F.05), the norm bound `‖s_i x‖ ≤ q‖x‖`, and that each `M_n` is finitely generated.
- **V.04, conditional form** (`SmallGenerators.lean`, `theta_serre`): suppose the lattices have polynomially bounded rank and are generated by vectors of norm at most `C e^{-δn}`. Then for every `κ < 2δ`, eventually `h¹_θ ≤ exp(-e^{κn})`. Given the Euler formula `h⁰_θ - h¹_θ = χ_θ`, also `0 ≤ h⁰_θ - χ_θ ≤ exp(-e^{κn})`. The proof combines the earlier V.02 and V.03.
- **Frey.06, field degree** (`FreyField.lean`, `frey_field_degree`): `[ℚ(i, √a, √b, √c) : ℚ] ≤ 16`. This is proved about actual fields, in any field containing ℚ, with no conditions on `a, b, c`. `frey_field_degree_complex` is the same statement for principal square roots in ℂ.
- **C.10, torsion part** (`FiniteDuality.lean`):
  - `card_characters`: a finite abelian group has exactly as many `ℝ/ℤ`-valued characters as elements.
  - `compact_discrete_torsion_duality`: when `ι` is given by a nonsingular integer matrix `A`, the finite part `coker A` of `H¹_cmp` is finite. Its character group has the same order as the torsion `coker Aᵀ` of `H¹(L^⋆)`, namely `|det A|`. This is an equality of orders, not a natural isomorphism.

All four are registered in the Properties table, point to their theorem lines in the manuscript, and are marked proved.

**Still not formalized:**
- the topological statements of C.10;
- the general projective-module and Dedekind-domain versions of C.01–C.03;
- the geometric inputs throughout (F.05, Soulé's estimates, the regular Frey model and similar), which remain hypotheses in the statements.

# Summary of changes for run 1f6d4a83-08ee-4a5d-b5c8-55e848ae0d4f
I formalized the remaining numbered results of `zhou_arithmetic_cohomology.tex` in new files under `RequestProject/Lattice/`. I followed the earlier approach: I proved the algebraic, numerical or conditional core of each result in Lean, and the foundational geometric inputs appear as explicit hypotheses in the statements. The full `lake build` succeeds with no `sorry`, and `#print axioms` on every main theorem shows only `propext`, `Classical.choice` and `Quot.sound`.

**Files and results:**
- `Determinant.lean`: R.01 `torsion_det_calibration`, R.02 `quillen_euler`, R.03 `deligne_anomaly`, P.04 `horizontal_probe`.
- `PositiveProbes.lean`: P.01 `vertical_slope`, P.02 `component_serre`, P.03 `nodal_h1_iso`, P.05 `curvature_response`, P.07 `sup_norm_envelope`, P.08 `recognition`, P.12 `effective_intersection`.
- `QuillenNoGo.lean`: P.06 `quillen_nogo`, using an explicit zonal Legendre model.
- `CrossPolytope.lean`: P.09 `cross_polytope_bound`. This one is proved in full, using Mathlib's volume of the complex ℓ¹ ball.
- `JetIndex.lean`: P.10 (algebraic part) `jet_length` and `jet_index_bound`.
- `TraceLattice.lean` and `NormalForm.lean`:
  - C.01 `trace_dual_functional`, C.02 `covol_degree`.
  - C.03 `projective_normal_form`, over a principal ideal domain.
  - C.04 `uct_H0`, `uct_H1` and `uct_torsion_card`.
  - Frey.05 `frey_boundary_index`: the cokernel has order `ab(a+b)`.
  - S.02 `discr_mul_codifferent`: `D_K·a ∈ 𝓞_K`.
- `CompactDuality.lean`: C.10 and C.01, `torusCharactersEquiv`: characters of `V/Λ` correspond to the dual lattice.
- `SouleBridge.lean`: S.02 `point_upper` and S.04 `soule_serre`.
- `FreyCurve.lean`: Frey.01 (smoothness, genus, orders at infinity, bicanonical independence), Frey.02 `divisor_kernel_basis`, Frey.03 `frey_stability`.
- `FreyModel.lean`: Frey.05 local charts and node units, Frey.06 `frey_field_cost`, Frey.07 `frey_scale_comparison` and its companions.

**Properties table:** every result above is registered, points to its theorem line in the manuscript, and is marked proved.

**Not formalized:**
- Frey.06: the field-degree statement `[K₀:ℚ] ≤ 16` is not proved about fields; only the numerical bound `2^r ≤ 16` is.
- C.10: the finite torsion duality and the topological aspects.
- C.01–C.03: the general projective-module and Dedekind-domain versions.
- The geometric inputs (arithmetic intersection formulas, Soulé's estimates, the regular Frey model and similar) remain hypotheses throughout, as noted in each property's comments.

# Summary of changes for run 702ba629-7e51-441c-a015-084ea0d8c50f
I formalized and proved more results from `zhou_arithmetic_cohomology.tex`. Everything is in new files under `RequestProject/Lattice/`. A full `lake build` succeeds, a search finds no `sorry`, and the checked theorems use only the standard axioms (propext, Classical.choice, Quot.sound). Each result is listed as proved in the Properties table.

**New results**
- **V.06 transference** (`Transference.lean`): `transference`, with helper results on the covering radius and bounds on successive minima.
- **V.08** (`Dictionary.lean`): `vanishing_generation_iff`, the equivalence between vanishing and generation.
- **V.09 / V.10** (`P1Regimes.lean`): the ℙ¹ theta H¹ regimes.
  - V.09: an asymptotic for a ≥ 0 (`p1ThetaH1_asymp`) and a lower bound for all a (`p1ThetaH1_ge`).
  - V.10: two statements about double-exponential growth.
- **D.22** (`FrobeniusPole.lean`): the Frobenius pole statement `frobDelta_pole`.
- **D.21** (`GraphCount.lean`): the graph boundary range, the edge count, and the first Betti number of a cycle (`cycle_b1`).
- **P.10, theta part** (`JetTheta.lean`): the jet theta bounds and their limits.
- **V.05** (`Counting.lean`): the lattice-point count sandwich and the asymptotic for the log of the count.
- **C.06 / C.08 / C.09** (`ConeAlgebra.lean`): cone comparison chain, chain adjoint, torus contraction.
- **Frey.04** (`Frey.lean`): the plane congruences, the residue lattice and its inverse, and the determinant and Smith normal form diag(1, 1, abc) of the Frey matrix.
- **R.04–R.06** (`DeligneRR.lean`): relative and absolute Deligne–Riemann–Roch degree identities.
- **S.01 / S.03** (`SouleCanonical.lean`): conditional versions of the canonical bounds and the minimum limit.
- **P.13, vertical part** (`VerticalHodge.lean`): vertical self-intersection is at most zero, with the case of equality.
- **D.20 core and P.11** (`NodeAlgebra.lean`): the kernel and image of the node cotangent map for a regular sequence, and the numerical component-degree estimate.
- **C.07, algebraic part** (`CompactCohomology.lean`): for the harmonic cone `A ⊕ B₀ → B₁ ⊕ F ⊕ A_∞ → F_∞`:
  - H⁰ = 0 and the composite of the two maps is zero;
  - H¹ ≅ (B₁/B₀) × (A_∞/A), in split form;
  - the image of the second map is F, so H² = F_∞/F.

**Limitations**
- **Inputs taken as hypotheses:** the algebraic, abstract and conditional versions assume the manuscript's inputs rather than proving them: F.02, F.03, F.06, Stokes, and the regular-sequence condition.
- **V.09:** the manuscript's formula is used as the definition of the quantity.
- **C.07:** only the algebraic part is proved, starting from the cone in its already-contracted form. The topological side (strictness, locally compact groups) is not formalized.
- **Not yet formalized:** C.01–C.04, C.10, P.01–P.09, P.12, S.02, S.04, Frey.01–.03 and .05–.07, R.01–R.03, and the algebraic-geometry part of P.10.