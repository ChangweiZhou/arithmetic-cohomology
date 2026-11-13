# External survey: Jacobians, period lattices and Riemann–Roch (2026-10-31)

This is research only. Nothing in `/home/user/falt` was changed except this file. The four
repositories were shallow-cloned into `/tmp/survey/<name>` and read. No external build script or
`lake` command was run, so **no claim below was re-checked with `#print axioms`**. Each status
comes from (a) our own comment-stripped scan for `sorry`/`admit`/`axiom` plus an import-closure
walk (scripts in `/tmp/surveyscripts/`), and (b) the repo's own audit files. Where these
disagree, or where we could not decide, this report says so.

| repo (HEAD) | Lean / Mathlib | licence | size (library) | real `sorry` / `axiom` outside the frozen spec copies |
|---|---|---|---|---|
| rkirov/jacobian-claude (`73212f7`, 2026-07-17) | v4.30.0 / `c5ea0035` (README says `8e3c989`; the manifest says `c5ea003`) | Apache-2.0 (Rado Kirov) | `Jacobians/`: 251 files, 72.4k lines | **0 / 0** |
| mrdouglasny/jacobian-challenge (`8ce1ec2`, 2026-06-16) | v4.30.0 / `c5ea0035` | Apache-2.0. Vendored Kirov code is Apache-2.0 and Wallace code is MIT (that directory is empty) | `Jacobians/`: 240 files, 89.8k lines. `vendor/`: 620 files, 237k lines | 3 in own code (`RiemannRochAnchor.lean`, optional) and 3 in the built Kirov port; **7 declared axioms** |
| vaca22/riemann-roch-function-fields (`dbca5be`, 2026-07-14) | v4.31.0 / `fabf563a` | Apache-2.0 (Guanghao Li) | `RiemannRoch/`: 35 files, 11.8k lines | **0 / 0** |
| tangentproofs/jacobian-variety (`887606d`, 2026-10-30) | v4.31.0-rc1 / `d568c8c0` | MIT (Michal J Wallace) | `Jacobian/`: 160 files, 44.4k lines (+ `Attic/` 7.9k) | 3 (all in `Periods/Hurewicz.lean`) / 0 |

Ours: Lean v4.28.0 with Mathlib `8f9d9cff` (v4.28.0, 2026-02-16). So all four repos are 2–3 Lean
minor releases ahead of us, about 3–5 months of Mathlib.

Raw `grep -w` line counts, as asked, include prose and docstrings. jacobian-challenge: sorry 170,
axiom 850, admit 10. jacobian-claude: 49 / 38 / 3. jacobian-variety: 116 / 59 / 0.
riemann-roch-function-fields: 0 / 0 / 0. The "real" column above strips comments and strings, and
does not count the verbatim `Challenge.lean` spec copies (24 or 11 `sorry` each, by design).

---

## 1. rkirov/jacobian-claude

**Purpose.** A complete answer to Buzzard's Jacobian challenge v0.4, built from Forster/Miranda
on Mathlib manifolds. It is AI-written, and the README says no mathematician has reviewed it.
The tree is sorry-free and axiom-free: our scan agrees. Every headline is reported as
`[propext, Classical.choice, Quot.sound]` (by `verify.sh`/comparator, which we did not re-run).
The files are not `module` files.

**Setting.** `X` with `[TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
[ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]`.

* `Jacobians.HolomorphicOneForms X := ContMDiffSection 𝓘(ℂ) (ℂ →L[ℂ] ℂ) ω (fun x => TangentSpace 𝓘(ℂ) x →L[ℂ] Bundle.Trivial X ℂ x)`
  and `genus X := Module.finrank ℂ (HolomorphicOneForms X)` (`Jacobians/Forms/Genus.lean`).
  Finite-dimensionality is proved by a Montel argument (`Jacobians/Forms/Montel.lean`).
* `Divisor X = X →₀ ℤ`, `MeromorphicFunction X`, `MeromorphicFunction.div`, and
  `lDim D` (= dim L(D) modulo germ-zero) (`Jacobians/Meromorphic/*.lean`).

**Main results, mapped to items 1–6. All are fully proved.**

| item | Lean name | file | status |
|---|---|---|---|
| 1 | `genus`, `HolomorphicOneForms`, finite-dimensionality | `Jacobians/Forms/Genus.lean`, `Forms/Montel.lean` | proved |
| 2 | `Jacobians.truePeriodLattice X` (ℤ-span of the periods of closed smooth loops); `instance : DiscreteTopology (truePeriodLattice X)`, `instance : IsZLattice ℝ (truePeriodLattice X)`, `exists_periodLattice_realBasis` (rank 2g via Mathlib `ZLattice`) | `Jacobians/JacobianConstruction/PeriodLattice.lean:573`, `Jacobians/PeriodLattice/PeriodLatticeBasis.lean` | proved |
| 2 | `JacobianTorus X = ℂ^g ⧸ Λ` with compact, T2, `ChartedSpace`, `IsManifold`, `LieAddGroup`; `ofCurve`, `ofCurve_contMDiff` | `Jacobians.lean` | proved |
| 2 | intersection form, symplectic basis, markings | — | **absent** |
| 3 | Abel converse engine: `exists_meromorphic_of_oneChain` (a 1-chain with zero periods bounds a principal divisor), for **every** chain | `Jacobians/Abel/AbelEngineMeromorphic.lean:70` | proved |
| 3 | `abelJacobi_twoPoint_ne_zero`, hence `ofCurve_inj` | `Jacobians/Abel/AbelFinal.lean:44` | proved |
| 3 | `abelJacobi` on degree-0 divisors (`Jacobians/Meromorphic/Abel.lean:522`). The direction "principal ⇒ AJ = 0", Jacobi inversion, θ, Θ, Riemann vanishing | — | **absent** |
| 4 | **Riemann–Roch** `Jacobians.exists_riemannRoch_divisor : ∃ K, ∀ D, l(D) − l(K−D) = deg D + 1 − g` (= `LaurentTail.exists_riemannRoch_divisor_unconditional`) | `Jacobians/RiemannRoch.lean:32`, `Jacobians/TailDuality/RiemannRochUnconditional.lean:60` | proved |
| 4 | Serre duality for the Mittag-Leffler `H¹`: `h1TailDim_eq_lDim_pairCanonical_sub` (h¹(D) = l(K−D)), `h1TailDim_zero_eq_genus_unconditional` | `Jacobians/TailDuality/PairDualitySurjective.lean:503`, `RiemannRochUnconditional.lean` | proved |
| 4 | Čech `H¹` with finiteness; `FiniteCover.h1Dim_zero_eq_genus` (Čech h¹(O) = g); Čech ↔ Dolbeault comparison | `Jacobians/H1Genus/CechH1Genus.lean:119`, `Jacobians/DolbeaultComparison/` | proved (analytic only, no GAGA) |
| 4 | residue theorem; planar Stokes / Green on rectangles | `Jacobians/ResidueTheorem/ResidueTheoremStokes.lean`, `Jacobians/PlanarStokes/` | proved |
| 5, 6 | — | — | **absent** |

**Cost of integrating it.**
* The import closure of the RR headline is 182 files and 53k lines. The closures of the
  period-lattice basis and the Abel engine are about 200 files and 62–65k lines.
* Mathlib gap: the closure imports `…VectorBundle.ContMDiffSection`, which is
  `VectorBundle/SmoothSection.lean` in our pin, so this is a rename. It also imports
  `Analysis/Normed/Operator/Compact/{Basic,FiniteDimension,FredholmAlternative}`, which our pin
  lacks. Those three upstream files total about 730 lines. We already keep a `.txt` backport of
  the Fredholm alternative under `RequestProject/Archimedean/Imported/EllipticPDE/upstream/`.
* There are 40 uses of `set_option backward.isDefEq.respectTransparency false`. That option does
  not exist in Lean 4.28 and has to be deleted. It restores the *old* behaviour, so removing it on
  4.28 should be harmless.
* The files are not `module` files, and our `module` files cannot import them. A port therefore
  also means converting each file to the module system, which is mechanical but touches every file.
* Realistic cost: a 55–65k-line forward-to-backward port. That is mechanical in kind but large,
  and its breakage rate is unknown until a pilot runs. A cheap bridge is not possible.

## 2. mrdouglasny/jacobian-challenge

**Purpose.** A second answer to Buzzard's challenge, with an Albanese universal property, ℙ¹,
elliptic and hyperelliptic witnesses, and an Abel/Serre/RR tower. It is built on a large vendored
forward port of an **older** Kirov snapshot (`vendor/kirov-dolbeault-port`, 330 files, 128k lines,
a local Lake package). That snapshot still has `sorry` in `abelJacobi_twoPoint_ne_zero`,
`exists_cutSurface` and `genus_zero_of_nonempty_homeo_sphere`. All three are proved in rkirov's
current tree. The repo is AI-written and unreviewed (README: "a machine-checked *reduction*").

**Axioms (7 active, from our scan).** `intersectionForm`, `AX_IntersectionForm_alternating`,
`AX_IntersectionForm_perfect` (`Jacobians/Axioms/IntersectionForm.lean`); `AX_PeriodCycleBasis`
(`Axioms/PeriodCycleBasis.lean`); `AX_torus_uniformization`; `AX_PluckerFormula`;
`AX_PlaneCurveAffine_connected`. The repo's `docs/axiom-report.txt` shows the 24 headlines as
standard-3. It does **not** list Abel, RR, Serre or `AX_H1FreeRank2g`.

| item | Lean name | file | status |
|---|---|---|---|
| 2 | `H1 X x₀ := Additive (Abelianization (FundamentalGroup X x₀))` | `Jacobians/RiemannSurface/Homology.lean:41` | def |
| 2 | **T-GEN** `Jacobians.RiemannSurface.analyticLoopsGenerateH1 : AnalyticLoopsGenerateH1 x₀` (piecewise-analytic loops ℤ-span `H1`), via PL-in-charts approximation | `Jacobians/RiemannSurface/ChartFlatHomotopyWallProof.lean:324` | proved. Closure: 59 files, 20.5k lines, **no Kirov dependency** |
| 2 | `AX_H1FreeRank2g : Nonempty (Basis (Fin (2*genus X)) ℤ (H1 X x₀))` | `Jacobians/Axioms/H1FreeRank2g.lean:41` | **depends on `AX_PeriodCycleBasis`** |
| 2 | `periodCycleBasis_of_tgen`, which reduces `AX_PeriodCycleBasis` to the rank bound plus the bilinear relations R1/R2 as hypotheses | `Jacobians/RiemannSurface/PeriodCycleBasisOfTGen.lean:155` | conditional |
| 2 (L2/L3) | intersection form on `H1`, alternating, perfect | `Axioms/IntersectionForm.lean` | **axioms**. They give useful statement shapes only. |
| 2 | `exists_symplectic_basis`: symplectic basis over a **field** | `Jacobians/Layer3/SymplecticBasis.lean:270` | proved. Weaker than our ℤ-version `exists_symplecticFamily` (`Theta/Surface/MarkingExistenceFrobenius.lean`) |
| 2 | Riemann bilinear algebra: `tau_symmetric_of_rbr1`, `tau_posDef_of_rbr2`, `riemannBilinear_isZLattice` (matrix algebra) | `Jacobians/Layer3/RiemannBilinear.lean` | proved (pure algebra) |
| 3 | `RiemannTheta`, `thetaSummand`, `SiegelUpperHalfSpace` | `Jacobians/AbelianVariety/Theta.lean`, `Siegel.lean` | **definition only**. Summability, analyticity and quasi-periodicity are TODO comments. Ours (T1/T2) is far ahead. |
| 3 | **Abel's theorem** `Jacobians.Axioms.AX_AbelTheorem : (abelJacobiDiv X).ker ⊓ (Divisor.deg X).ker = PrincipalDivisors X` | `Jacobians/Axioms/AbelTheorem.lean:145` | a theorem. The ⊆ direction also has `Bridge.abel_subset_basis_free (hgen : AnalyticLoopsGenerateH1 …)`, which with T-GEN proved needs no axiom. For the ⊇ direction (`AX_AbelSupset`, Liouville/pencil route), its own docstrings (`AbelSupsetPencil.lean:44`, `AbelTheorem.lean`) say "standard-3 + `AX_PeriodCycleBasis`". **Not verified by us; treat as possibly axiom-dependent.** Closure: 409 files, 160k lines, 305 of them from the Kirov port. |
| 4 | `AX_RiemannRoch`, `AX_SerreDuality` (`H1 (O(D)) ≃ₗ Dual (H0 (O(K−D)))`) | `Jacobians/Axioms/RiemannRoch.lean:57`, `SerreDuality.lean:52` | theorems, through the Kirov port (closure 327 files, 120k lines) |
| 4 | adelic anchors `riemannRoch_anchor`, `adeleH1_finiteDim`, `serre_anchor` | `Jacobians/RiemannSurface/Cohomology/RiemannRochAnchor.lean` | **sorry** (optional side construction) |
| — | Albanese: `ofCurve_isJacobian`, `isJacobian_unique` | `Jacobians/UniversalProperty.lean:901,947` | proved (per README) |
| 5, 6 | — | — | **absent** |

**Cost of integrating it.** The Mathlib and Lean gaps are as for jacobian-claude, and the files are
not `module` files. The interesting pieces sit on a 120–160k-line closure through an outdated port,
so **do not vendor the repo**. The one self-contained piece is T-GEN: 20.5k lines, no Kirov code,
and only the `ContMDiffSection` rename missing from our Mathlib.

## 3. vaca22/riemann-roch-function-fields

**Purpose.** Riemann–Roch for algebraic function fields of one variable (Stichtenoth), with an
intrinsic, place-indexed public API. **Sorry-free and axiom-free** (our scan agrees). It uses the
`module` system with `public import` and `@[expose] public section`, like our tree. Its `AxiomCheck.lean`
lists the audited headlines.

**Hypotheses.** `[Field k] [Field K] [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]`, the
scalar towers, `[FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] [IsFullConstantField k K]`.

| item | Lean name | file | status |
|---|---|---|---|
| 4 | `FunctionField.riemann_roch {W} (hW : IsCanonical k K W) (D) : ℓ(D) = deg D + 1 − g + ℓ(W − D)` | `RiemannRoch/CoordinateFree/RiemannRoch.lean:284` | proved |
| 4 | `FunctionField.duality : ℓ(W − D) = indexOfSpecialty D`; `exists_isCanonical`; `riemann_ineq`; `clifford`; `ell_canonical` (ℓ(W) = g); `deg_canonical` (2g − 2); `ell_eq_of_deg_ge` (nonspecial in large degree); `exists_nonspecial_divisor` | same file, lines 263–342 | proved |
| 4 | `genus` (sup of defects), `RRspace`, `ell`, `indexOfSpecialty`, `finrank_adele_quotient` (i(D) = dim A/(A(D)+K)), `WeilDifferential`, `WeilDifferential.finrank_weilDifferential_eq_one`, `AdeleSpace` | `CoordinateFree/*.lean`, `WeilDifferential/Basic.lean`, `AdeleSpace/` | proved |
| 4 | chart-level kernel `FunctionField.Chart.riemann_roch` | `RiemannRochTheorem/Basic.lean` | proved |
| 1/5 | `FunctionField.Place` ≃ two-chart model (`chartToPlace`, via Ostrowski) | `Place.lean`, `PlaceEquiv.lean` | proved |
| 5 | elliptic curves: `WeierstrassCurve.Affine.genus_eq_one`, `picTorsor_compat_groupLaw` | `EllipticCurve/` | proved (genus 1 only) |
| 2, 3, 6 | — | — | absent (purely algebraic) |

**Cost of integrating it.**
* The chart-level RR has a closure of 16 files and 6.8k lines. The coordinate-free API has 23
  files and 9.1k lines.
* Mathlib gap: our pin lacks `RingTheory/Adjoin/Polynomial/Bivariate` (77 lines upstream),
  `Valuation/Discrete/IsDiscreteValuationRing` (166), `Valuation/Discrete/RankOne` (111) and
  `Valuation/IsTrivialOn` (87), which the chart core needs. The coordinate-free layer also needs
  `NumberTheory/RatFunc/Ostrowski` (283) and `RamificationInertia/Valuation` (117). The elliptic
  part needs `Unramified/Dedekind` (53). That is about 900 lines to backport, plus whatever those
  files import in turn (not checked).
* No `respectTransparency` options are used.
* This is the cheapest and cleanest vendoring candidate of the four. The hard part is the bridge
  to our objects (see section 6).

## 4. tangentproofs/jacobian-variety

**Purpose.** A third answer to Buzzard's challenge, with a blueprint. The period lattice is built
directly from **chart chains of straight segments**, and the Hodge decomposition of (0,1)-forms is
done from scratch. It is AI-written. There is an internal Claude honesty audit at
`learn/JACOBIAN_CLAUDE_AUDIT.md` (verdict "PASS WITH CAVEATS"). That audit warns that some compiled
declarations with famous names are vacuous: `periodPairing` is the zero map, and
`riemann_bilinear_identity`, `serre_duality_h1_eq_ℓKD` and `riemannRoch_formula_general` are
trivialities. **Do not cite those.**

**Sorries.** There are three, all in `Jacobian/Periods/Hurewicz.lean`:
`polygon4g_quotient_path_finite_lift_subdivision`,
`polygon4g_partial_side_arc_homologous_to_edge_chain` and
`edgeChain_sum_singular_boundary_scalar_coefficient_zero`. `Jacobian/Solution.lean` does
transitively import `Hurewicz.lean`. The repo's audit says no public theorem consumes them. We did
not verify that. The period-lattice closure (`GenuinePeriodLatticeDiscrete`) does **not** import
`Hurewicz.lean`, so it is sorry-free by import alone. `Attic/` holds retired, sorried "false gap" files.

**Setting.** `[ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) (⊤ : WithTop ℕ∞) X]`, where
⊤ = ω. `HolomorphicOneForm ℂ X := Cₛ^⊤⟮…; CotangentModelFiber, CotangentSpace ℂ X⟯` uses its own
cotangent bundle (`HolomorphicForms/Defs.lean:23`, `CotangentBundle.lean`), and
`analyticGenus ℂ X := finrank ℂ (HolomorphicOneForm ℂ X)` (`HolomorphicForms/FiniteDimensional.lean:27`).

| item | Lean name | file | status |
|---|---|---|---|
| 1 | finite-dimensionality of forms (Montel–Riesz): `compactRiemannSurface_finiteDimensionalHolomorphicOneForms_frontier` | `HolomorphicForms/CompactRiemannSurface.lean:795` | proved |
| 1 | `ChartSegment`, `IsChain`, `chainIntegral`, `chartForm_segment_eq_sub` (local exactness), `exists_chain` | `Periods/ChartChain.lean` | proved |
| 1 | **`JacobianChallenge.Surface.hodge_decomp`**: every smooth (0,1)-family θ is `∂̄u + conj(ν)` with ν holomorphic, on any compact connected RS | `Surface/Hodge8.lean:207` (built on `Hodge*.lean`, `L2.lean`, `Atlas.lean`) | proved |
| 2 | `genuinePeriodSubgroup X` (periods of closed segment chains), `periodLattice_span` (spans ℂ^g over ℝ, by the maximum principle), `periodLattice_discrete`, `instance genuinePeriodSubmodule_isZLattice`, `exists_compact_genuinePeriodFundamentalDomain` | `Periods/GenuinePeriodLattice.lean:85,110`, `Periods/GenuinePeriodLatticeDiscrete.lean` | proved. Closure: 71 files, 21.1k lines |
| 2 (**L2**) | **`JacobianChallenge.Surface.Bf_mem`** (integrality): for `x y ∈ Λ`, `Bf A x y = Im ⟨y, ν_x⟩ ∈ π ℤ`, where `ν_x = gramE⁻¹(π x)` is the L²-dual form (`gram A ν η = ∫ conj(ν) η`). Also `eq_zero_of_Bf` (non-degeneracy) and `periodLattice_discrete'`. The proof goes through `hodge_decomp` and a nowhere-vanishing `Fs·e^{−u}` (`closed_chain_data`) and **avoids Poincaré-dual forms** | `Surface/PeriodDiscrete.lean:502–700` | proved |
| 2 | intersection number, unimodularity, H₁ ≅ Λ, symplectic basis, markings | — | **absent**. `HodgeDeRhamRank.lean` is an empty plan file. |
| 3 | Abel two-point separation `eq_of_periodVector_sub_mem` | `Surface/Abel.lean:297` | proved |
| 3 | full Abel, Jacobi inversion, θ | — | absent |
| 4 | RR only in genus 0 (`genusZero_riemannRoch_difference_eq_two`, …) | `HolomorphicForms/RiemannRoch.lean` | proved (g = 0 only) |
| 5, 6 | — | — | absent |

**Cost of integrating it.** The only Mathlib file it imports that our pin lacks is
`ContMDiffSection`, which our pin has under the name `SmoothSection`. It is a v4.31.0-rc1 to v4.28
backport, so expect API drift in manifolds and measure theory. There are 17 uses of
`respectTransparency` to delete, and the files are not `module` files. The 21k-line period package
is the most relevant code anywhere for our L1 and L2.

---

## 5. Comparison with our interface

Ours: `FiniteHolAtlas M` (`RequestProject/Jorgenson/Surface/HolAtlasCore.lean`, frozen) and
`holForms S` (junk-free chart-coefficient families, `Theta/Core/Sections.lean:177`),
`genus S = finrank ℂ (holForms S)`. Chains are Jorgenson's `ChartChain S n` (C¹ curves in
`S.chart i` targets). `loopPeriods S : AddSubgroup (holForms S →ₗ[ℂ] ℂ)` is basis-free
(`Theta/Surface/MarkingExistenceLoops.lean:92`). `formInner P` is a partition-of-unity area pairing.
On X_σ, `complexFibreAnalyticGenus` (`Archimedean/ComplexFibreArakelovAreaDensity.lean:55`) is
equated to `genus` by `complexFibreAnalyticGenus_eq_theta_genus`.

Bridges, with rough estimates:

* **B0, manifold structure: already built.** `atlasChartedSpace S` and
  `atlasIsManifold : IsManifold 𝓘(ℂ, ℂ) ω M` (`Theta/Surface/ChartedSpace.lean`) put `M` into
  exactly the setting of all three Jacobian repos. They also need `[T2Space] [CompactSpace]
  [ConnectedSpace]` as typeclasses, which `FiniteHolAtlas` leaves to `M`. One point to watch:
  `chartAt p = S.chart (atlasChartIdx S p)` by choice, so some `S.chart i` may never be a `chartAt`.
  Their `chartAt`-based constructions (`ChartSegment.p`, `DiscAtlas.p`) only use charts of the form
  `chartAt p`. The bridge must use `atlas` membership, or every chart must be shown to be compatible.
* **B1, forms: 1–3k lines per target, not built.** `holForms S ≃ₗ[ℂ] HolomorphicOneForm ℂ M`
  (jacobian-variety, cotangent `ContMDiffSection`), or `≃ₗ HolomorphicOneForms M` (jacobian-claude,
  Hom-bundle section). They are different Mathlib bundle encodings, so each needs its own bridge.
  A trivialisation at each chart turns a section into chart coefficients; the converse glues them.
  jacobian-variety already has the forward half: `chartForm`, `chartForm_contDiffOn`,
  `chartCoeff`. This gives `genus S = analyticGenus ℂ M` (or `= genus M`).
* **B2, lattice: 1–2k lines.** `loopPeriods S` against `genuinePeriodSubgroup M`, transported
  through B1 and a basis. The ⊇ direction holds because straight segments in `chartAt` balls are
  `ChartChain` pieces. For ⊆, subdivide each C¹ chart curve into pieces inside balls and use local
  primitives (`chartForm_segment_eq_sub`). For jacobian-claude the target is instead smooth closed
  loops on `M` (`truePeriodLattice`), with a similar subdivision argument.
* **B3, pairing: 1–2k lines.** Our `formInner P f g = Σᵢ ∫ ρᵢ fᵢ conj gᵢ` against their
  `gram A ν η = Σ_pieces ∫ conj(ν) η`. Both integrate the same (1,1)-density, one by a partition of
  unity and the other by measurable pieces, so the bridge is "two ways of integrating a density
  agree". Their conjugation is on the other slot: `gram ν η = formInner η ν = conj (formInner ν η)`
  (as densities), which changes the sign of Im. With that normalisation, `Bf x y = Im ⟨y, ν_x⟩` corresponds to our
  `E = 2·Im H*` up to a factor ±2/π.
* **B4, divisors versus line cocycles: 3–8k lines.** This is needed if we want T9 in our
  `LineCocycle` form from jacobian-claude's divisor RR. It needs `LineCocycle.ofDivisor`,
  `sections(ofDivisor D) ≃ L(D)`, `canonicalCocycle ≅ O(K)`, and "every line cocycle is some
  `O(D)`". The last one needs a meromorphic section, which jacobian-claude provides
  (`exists_nonconstant_meromorphic`).
* **B5, scheme versus function field: 10–30k lines, research-scale.** Our Serre Prop is about
  `HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ ·)`, i.e. scheme sheaf cohomology on X_σ.
  To use riemann-roch-function-fields we would need: the function field of X_σ as a
  `FunctionField ℂ K` with a separating `RatFunc ℂ`-algebra structure and `IsFullConstantField`;
  places ↔ closed points; `H⁰(O(D)) ≅ L(D)`; `H¹(O) ≅ A/(A(0)+K)` (adelic Čech); and
  `H⁰(ω) ≅` Weil differentials (residues).

## 6. Our open rows: what each external result would replace

| row | best external input | what it replaces | what remains |
|---|---|---|---|
| **L1** (bonus; Λ a full lattice of rank 2g). Our plan says the abstract-atlas case is circular. | jacobian-variety `genuinePeriodSubmodule_isZLattice` + `periodLattice_span` + `periodLattice_discrete` (sorry-free, non-circular, any compact connected RS). Alternative: jacobian-claude `IsZLattice ℝ (truePeriodLattice X)`. | L1 on the **abstract** atlas as well, through B1 + B2. That removes the "X_σ only" restriction and the π₁ → chart-loop bridge. | B1, B2 |
| **L2** (E ℤ-valued on Λ and equal to the intersection number) | jacobian-variety `Bf_mem`: Im⟨y, ν_x⟩ ∈ πℤ on Λ × Λ, plus `eq_zero_of_Bf` | the **integrality half** of L2, through B1–B3. It is a different proof (Hodge + log of a nowhere-zero function) and needs no Poincaré-dual forms and no crossing resolution. | "E = intersection number" and "Λ is generated by embedded loops". For L4/L5, integrality plus L3 is enough. The embedded-loop part moves to L6. |
| **L3** (unimodularity) | nothing proved anywhere. jacobian-challenge has it only as the axiom `AX_IntersectionForm_perfect` (on π₁^ab) | — | fully open. The 2→1 Sard / compact 1-manifold route stays. Rank equality H₁ ≅ Λ (KER-0) is also unproved there (`AX_H1FreeRank2g` uses an axiom). |
| L4 | ours (`exists_symplecticFamily`, over ℤ) is already stronger than jacobian-challenge's field version | — | done |
| T5 (abstract), D1–D2 | jacobian-variety `hodge_decomp` (sorry-free on any compact RS) | could replace vendoring Jorgenson's AtlasPort Dolbeault ports for D1/D2 on the abstract atlas, through B1 | D3, D4 (research-scale), D5. Worth checking, not claimed: with L1 in hand, rank Λ = 2g plus (γ) may give a shorter road to `card κ ≤ genus` if the 2|κ| marking periods can be shown ℤ-independent. |
| T6 / markings | none | — | open |
| T7 | already done in our tree | — | — |
| **T8** (Abel, Picard form; Jacobi inversion) | jacobian-claude `exists_meromorphic_of_oneChain` (sorry-free: zero-period chain ⇒ principal). jacobian-challenge `abel_subset_basis_free` + T-GEN (⊆ direction, axiom-free by its own account) and `AX_AbelSupset` (⊇, possibly `AX_PeriodCycleBasis`-dependent, inside a 160k-line closure) | the "AJ(D) = 0 ⇒ D principal" half, if we port the jacobian-claude engine and B1/B4 | the "principal ⇒ AJ = 0" half (trace or residue argument; the clean version is only in jacobian-challenge), and **Jacobi inversion**, which is absent everywhere |
| **T9 / analytic RR** | jacobian-claude `Jacobians.exists_riemannRoch_divisor` (sorry-free, every genus, Mathlib-manifold setting) | analytic RR, through B0 + B1 + B4. Port cost: a 53k-line closure. | compare with our own MDol route (4–12k lines, medium risk). Only port if a pilot shows that backporting is cheap. |
| **T10** (Θ = W_{g−1} + κ, spin form) | none. jacobian-challenge's θ is a bare definition. | — | fully open |
| **Serre-duality Prop** `ArakelovAlgebraicSerreDualityRank` (`rr/FaltingsArakelovAdmissibleOmegaGaga.lean:169`) | riemann-roch-function-fields `duality`, `finrank_adele_quotient`, `ell_canonical` (the algebraic content, adelic form) | nothing directly. The Prop is scheme-cohomological. jacobian-claude's Čech/tail results are analytic, and we already have the analytic side (`arakelovDolbeaultH1_finrank_eq_genus`). | B5 (10–30k). Treat it as the only external route to the *algebraic* statement, not a cheap win. |
| **H05–H07, H12** (Pic^{g−1}, theta height, Néron–Tate, MW torsion) | none in any repo. riemann-roch-function-fields' elliptic `picTorsor_compat_groupLaw` is genus 1 only. | — | fully open |
| Item 6 (Arakelov, Green functions, Bergman kernel) | none | — | ours is already further along (`M5ArakelovGreen`, `ComplexFibreGreen*`) |
| Bonus, FRR roadmap R08/Z15 (RR, nonspeciality for deg ≥ 2g−1, Clifford on X_K) | riemann-roch-function-fields `riemann_roch`, `ell_eq_of_deg_ge`, `clifford`, `exists_nonspecial_divisor`. These hold over any base field: char 0 is separable, and `IsFullConstantField` holds when the generic fibre is geometrically integral. | Z15's "Clifford (absent; new)", **if** Z15 can be phrased with places of K(X_K) | a points-to-places dictionary for X_K (a lighter version of B5: degrees and L(D) only, no H¹) |

## 7. Recommendation, in priority order

1. **jacobian-variety period package. Highest value per line.** Take `Periods/ChartChain`,
   `GenuinePeriodLattice*`, `Surface/{Atlas,L2,Hodge*,Pairing,PeriodDiscrete}` and
   `HolomorphicForms/{Defs,CotangentBundle,FiniteDimensional,CompactRiemannSurface}`: about 21k
   lines, MIT, sorry-free by closure. Then build B1 (forms), B2 (lattices) and B3 (pairings).
   This gives **L1 on the abstract atlas**, **the integrality half of L2**, and a Hodge
   decomposition usable for **T5 D1–D2**.
   * Start with a pilot: backport `Periods/ChartChain.lean` and its imports to Mathlib v4.28 as a
     `module` subtree, and measure the breakage.
   * If the backport is costly, re-prove `Bf_mem` with our own `formInner`/`ChartChain` and our
     built Dolbeault theory instead. The proof is short at the top level (`closed_chain_data`,
     `Bf_mem`, `eq_zero_of_Bf`, about 300 lines) once the Hodge decomposition is available.
     Either way, L3 (unimodularity) and L6 (embedded loops) stay ours.
2. **jacobian-claude, for T9 and half of T8. Only after a pilot.** It is sorry-free and axiom-free,
   and its definitions are the most standard of the three Jacobian repos. But the RR and Abel
   closures are 53–62k lines across a two-release Mathlib gap, plus a module-system conversion and
   B4. Run a pilot on `Forms/` + `Meromorphic/` (about 6k lines) first. If breakage is low,
   port the RR tower to close T9 and the `exists_meromorphic_of_oneChain` engine for T8 (⇐). If it
   is not, keep our MDol route for T9, and use jacobian-claude's Laurent-tail argument
   (Miranda Ch. VI) as a blueprint.
3. **riemann-roch-function-fields. Cheapest to vendor, indirect payoff.** It is Apache-2.0, already
   uses the module system, and needs about 900 lines of Mathlib backports. Vendor it when the
   algebraic lane commits to B5 (Serre Prop) or to the places dictionary for Z15/R08. On its own it
   closes none of our rows.
4. **jacobian-challenge. Mine it, do not vendor it.** Use (a) T-GEN
   (`analyticLoopsGenerateH1`, 20k lines, no Kirov code) if we ever need "π₁ classes are
   represented by chart loops" on X_σ (the old L1 π₁ bridge, or (γ) for markings); (b) the
   statement shapes of `intersectionForm` / `AX_IntersectionForm_perfect` as a cross-check for L3;
   (c) the Liouville/pencil proof of Abel ⊇ (`AbelSupset*.lean`) as a blueprint for T8 (⇒). Its RR,
   Serre and Abel results rest on a 120–160k-line closure through an outdated Kirov port, and its
   H₁-rank and bilinear results rest on `AX_PeriodCycleBasis`.

**What no repo helps with:** L3 (unimodularity, i.e. Poincaré duality over ℤ), T6/L6 (markings by
embedded loops), Jacobi inversion, T10 (Riemann vanishing), Pic^{g−1}/H05–H07, Néron–Tate and
H12/Mordell–Weil, and anything Arakelov, Green or Bergman. On theta (T1/T2), Frobenius over ℤ (L4)
and Green functions, our tree is already ahead of all four repos.

**Caveats.**
* All three Jacobian repos are AI-written and declare themselves unreviewed by mathematicians.
* The axiom status of jacobian-challenge's Abel ⊇, and of jacobian-variety's `Solution` with
  respect to `Hurewicz.lean`, rests on the repos' own claims. Run `#print axioms` on any declaration
  before depending on it.
* The size estimates for B1–B5 are rough.
