# S6: status after AMP1/AMP2, the sharpened remaining gap, and a re-plan

Branch `claude/dazzling-hypatia-rr4nof`. Everything marked **proved** compiles against the pinned
Lean 4.28.0 / pinned Mathlib and uses only `propext`, `Classical.choice`, `Quot.sound`
(`RequestProject/SerreLambda/S6AmplitudeClosureAudit.lean` lists the 28 audited endpoints). No
whole-repository build and no GitHub CI run is claimed. Statements marked **analysis** are
hand-derived and not machine checked.

## 1. What is proved now

| Gate | Result | File |
|---|---|---|
| AMP1 | `arithmetic_HR_subsingleton`: `H^q(X, L) = 0` for `q ≥ 2` for every `ProjectiveFlatRelativeCurve` and every `LocallyRankOne L`, no extra hypothesis | `ArithmeticAmplitude`, `FibrePrincipalCover`, `CechPowerKilling` |
| AMP2 | the alternating two-term truncation `C⁰ → Z¹` of the full atlas Čech complex has `ker`/`coker` canonically `H⁰`/`H¹`; the full complex has no homology above degree one; finite projective models exist; any such model is joined to any S4 `OKGeomModel` by a `TwoTermHom` quasi-isomorphism | `ArithmeticModelComparison` |
| Formality | over a Dedekind domain, prescribed isomorphisms on `H⁰`, `H¹` are induced by an actual chain map from a finite projective two-term complex | `DRR/Formality` |
| S6B contract | `modelLambdaClass_eq_of_duality_data`: two ordinary module isomorphisms `Hom(H¹(X,L),𝓞_K) ≃ H⁰(X,L')` and `H¹(reversed dual of M) ≃ H¹(X,L')` give `[λ(L')] = [λ(L)]` in `Pic(𝓞_K)` | `DualityInterface` |

AMP1 did not need the roadmap's lemmas C and B or the residue-fibre Čech isomorphism. The proof is
Zariski-local on the base and stays on the total space (see `S6_AMP1_CLOSURE_2026-10-03.md`).

## 2. The sharpened remaining gap

By the formality lemma, **the entire chain-level content of the derived Serre map is automatic over a
Dedekind base**: the only geometric theorem still missing for the *class-level* SERRE-λ is the
existence of the two module isomorphisms of the contract above (call it GD1). In the language of
`docs/DRR_PROOF_ARCHITECTURE.md` §2.5 these are

* `H⁰(X, ω⊗L⁻¹) ≃ Hom_{𝓞_K}(H¹(X,L), 𝓞_K)` (top degree, no Ext term), and
* `H¹(X, ω⊗L⁻¹) ≃ coker(P⁰* ← P¹*)`, an extension of `Hom(H⁰(X,L), 𝓞_K)` by `Ext¹(H¹(X,L), 𝓞_K)`.

**Canonical versus class level (analysis).** The class-level theorem needs only *abstract* module
isomorphisms. The canonical determinant-line isomorphism of the constitution (lattices in canonical
`K`-lines) needs more: the canonical `K`-linear duality of the generic fibre must map the lattice
`λ(L)` onto `λ(ω⊗L⁻¹)`, i.e. the cup-product/trace pairing must be perfect *integrally*, and the isomorphisms
must be its extensions to `𝓞_K`. Abstract isomorphisms determine the lattice identification only up to
`det` of automorphisms of `H^i_K`, so they do not give the canonical statement. The determinant functor
depends on the isomorphisms only through their effect on cohomology; I expect, but have not proved, that
the unipotent `Ext¹(H¹, H⁰)` ambiguity of a chain-level quasi-isomorphism and automorphisms of torsion modules
act trivially on determinants (Knudsen–Mumford functoriality). That belongs to the canonical determinant-line
construction (S6C), which is not started.

## 3. What GD1 needs: the architecture and where the cost is

Chosen-embedding architecture (the roadmap's S6B, as refined by the observations below): resolve
`i_*L` on `P = P^N_R` by the S3B finite twist resolution, apply the S5A duality termwise, identify the
dual complex with the Ext sheaf, and take hypercohomology.

* **Tails need no special duality if the resolution is long (analysis).** Truncating the resolution at
  length `M > N + c + 1`, the truncation error on the primal side lives in degrees `< 0` and the dual-side
  error `ℋ^M(G•) = K(M+1)^∨⊗ω` (a vector bundle, since `K(M)` is projective once `M ≥ c`) lives in total
  degrees `≥ M`. The relevant cohomology of `X` occupies `[c, c+1] = [N-1, N]`; the chain-level pairing is
  block diagonal for degree reasons. Hereditarity of `𝓞_K` splits complexes of projectives, so the good
  parts pair perfectly. So TAIL reduces to: local projectivity of the terminal syzygy (the roadmap's
  TAIL1: S3B rows on affine charts, the regular-immersion `HasProjectiveDimensionLE` bound,
  `finiteSyzygy_projective`) plus bookkeeping; no separate duality for `K(c)`.
* **Costs that remain (estimates, not measurements).** (i) TAIL1 integration: affine restriction of S3B
  rows (exactness by affine vanishing, already available), chart refinement for trivialising `L`, flat base
  change of weak regularity: roughly 500–1000 lines. (ii) Ext gluing: a canonical, equation-independent
  isomorphism `Ext^c(O_X, O_P) ≃ det(I/I²)^∨ ⊗ O_X` and its change-of-equations law (the Koszul functoriality
  of the recursively defined equation complex is the expensive part): 1000–2000 lines. (iii) hypercohomology
  bookkeeping for the dual complex through Čech double complexes on the standard affine cover, with the
  restricted-dual perfect monomial pairing and a hereditary universal-coefficient step: 2000–4000 lines.
  (iv) assembly. Total: several thousand lines; I do not regard it as finishable in one session.
* **Global complete intersections avoid (i) and (ii).** For `X = V(F₁,…,F_c) ⊂ P^N` the Koszul complex is
  an explicit length-`c` resolution by twists with last term a line bundle; it is self-dual
  (`Hom(K,O) ≅ K[-c]⊗O(Σdᵢ)`), so the dual complex is again the Koszul complex and `ω_X = O_X(Σdᵢ-N-1) =
  ω_Adj`. This is a useful regression of the whole pipeline; it is not the general theorem.

## 4. An alternative for the `L`-dependence (analysis, not a proof)

Granting CUBE, the roadmap notes SERRE-λ ⟺ VAR1. At class level VAR1 is elementary once AMP1 is available:
for an effective Cartier divisor `D` flat over `R` and a line bundle `M`, the sequence
`0 → M → M(D) → M(D)|_D → 0` and `H^2 = 0` give a six-term exact sequence
`0 → H⁰(M) → H⁰(M(D)) → N → H¹(M) → H¹(M(D)) → 0` with `N = π_*(M(D)|_D)` finite projective, hence
`[λ(M(D))] = [λ(M)] + [det_R N]` by the class-level multiplicativity of `modDet`. The second difference of
`λ` then recovers the norm pairing `⟨𝒪(D), M⟩ = N_D(M|_D)` automatically, and DRR's `L`-dependence follows from
the adjunction `ω(D)|_D ≅ Hom_R(O_D, R)` together with `N(Hom_R(B,R)) = det_R(B)⁻²`. This route needs no
duality on `X` and no tails, **but** it needs (G2) generation of `Pic X` by horizontal effective Cartier divisors
(a Bertini-type existence statement over a Dedekind base; prime avoidance covers finitely many conditions
only, and vertical fibre components would otherwise force duality on curves over finite fields) and (G3)
duality for finite flat lci `D ⊂ P^N_R`, which is the dimension-zero case of the Ext-gluing theorem. So it
trades GD1 on `X` for GD1 in dimension zero plus G2; whether that is a net saving has to be decided by
costing G2. It also does not by itself give the canonical-lattice statement.

## 5. Recommendation

1. Treat the S6B contract (`modelLambdaClass_eq_of_duality_data`) as the interface and stop building
   chain-level duality maps: only the two module isomorphisms are needed.
2. Do TAIL1 next (a concrete, well-posed integration task with all ingredients present), then the Ext-gluing
   local algebra, then the hypercohomology bookkeeping; validate the pipeline on global complete intersections.
3. Cost G2/G3 of the divisor route before committing the next large block, because it replaces the heaviest
   P^N-side machinery.
4. For the canonical statement, define `λ` directly as the determinant lattice of the cohomology modules
   (COHFORM) in the canonical `K`-line and require integrality of the canonical pairing; do not try to construct
   canonical isomorphisms from abstract ones.

## 6. Operational note

A fresh container rebuilds Mathlib from source (about 75 minutes on 4 cores for the closure of this project, then
about 10 more for the project modules). `lake build` of a single new module afterwards takes under a minute.
