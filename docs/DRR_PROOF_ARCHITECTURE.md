# DRR on an arithmetic surface: a project-native proof architecture

**Status: design document with hand-checked mathematics. Nothing here is compiled** (no Lean
toolchain in this session). Evidence tags as in `docs/DRR_DETERMINANT_API_AUDIT.md`:
**[S]** source, **[P]** supplied preprint, **[T]** project TeX, **[D]** derived here, **[M]** recalled.

Decision recorded (project owner): the proof is to be built from the existing machinery, **not** by
reproducing the Eriksson–Freixas i Montplet construction. We therefore do **not** build virtual
categories, universal Chern categories, line distributions, deformation to the normal cone, or
projective-bundle compatibilities. The preprint is used only as a roadmap and as a sign cross-check.

## 0. Principles

1. **Class level first.** Prove every identity as an equation in `Pic(𝓞_K) = CommRing.Pic (𝓞 K)`
   (finite, nontrivial, in Mathlib), then upgrade to canonical isomorphisms with coherence. The
   rational (ℚ-line-bundle) form is empty at class level over `Spec 𝓞_K` (Mumford audit, 2.4).
2. **Cohomology modules are the primary objects.** S4 delivers `H⁰(X,L)`, `H¹(X,L)` as finite
   `𝓞_K`-modules, torsion included, with canonical identifications from every model
   (`H0_equiv`, `H1_equiv` [S]). Over a Dedekind base everything about `λ_π(L)` is a function of them.
3. **Every geometric input is an explicit object**, never a `Prop` named after a theorem, never an
   axiom: a chain-level duality map, an lci presentation, a `MumfordIso` structure.
4. **Do not state uncorrected M1** for any structure that admits singular fibres.

## 1. The layers and their dependencies

```
 A  determinant calculus on f.g. modules over 𝓞_K (algebra only)
 │      A1 Det of f.g. modules      A2 COHFORM       A3 DET1 (model independence, canonical)
 │      A4 exact sequences          A5 twist by M    A6 duality for modules
 ├─ B  quadratic structure (CUBE)      needs G1, G7  ──┐
 ├─ C  Serre symmetry (consumes GD1)   needs DRR-B   ──┼─►  D  assembly: VAR1, VAR2 (class level, then canonical)
 │                                                     │
 └─ E  Mumford MumfordIso(X) (hypothesis-carrying)  ──┘     ► DRR(L) = VAR2 + MumfordIso
 F  regressions: ℙ¹, base twists, torsion, plane cubic, hyperelliptic
```

## 2. Layer A: the determinant calculus (new, but purely algebraic)

### 2.1 Why a Dedekind-lattice track instead of `Λ^r` of arbitrary projectives

The literal route of the S5-DRR-A prompt (`det P := Λ^r P`, then cones, horseshoe, homotopy
invariance) needs G2, G2a, G3, G4, G5, G6 of the API audit, and the coherence lemmas (composition of
cones, homotopy invariance) are the expensive part. Since the base is `Spec 𝓞_K`, `𝓞_K` is Dedekind
and a cheaper, choice-free track exists:

* **Det of a f.g. module as a lattice in a canonical `K`-line.** For `M` f.g. over `𝓞_K` with torsion `T`
  and `r = dim_K(K ⊗ M)`: `V(M) := ⋀[K]^r (K ⊗ M)` is a `K`-line (`exteriorPower.finrank_eq` over a field [S]).
  Let `Det(M) := Fitt₀(T)^{-1} · ⟨ x₁∧…∧x_r : xᵢ ∈ M ⟩ ⊂ V(M)` (the lattice of wedges of `M/T`, times the
  inverse of the characteristic ideal `Fitt₀(T) = ∏ 𝔭^{len(T_𝔭)}`). A nonzero finitely generated
  `𝓞_K`-submodule of a `K`-line is a unit of the fractional ideals, hence `Module.Invertible` by
  `PicardGroup.lean:697` [S]. No `Λ`-localisation and no local-to-global invertibility proof is needed
  (G2, G2a vanish).
* **Rigidity.** All lattices live in canonical `K`-lines; a canonical isomorphism of lattices is a
  `K`-linear isomorphism that maps one lattice onto the other. Coherence statements become
  equalities of sublattices of a common `K`-line plus functoriality of `K`-linear algebra (the sign
  issues are confined to the `K`-level wedge decomposition).
* Equivalent to the prompt's definition: for projective `P`, `Det(P) = Λ^r P` (the image of
  `Λ^r P → V(P)` is injective because `Λ^r P` is torsion-free); one proves this once as a comparison lemma.

### 2.2 COHFORM: the cohomology formula for `λ` [D]

Let `d : P⁰ → P¹` be a map of f.g. projective `𝓞_K`-modules, `H⁰ = ker d`, `H¹ = coker d`, `T = tors H¹`,
`F = H¹/T`.

> **COHFORM.** Under the canonical `K`-isomorphism `κ : V(P⁰) ⊗ V(P¹)^∨ ≃ V(H⁰) ⊗ V(H¹)^∨`,
> `κ(det P⁰ ⊗ (det P¹)^∨) = Det(H⁰) ⊗ Det(F)^∨ ⊗ Fitt₀(T)`.

*Proof sketch.* (1) `𝓞_K` is hereditary: `B := im d ⊂ P¹` is projective, so `P⁰ = H⁰ ⊕ B'` with `B' ≅ B`.
(2) The saturation `B^{sat} = ker(P¹ → F)` satisfies `B^{sat}/B ≅ T`, and `P¹ = B^{sat} ⊕ F'` with `F' ≅ F`
(`F` projective). (3) Wedge of a direct sum is the product of lattices:
`Det P⁰ = Det H⁰ · Det B`, `Det P¹ = Det B^{sat} · Det F`. (4) For a full-rank sublattice `B ⊂ B^{sat}` of
projectives, `Det B = Fitt₀(B^{sat}/B) · Det B^{sat}` (elementary divisors, checked locally at each prime).
Combine: `Det P⁰ · (Det P¹)^{-1} = Det H⁰ · Fitt₀(T) · (Det F)^{-1}`. ∎

Checks [D]: `P• = [𝓞 --a--> 𝓞]`: `H⁰ = 0`, `H¹ = 𝓞/a`, so `λ = (a) = Fitt₀(𝓞/a)`, arithmetic degree
`-log N(a)`, matching `Lattice/Determinant.lean` R.01 [S]. Torsion-free `H¹`: `λ = Det H⁰ ⊗ (Det H¹)^∨`.
Class level: **`[λ_π(L)] = St(H⁰) · St(H¹/tors)^{-1} · [Fitt₀(tors H¹)]` in `Pic(𝓞_K)`**, with `St` the Steinitz
class. In particular the torsion of `H¹` is *not* dropped (`Fitt₀` term), which is the correction the prompt
asks for.

### 2.3 DET1 (model independence) becomes a functoriality statement

Define `lamModel M := det P⁰ ⊗ (det P¹)^∨` for an S4 model `M`. By COHFORM it is canonically
`Det(H⁰(M)) ⊗ Det(H¹(M)/tors)^∨ ⊗ Fitt₀(tors)`, a functor of the **pair of modules** `(H⁰, H¹)` under
isomorphisms. For two models, the S4 data give canonical `H^i(M) ≃ H^i(X,L) ≃ H^i(M')`, and for a chain map
`u` over `C`, `H^i(u)` is that composite by `H0map_eq_of_homotopy`/`H1map_eq_of_homotopy` and
`projectiveModel_comparison_unique` [S]. Hence:

* `lamIso(u)` := the transport of `Det(H^i(u))`; it **depends only on `H^i(u)`, hence only on the
  homotopy class** of `u` (the lemma G6 is *already proved* for `H^i`);
* identity and composition coherence follow from functoriality of `H^i` (`H0map_id`, `H0map_comp`, ... [S]);
* the isomorphism attached to `projectiveModel_comparison M M'` is *the* isomorphism induced by the
  identifications with `H^i(X,L)`: independent of the choice inside the `Classical.choose` [S].

No cone, horseshoe or 3×3 lemma is required for DET1. **Model independence of the cover** follows the same
way (S4's `cechRefineR` is a quasi-isomorphism [S]); independence of the cover reduces to
`H^i` being the sheaf cohomology.

### 2.4 Remaining Layer A lemmas

| Id | Statement | Notes |
|---|---|---|
| A4 | exact sequences of f.g. modules: `⊗ Det(M_i)^{(-1)^i} ≃ 𝓞_K`, canonical, compatible with `K`-level wedge | gives additivity of `λ` along **cohomology long exact sequences** (the repository has the actual `R`-linear LES [S]); replaces the model-level horseshoe. Torsion handled by additivity of `len` at each prime |
| A5 | `Det(M ⊗ N) = Det(M)·N^{⊗ r}` for `N` invertible, `Fitt₀(T ⊗ N) = Fitt₀(T)` | base-twist regression; uses `tensorProductComm_eq_refl` [S] |
| A6 | `Det(Hom(M,𝓞_K)) = Det(M/tors)^∨`, `Det(Ext¹(T,𝓞_K)) = Fitt₀(T)^{-1}` | universal coefficients over a hereditary ring; verifies the duality exponent `+1` including torsion [D, section 2.5] |
| A7 | `K`-level wedge decomposition `V(M⊕N) ≃ V(M)⊗V(N)` with the Koszul sign `(-1)^{ab}`, and SES version | field-level, uses `exteriorPower.finrank_eq` and `ιMulti_family_linearIndependent_field` [S] |

### 2.5 Duality check at module level [D]

Let `C = Rπ_*L`, `L' = L^∨⊗ω`. For `GD`: `RHom(C,𝓞_K) ≃ Rπ_*L'[1]`. Over a hereditary ring
`H^{-1}(C^∨) = Hom(H¹(C),𝓞_K)` and `0 → Ext¹(H¹(C),𝓞_K) → H⁰(C^∨) → Hom(H⁰(C),𝓞_K) → 0`. So
`H⁰(L') ≅ (H¹(L)/tors)^∨` and `0 → Ext¹(tors H¹(L), 𝓞_K) → H¹(L') → H⁰(L)^∨ → 0`. With A6:
`λ(L') = Det(H¹(L)/tors)^{-∨…}`: explicitly
`Det H⁰(L') · (Det H¹(L'))^{-1} = Det(F)^∨ · [Fitt₀(T)·Det(H⁰(L))] = λ(L)`. **Serre symmetry
`λ(L) ≃ λ(ω⊗L^{-1})`, exponent `+1`, including torsion.**

## 3. Layer B: quadratic structure (CUBE)

Statement: `b(L,M) := q(L⊗M) - q(L) - q(M)` is biadditive. This is the only place the geometry of
curves enters beyond duality, and it is the **real cost** of DRR-A.

* Mechanism: for `D ⊂ X` finite flat over `S`, the sequence `0 → M → M(D) → M(D)|_D → 0` gives, through A4 and
  the LES, `λ(M(D)) = λ(M) ⊗ N_{D/S}(M(D)|_D) ⊗ det π_*𝒪_D`, hence `b(𝒪(D), M) = N_{D/S}(M|_D)`, which is
  biadditive in `M` and `D` (norm functor). When `X` is regular, `Pic(X)` is generated by the classes `𝒪(D)` of prime Weil
  divisors: horizontal ones are finite flat over `S`; vertical ones are fibre components `Γ ⊂ X_p`, for which
  `λ(M(Γ)) / λ(M)` is the determinant of a torsion complex supported at `p`, contributing `𝒪(p)^{χ(Γ, M(Γ)|_Γ)}`
  (and `π^*Pic(S)` lies in the span of vertical divisors) [M, D].
* Needs G1 (`L⊗M`, `𝒪(D)` as `X.Modules` with atlases; presheaf tensor then sheafification; a frame of
  `L⊗M` is the tensor of frames on each member of the cover [D]) and G7 (divisors, norms). **Not a formality.**
* Cheap cases that need neither: `X = ℙ¹_{𝓞_K}` (computed in `DRR_NORMALIZATION_AUDIT.md` §6 from `p1OKModel` and
  `projectiveCoefficient`), and the cyclic subgroup `⟨𝒪(1)⟩` of a projectively embedded `X` (hyperplane-section
  recursion `0 → A_{a-1} → A_a → (A/ℓ)_a → 0` on the homogeneous coordinate ring).
* Prompt rule respected: if full divisor restriction is blocked it is isolated as the named sublemma
  `CUBE(X)` (a structure carrying the biadditivity isomorphisms), not silently assumed.

## 4. Layer C: Serre symmetry

Interface theorem (consumes an explicit object, as the prompt requires): given a quasi-isomorphism of
two-term models `γ : [(P_L¹)^∨ → (P_L⁰)^∨] → P_{L'}[1]` (degrees `-1,0`), produce the canonical
`λ(L) ≃ λ(L')` of section 2.5, natural in model changes (automatic: it factors through `H^i`). All
the geometry (ω, trace, perfectness) is DRR-B's GD1. For `ℙ¹` it can be produced from the repository's
residue/dualizing files (`Geometry/P1Residue.lean`, `P1Dualizing.lean` [S]) as a regression.

## 5. Layer D: assembly

* `quadratic_serre_relative_drr` — class level: from `CUBE` + `SERRE`, `2•q L = b L L - b ω L` and
  `12•q L = 6•b L (L-ω)` in `Pic(𝓞_K)`. Reuses `Lattice/DeligneRR.lean` (`relative_drr`, `quad_zsmul`) [S] with
  `P := Pic X`, `G := Pic(𝓞_K)` (additively); no new mathematics.
* `drr_of_mumford` — `λ(L)^{12} ≃ ⟨ω,ω⟩ ⊗ ⟨L,Lω^{-1}⟩^6 ⊗ 𝒪(Δ_π)` from `VAR2 + MumfordIso(X)`.
* Canonical versions: same statements as isomorphisms, with A7 sign bookkeeping; every "canonical" claim
  carries its diagram or uniqueness lemma (prompt X).

## 6. Layer F: regressions (all hand-computed in the audit documents)

`ℙ¹`, `𝒪(n)`; `𝒪`; `ω`; `L` and `L^{-1}`; base twist `𝒪(n)⊗π^*M` fixing the exponent `+6`;
torsion in `H¹` with `[𝓞 --a--> 𝓞]`; stabilisation invariance; plane cubic (`ℒ^{12} ≃ 𝒪(Δ)`);
hyperelliptic (route E). See `DRR_NORMALIZATION_AUDIT.md` §6 and `DRR_MUMFORD_ROUTE_AUDIT.md` §7.

## 7. Effort and order (estimates are judgement, not measurements)

| Step | What | Size | Blocking? |
|---|---|---|---|
| 1 | A1, A2 (COHFORM), A3 (DET1) | medium | no; first deliverable, testable on `p1OKModel` |
| 2 | A5 twist, A6 duality, A7 | medium | no |
| 3 | A4 exact sequences | medium–large | no |
| 4 | Class-level assembly D (conditional on CUBE, SERRE) | small | needs 1–3 |
| 5 | `ℙ¹` regression: base twist, VAR1, VAR2 | small–medium | needs 1,2 |
| 6 | G1, G7, CUBE(X) | large | the main geometric cost |
| 7 | Layer C interface + GD1 on `ℙ¹` | medium | DRR-B |
| 8 | `LCIArithmeticSurface`, `ω`, node lemma, `MumfordIso(ℙ¹)` | large | DRR-B |

Steps 1–5 give a complete, honest, **unconditional on Mumford** result for `ℙ¹` and a conditional
class-level `VAR2` for general arithmetic surfaces. Steps 6–8 are the genuinely geometric work.

## 8. Decisions requested from the project owner

1. Approve the Dedekind-lattice track (section 2.1) as the primary route for Layer A, with `Λ^r P`
   (prompt II) proved as a comparison lemma rather than a prerequisite.
2. Approve stating M1 in the corrected form (`⊗ 𝒪(Δ_π)`, `MumfordIso` as a carried structure) and restricting the
   unconditional claim to `VAR2`.
3. Approve `LCIArithmeticSurface` as an extension structure (regular ⇒ lci is not derivable from the pin).
4. Confirm that "canonical isomorphism" in Stage 1 means: equality of sublattices in a canonical `K`-line,
   with signs tracked by the Koszul rule, over `Spec 𝓞_K` (not a ℚ-line-bundle statement).
