# MUM-global: route selection

**Status: research memo for the MUM-global round (`docs/DRR_STAGE1_CONSTITUTION.md`, section 6).
Nothing here is machine checked except where marked [L].** Evidence tags as in the audits:
- **[P]** the Eriksson–Freixas i Montplet preprint (arXiv 2509.05077v2, `DRR-arxiv.tex`). Its Theorem A, section 2.3, the definition of bounded denominators, the proof of the comparison with Deligne, and the discussion of the formule clé were re-read for this memo.
- **[L]** Lean-checked in this repository.
- **[D]** derived here.
- **[M]** recalled from the literature, to be re-checked before anything depends on it.

## 0. Recommendation

1. **No candidate gives the frozen integral target for a general regular arithmetic surface at low cost.**
   - Route (ii) is integral but rests on moduli of curves over `ℤ`.
   - Route (i) is moduli-free, but it produces isomorphisms of **ℚ-line bundles** only.
   - Route (iii), as far as I can see, reaches only explicit families of curves.
2. **For the general theorem, select route (i), specialised, and make integrality its first milestone.** Before any Lean investment in Chern categories or the deformation to the normal cone, produce a written analysis of whether the relative-dimension-one, `E = 𝒪` specialisation yields an *integral* isomorphism `λ(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ ⟨c₂(T_π)⟩` (decision point **D1**, section 3). Route (i) is the only moduli-free candidate that:
   - covers `g = 0, 1`;
   - treats arbitrary lci singular fibres;
   - has `𝒪(Δ_π) = ⟨c₂(T_π)⟩` built in, exactly as frozen;
   - produces a canonical generic-fibre identification.
3. **Close route (ii).** It needs `M̄_g` or `M_{g,n}` over `ℤ` as algebraic stacks, their Picard groups and units, and Grothendieck–Riemann–Roch on them. None of this exists in Mathlib, and it would be the largest single piece of infrastructure in the project.
4. **Use route (iii) in a form that is available now: rigidity over polynomial parameter rings.** For curves that come in a universal family over `ℤ[a]` (Weierstrass cubics, plane curves of degree `d`, complete intersections, hyperelliptic curves):
   - all relevant lines are free;
   - the units are `±1`;
   - the factor 12 enters only through an integer weight identity.

   This gives integral MUM statements, canonical up to sign, for those families (section 5). They are the right regressions and normalisation anchors for route (i). They are not the general theorem.
5. **Work common to every route, to start now:**
   - CUBE: the Deligne pairing through norms of relative Cartier divisors;
   - the corrected MUM-0 reduction (section 1);
   - global bookkeeping for I1 on top of MUM-local, which is now proved [L].

## 1. The target, restated

`(MUM)  λ(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)`, with `𝒪(Δ_π) := ⟨c₂(T_π)⟩` and the identification obligations I0–I2 kept separate.

* **Erratum to `DRR_MUMFORD_ROUTE_AUDIT.md`, section 6, `MUM-0`.** The audit writes
  `MUM(X) ⟺ [λ(ω²)] = [λ(𝒪)]^{13}·[𝒪(Δ_π)]`. The exponent of `𝒪(Δ_π)` must be **`-1`**. [D]
  - From CUBE and SERRE: `q(ω) = 0` and `q(ω²) = 2q(ω) + b(ω,ω) = b(ω,ω) = ⟨ω,ω⟩`.
  - Hence `λ(ω²) = λ(𝒪) + ⟨ω,ω⟩`.
  - (MUM) says `⟨ω,ω⟩ = 12λ(𝒪) - Δ`. So
    > **`MUM(X) ⟺ λ(ω²) ≃ λ(𝒪)^{13} ⊗ 𝒪(Δ_π)^{-1}`**.

  Two checks confirm the corrected sign:
  - It matches Mumford's `λ₂ = 13λ₁ - δ` on `M̄_g` [M].
  - It matches the semistable elliptic case of the audit (section 2.3): `ω = π^*ℒ`, `λ(ω²) = λ(𝒪) = ℒ` and `ℒ^{12} ≅ 𝒪(Δ)`, so `13·ℒ - 12·ℒ = ℒ`. The audit's sign would give `25·ℒ`.
* **The class-level statement is empty when `h_K = 1`.** `Pic(𝓞_ℚ) = 0`, so over `ℚ` the content of (MUM) lies entirely in the canonical isomorphism (`MUM-can`) and in the local divisor `Δ_π`. The endpoint is `MUM-can`, as decision 4 of the constitution already says. Any route has to deliver an actual isomorphism, not only a class equation.
* **ℚ against ℤ.** Over `Spec 𝓞_K`, an isomorphism of ℚ-line bundles `φ` amounts to an integer `N ≥ 1` and an isomorphism `λ^{12N} ≃ (⟨ω,ω⟩⊗𝒪(Δ))^{N}`. [D]
  - It proves the class equation only modulo `N`-torsion in `Cl(K)`.
  - It gives the generic identification only for the `N`-th powers.
  - The line `D = λ^{12} ⊗ (⟨ω,ω⟩⊗𝒪(Δ))^{-1}`, with its trivialised `N`-th power, defines a class in `H¹_fppf(Spec 𝓞_K, μ_N)`. That class sits in `0 → 𝓞_K^×/𝓞_K^{×N} → H¹ → Cl(K)[N] → 0`.
  - The integral statement is that this class comes from a unit. The canonical integral statement is that a canonical `N`-th root exists.

## 2. Comparison against the constitution's criteria

| Criterion | (i) EFiM, relative dimension one | (ii) Deligne/Mumford | (iii) local–global |
|---|---|---|---|
| New infrastructure | Line-bundle-valued intersection theory in the dimension of the **ambient** `ℙᴺ_S`, not of `X`. This means intersection bundles, Chern-class lines of vector bundles, the closed-immersion construction (Koszul resolutions; the deformation to the normal cone in general) and the projective-bundle construction for `ℙᴺ_S`. The project already has `ℙᴺ_R` cohomology, twist sums, S3B resolutions, Laurent duality and `omegaAdj`. | Moduli stacks of (stable) curves and of degree-`d` line bundles over `ℤ`, their units (`±1`, [P] citing Moret-Bailly, Lemme 2.3.3), Picard groups and GRR on them. None of this exists. | For explicit families: Koszul resolutions over `ℙ²` (or `ℙᴺ`) of a polynomial ring, free lines, `ℤ[a]^× = {±1}`, weight bookkeeping and the discriminant polynomial of the family. For general curves: none known (section 5). |
| Moduli or rigidity | No moduli in the construction. Comparison with Deligne's integral isomorphism uses `M_{g,n}` over `ℤ` [P, comparison proposition]. | Both. | Rigidity only on a polynomial ring or projective space, never on moduli of curves. |
| `g = 0, 1` | Covered. | Not directly. Deligne uses special constructions for `g = 0, 1` ([P], letter to Quillen, Appendix C). | Conics and plane cubics are explicit members (`g = 0, 1`). |
| Singular fibres, `Δ_π` | Any lci `π`. `⟨c₂(T_π)⟩` is part of the formalism, which is the frozen definition. I1 and I2 stay separate. | Semistable only (Moret-Bailly [M]). General regular `X` needs Saito's discriminant theorem [M]. | `Δ` is the pull-back of the universal discriminant. Identifying it with `⟨c₂(T_π)⟩` (or `-Art`) is an I2-type local theorem for that family. |
| Torsion in `H¹` | Handled by perfect complexes (virtual categories). | Absent in the semistable case. Through Saito in general. | Absent for the families listed (cohomology is free via Koszul). |
| Integral or rational | **Rational.** Theorem A is an isomorphism of ℚ-line bundles with "bounded denominators". These depend on the relative dimensions involved and the denominators of `ch`, `td` up to that order ([P], definitions of bounded denominators). The authors say they do not know whether the formule clé can be made integral compatibly with base change ([P], "Relationship with other works", formule clé paragraph). | Integral up to sign. | Integral up to sign. |
| Canonical generic identification | Yes, up to the `N`-th-power issue of section 1. It is characterised by functoriality and compatibility with closed immersions. | Yes, up to sign. | Yes, up to sign, for the family. Independence of the auxiliary structure must be shown separately. For smooth plane curves of degree `≥ 4` the plane embedding is unique up to `PGL₃` [M]. |

## 3. Route (i): what specialising really involves

* **Relative dimension one does not shrink the machinery.**
  - EFiM construct the isomorphism by factoring `f` through a closed immersion `X ⊂ ℙᴺ_S` and the projective bundle `ℙᴺ_S → S`.
  - The intersection theory is used in relative dimension `N`. The Todd class of `ℙᴺ` and of the rank-`(N-1)` normal bundle enter up to degree `N + 1`.
  - That is also where the denominators come from.
  - A specialisation must keep this step. Its gains are elsewhere: `E = 𝒪`, degree two on `X`, and a fixed embedding.
* **What the frozen statement needs from the formalism.**
  - Degree-two classes on `X` pushed to `S`: Deligne pairings `⟨L,M⟩` (CUBE) and `⟨c₂(V)⟩` for the vector bundles `T_{ℙᴺ}|_X` and `N_{X/ℙᴺ}`.
  - Degree `N + 1` classes on `ℙᴺ_S`. Here every line comes from `ℙᴺ_ℤ`, so it is trivial with a canonical trivialisation up to sign.
  - The 12 is produced by the closed-immersion step, `ch(i_*𝒪_X) = i_*(td(N)^{-1})` at the level of lines.
* **Complete intersections first.** If `X ⊂ ℙᴺ_S` is cut out by a regular sequence of forms, the Koszul complex is a global resolution by twist sums. The closed-immersion step then becomes the explicit identity `ch(i_*𝒪_X) = ∏(1 - e^{-d_j}) = i_*(td(N)^{-1})`, with no deformation to the normal cone. This is the natural first full milestone of route (i). It overlaps with the route (iii) families of section 5.
* **Decision point D1 (integrality).** Before Lean work on the general closed-immersion step, write out the `X ⊂ ℙᴺ_S`, `E = 𝒪`, degree-two specialisation with all denominators tracked. Then decide whether an integral 12th-power isomorphism results. Leads ([P], introduction, "Relations to other works"):
  - Franke's Chow categories (regularity hypotheses, which hold here);
  - Rössler's Adams–Riemann–Roch with explicit denominators (for smooth morphisms);
  - "Riemann–Roch without denominators" in degree two [M].

  Possible outcomes:
  - **Integral.** Proceed with the Lean plan for route (i).
  - **Not integral.** The owner decides between accepting the ℚ-statement for general `X` (with integral statements for the families of section 5), and reopening a moduli route. As things stand, route (i) does not deliver the frozen target `λ_π(L)^{12} ≃ …` as an isomorphism of line bundles.

## 4. Route (ii): closed

The classical integral proofs are moduli proofs:
- Mumford, Deligne and Moret-Bailly for the semistable Noether formula [M];
- Saito for general regular models [M].

EFiM need moduli only for the *comparison* with Deligne. Formalising `M̄_g` over `ℤ` together with its Picard group and units is far beyond this project's horizon. It would also still need special treatment of `g = 0, 1` and, for non-semistable `X`, Saito's theorem.

## 5. Route (iii): what a local–global proof can and cannot do

* **Mechanism: rigidity over polynomial parameter rings.** [D]
  - Let a family of curves be the universal member over `A = Spec ℤ[a]`. Examples:
    - the coefficients of a ternary form `F` of degree `d`;
    - Weierstrass coefficients;
    - binary forms for `y² = f(x)`.
  - Then `λ(𝒪)`, `⟨ω,ω⟩` and the discriminant line are free `ℤ[a]`-modules. Their `𝔾_m` (scaling) and `GL` (coordinate) linearisations have explicit weights.
  - The units of `ℤ[a]` are `±1`. If `disc` is prime in `ℤ[a]` (classical for these families [M]), the units of `ℤ[a][1/disc]` are `±disc^k`. Since `disc` has nonzero weight, an equivariant isomorphism over the smooth locus `D(disc)` is then unique up to sign.
  - It extends to `λ^{12} ≃ ⟨ω,ω⟩ ⊗ 𝒪(Disc)` over all of `A` exactly when the weights match.
  - Every regular arithmetic surface in the family is pulled back from `A`. It inherits the isomorphism, canonical up to sign, with `𝒪(Δ) = (disc F)`.
* **Where the 12 comes from: plane curves of degree `d`.** [D] The universal curve `𝒳 ⊂ ℙ² × ℙ^M` is cut out by a section of `𝒪(d) ⊠ 𝒪(1)`.
  - Koszul gives `λ(𝒪_𝒳) = 𝒪(g)`, with `g = (d-1)(d-2)/2 = χ(ℙ², 𝒪(-d))`.
  - Adjunction gives `ω = 𝒪(d-3) ⊠ 𝒪(1)`. Then `⟨ω,ω⟩ = 𝒪(k)` with `k` the `h²t` coefficient of `((d-3)h + t)²(dh + t)`, that is `k = 3(d-1)(d-3)`.
  - The discriminant has degree `3(d-1)²` [M, classical].
  - (MUM) for the family is the identity `12g = 6(d-1)(d-2) = 3(d-1)(d-3) + 3(d-1)²`, which holds.
  - Checks: for `d = 3`, `12 = 0 + 12` (`ω` is pulled back from the base); for `d = 4`, `36 = 9 + 27`; for `d = 5`, `72 = 24 + 48`.

  The 12 is produced by the genus formula and the degree of the discriminant, with no Riemann–Roch on moduli.
* **What it cannot do.** A family containing *every* curve of genus `g` has a moduli-type base: a Hilbert scheme of canonical or tri-canonical curves, or `M_g`. Its units and Picard group are the moduli problem again. Two further obstructions:
  - General curves are not plane curves or complete intersections.
  - Projecting to a plane model introduces singular generic fibres, where the discriminant vanishes identically.

  I know of no route (iii) argument for general `X`. The two-dimensional adelic version (Beilinson–Schechtman, Kapranov, Osipov–Parshin) recovers the variation part of Riemann–Roch for surfaces but, as far as I know, not Noether's formula [M]. It remains excluded.
* **Use.** The families above are the right **regressions** for routes (i) and (ii), and fix signs and the normalisation of `Δ`:
  - Weierstrass cubics (`g = 1`, `ℒ^{12} ≅ 𝒪(Δ)` with the invariant differential);
  - plane quartics (`g = 3`);
  - conics (`g = 0`);
  - hyperelliptic curves (route E of the audit).

## 6. What MUM-local contributes

`RequestProject/Mumford/NodeCotangentDefect.lean` [L, axioms `propext`, `Classical.choice`, `Quot.sound` only] covers the node `A = R[x,y]/(xy - π)`:
- `ω_{A/R}` is canonical, given by the adjunction formula.
- The canonical map `Ω_{A/R} → ω_{A/R}` is injective.
- Its image is `(x, y)`, and its cokernel is `A/(x,y) ≅ R/(π)`.
- The cokernel has length one over `A` and over `R` when `(π)` is maximal, for example for a DVR uniformiser.

Its role in each route:
- **(i):** the local input of I1, the node contribution to `⟨c₂(T_π)⟩`.
- **(ii):** the multiplicity of the boundary divisor at a node of thickness one.
- **(iii):** the order of vanishing of the universal comparison along `Disc`. A generic singular member has a single node with local equation `xy = t`, where `t` is a local equation of `Disc`. The weight count forces multiplicity one, and MUM-local confirms it locally.

The global I1 bookkeeping is still open: summing node lengths over a fibre, with residue degrees.

## 7. Plan and decision points

| Step | Content | Route | Lean now? |
|---|---|---|---|
| C1 | CUBE: Deligne pairing through norms of relative Cartier divisors, divisor insertion `λ(M(D)) = λ(M) ⊗ det π_*(M(D)|_D)` | all | **algebraic core done [L]** (`DRR/LambdaExact.lean`: λ-classes multiply on short exact sequences of two-term complexes, and `[λ(B)] = [λ(A)]·Det H⁰(C)` when `H¹(C) = 0`). **CUBE-H1 done [L]** (`DRR/Divisor/SheafLambdaExact.lean`: the `R`-linear sheaf-cohomology long exact sequence is fed directly to `modDet_six`; no Čech short exact sequence is built). **CUBE-H2, CUBE-H3 done at class level [L]** (`DRR/Divisor/{ClosedUnitEpi,Insertion,NormLine,NormLineProjective}.lean`, status in `docs/CUBE_H_STATUS_2026-10-04.md`): the insertion sequence for effective relative Cartier divisors finite flat over the base, `H¹ = 0` for the quotient supported on `D`, `λ(N) = λ(N(-D))·Det H⁰(D, N|_D)`, and the cross-effect equals the inverse of the finite-flat norm line class, which is the class of a genuine invertible module. Not full CUBE: `N(-D) ≅ 𝒪(-D) ⊗ N`, the moving lemma and isomorphism-level statements are open |
| C2 | MUM-0 with the corrected sign, at class level | all | **done [L]** (`Mumford/MumZero.lean`: `mum_zero`, and Mumford's `λ_n` formula `mumford_lambda_n`) |
| C3 | I1 global: `Δ_π` at a regular semistable fibre is `Σ` node lengths (MUM-local plus residue degrees) | all | after C1 |
| R1 | Weierstrass-cubic fixture: `λ(𝒪) = ℒ`, `⟨ω,ω⟩ = 𝒪`, `ℒ^{12} ≅ 𝒪(Δ)` over `ℤ[a₁,…,a₆]` | (iii) regression | yes |
| R2 | Plane curves of degree `d`: free lines over `ℤ[a]`, weights, the identity of section 5 | (iii) regression | after C1 |
| D1 | Integrality analysis of the relative-dimension-one specialisation of route (i) | (i) | **done, negative** (`docs/D1_EFIM_INTEGRALITY_ANALYSIS_2026-10-04.md`: no integrality mechanism in EFiM beyond complete intersections, where all lines are trivial up to sign; decision (c) is live) |
| I | Route (i) infrastructure: Chern-class lines `⟨c₂(V)⟩` (possibly *defined* through `λ`, as in Deligne's presentation), closed-immersion step for complete intersections, then general | (i) | after D1 |

**Decisions for the owner.**
- **(a)** Accept route (i) as the general line, subject to D1.
- **(b)** Accept route (iii) families as regressions, not as the theorem. This is consistent with decision 2 of the constitution.
- **(c)** If D1 comes back negative, choose between a rational general statement plus integral family statements, or reopening a moduli route. Today's constitution does not allow Stage 1 to end on `MumfordIso`; this memo does not change that.

## 8. To verify before use ([M] items)

- Moret-Bailly, *La formule de Noether pour les surfaces arithmétiques*, Invent. Math. 98 (1989) 491–498. Scope (semistable) and method (moduli).
- T. Saito, *Conductor, discriminant, and the Noether formula of arithmetic surfaces*, Duke Math. J. 57 (1988). The statement for general regular models.
- Mumford's `λ₂ = 13λ₁ - δ`.
- The degree `3(d-1)²` of the discriminant of ternary forms of degree `d`, and primality in `ℤ[a]` of the discriminants of the families in section 5.
- Uniqueness of the `g²_d` on smooth plane curves of degree `d ≥ 4`.
- What the adelic (Osipov–Parshin) approach proves about Noether's formula.
