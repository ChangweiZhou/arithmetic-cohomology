# D1: integrality of the Eriksson–Freixas isomorphism in relative dimension one

**Status: paper-level analysis, requested before any Eriksson–Freixas (EFiM) Lean infrastructure is
started (`docs/MUM_GLOBAL_ROUTE_SELECTION_2026-10-04.md`, decision point D1). Nothing here is
machine checked.** Evidence tags:
- **[P]** the preprint arXiv 2509.05077v2, re-read for this analysis: Theorem A, sections 2.3–2.4
  (signs, rationalisation, Chern categories, bounded denominators), section 3 (Riemann–Roch
  distributions), the comparison with Deligne, and the formule clé discussion;
- **[D]** derived here;
- **[M]** recalled, to be re-checked.

## 0. Conclusion

* **D1 is negative as stated.** EFiM's construction produces a canonical isomorphism of ℚ-line
  bundles, that is, an honest isomorphism only after an `N`-th power. Nothing in the construction
  makes the relative-dimension-one, `E = 𝒪` isomorphism integral after the 12th power. The
  denominators come from the **ambient** dimension of the factorisation `X ⊂ ℙⁿ_S → S`, and from
  the projective completions of normal bundles, not from the target. The target needs only `12`. [P, D]
* **Exception: complete intersections are integral up to sign.** If `X ⊂ ℙⁿ_S` is cut out by a
  regular sequence of forms, then:
  - every line in the statement is canonically trivial up to sign;
  - the universal family lives over an open subset of affine space over `ℤ` whose complement has
    codimension at least two, so its units are `±1`.

  The ℚ-isomorphism is then forced to be the product of the canonical trivialisations, which has an
  integral 12th-power representative, canonical up to sign (section 3). [D] This agrees with route
  (iii-a) of the route memo, and it also shows that in this case the content of (MUM) lies entirely
  in the identification I2 of `⟨c₂(T_π)⟩` with the discriminant.
* **For a general lci `X` there is no integrality mechanism.** The integral statements that are
  known come from moduli rigidity: Mumford, Deligne and Moret-Bailly, and EFiM's own comparison
  with Deligne. Making EFiM integral is a research problem in its own right. One version is an
  integral, sign-tracked Riemann–Roch without denominators in degree two, for regular immersions
  and projective bundles (section 4).
* **Consequence for the plan.** Do not start EFiM Lean infrastructure. Over `Spec 𝓞_K`, a ℚ-level
  route (i) would give a canonical ℚ-isomorphism and the class equation `[λ(𝒪)]^{12} =
  [⟨ω,ω⟩]·[𝒪(Δ_π)]` only modulo `N`-torsion in `Cl(K)`. Here `N` is the denominator bound that
  the construction provides. A priori it involves the denominators of `ch` and `td` up to degree
  `n + 1`, where `n` is the embedding dimension (section 2). That does not meet the frozen integral
  target. Decision (c) of the route memo is now live.

## 1. The question, made precise

Let `π : X → S` be lci, flat and projective of relative dimension one, and put
`M := ⟨ω,ω⟩ ⊗ ⟨c₂(T_π)⟩`. EFiM give a canonical isomorphism of ℚ-line bundles
`φ : λ(𝒪)^{12} ⇢ M`. That is, for some integer `N ≥ 1` an isomorphism
`φ_N : λ(𝒪)^{12N} ≃ M^N` of honest line bundles, compatible with base change [P, Theorem A and the
definition of bounded denominators]. **Integrality** means that `φ` comes from an isomorphism
`λ(𝒪)^{12} ≃ M` of honest line bundles, compatible with base change, possibly up to an explicit
sign. Over `S = Spec 𝓞_K`:

* `φ_N` trivialises `D^N`, where `D := λ(𝒪)^{12} ⊗ M^{-1}`, so `N·[D] = 0` in `Cl(K)`.
* `(D, φ_N)` is a `μ_N`-torsor class in `H¹_fppf(Spec 𝓞_K, μ_N)`, which sits in
  `0 → 𝓞_K^×/𝓞_K^{×N} → H¹ → Cl(K)[N] → 0`. Integrality over this `S` says that the class comes
  from a unit. A canonical integral statement says that it is trivial for the canonical `N`-th root.
* If `gcd(N, h_K) = 1`, then `[D] = 0` follows from `N·[D] = 0`, but no canonical `N`-th root is
  produced. So even then `MUM-can` is not obtained.

## 2. Where EFiM's denominators come from

1. **Rationalised Picard categories.** EFiM rationalise commutative Picard categories so that
   diagrams commuting up to the sign `ε : π₀ → π₁` commute [P, section 2.3]. An integral version
   must track signs through graded lines, or state results up to an explicit sign, as the
   constitution allows.
2. **Chern categories with rational coefficients.** Intersection bundles `⟨P⟩` of integral
   polynomials are honest line bundles. But `ch` and `td` live in `CH(X)_ℚ`, and the
   Riemann–Roch distributions have "bounded denominators which depend on the denominators of the
   power series defining `ch` and `td` up to a finite order, bounded by the relative dimensions
   … plus one" [P, section 3, discussion of the Riemann–Roch distributions].
3. **The factorisation `f = p ∘ ι`, with `ι : X ↪ ℙⁿ_S` regular and `p : ℙⁿ_S → S`.**
   - The projective-bundle step (section 6 of [P]) uses `td(T_p)` up to degree `n + 1`. For example
     `n = 2` already brings `td₃ = c₁c₂/24` and `ch₃ = (c₁³ - 3c₁c₂ + 3c₃)/6`.
   - The closed-immersion step (sections 4–5 of [P]) reduces to the zero section of the normal
     bundle by the deformation to the normal cone, and so uses the projective completion
     `ℙ(N ⊕ 𝒪) → X`. Its relative Todd class and `td(N)^{-1}` bring further denominators.

   The composite is an isomorphism between objects that need only the denominator `12`. But it is
   assembled from ℚ-isomorphisms between intermediate ℚ-line bundles with denominators of the order
   of those of `td_{n+1}` (for `n = 3`, `td₄` has denominator `720`). No step in [P] shows that these
   intermediate denominators cancel at the level of **isomorphisms**, as opposed to classes. [P, D]
4. **The comparison with Deligne is by moduli.** EFiM show that their isomorphism agrees with
   Deligne's original one for smooth curves by comparing universal isomorphisms on `Pic^d` over
   `M_{g,n}` over `ℤ`, whose only global units are `±1` [P, comparison proposition, citing
   Moret-Bailly, Lemme 2.3.3]. For abelian schemes they state explicitly that they "do not know" an
   integral version of the formule clé compatible with base change [P, formule clé paragraph].

## 3. Complete intersections: integral up to sign

Let `X ⊂ ℙⁿ_S` be the zero scheme of a regular sequence of forms of degrees `d_1, …, d_{n-1}`. [D]

* `λ_π(𝒪_X)` is computed by the Koszul resolution. Each `λ_p(𝒪(-d))` on `ℙⁿ_S` is trivialised by
  monomial bases (Laurent / Čech model), so `λ_π(𝒪_X)` is canonically trivial up to sign.
* `ω_π = 𝒪(Σd_j - n - 1)|_X`. Deligne pairings of restrictions satisfy
  `⟨A|_X, B|_X⟩_{X/S} ≃ ⟨A, B, 𝒪(d_1), …, 𝒪(d_{n-1})⟩_{ℙⁿ/S}` by restriction to zero loci, and
  `⟨𝒪(1), …, 𝒪(1)⟩_{ℙⁿ_S/S}` is trivialised by a coordinate flag. So `⟨ω,ω⟩` is canonically
  trivial up to sign. So is `⟨c₂(T_π)⟩`, because
  `c(T_π) = (1+h)^{n+1}/∏(1+d_j h)` restricted to `X` is a polynomial in the pulled-back class `h`.
* The universal family lives over an open `U` of the affine space of coefficient tuples over `ℤ`.
  Flatness of relative dimension one fails only in codimension at least two, so
  `𝒪(U)^× = {±1}` (Hartogs) [D; codimension to be checked per family, as in the route memo,
  section 8].
  - The EFiM isomorphism is a ℚ-isomorphism between canonically trivialised lines, hence an element
    of `𝒪(U)^× ⊗ ℚ = 0` relative to the trivialisations.
  - It therefore equals the product of the trivialisations, up to sign after taking roots.
  - Pulling back gives an integral `λ(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ ⟨c₂(T_π)⟩` for every complete
    intersection with a given presentation, canonical up to sign.
  - For two presentations of the same `X/S`, both integral isomorphisms have the same `N`-th power
    up to sign, namely EFiM's `φ_N`. So they differ by an element of `μ_{2N}(S)`. Independence of
    the presentation is therefore automatic only where `μ_{2N}(S) = {±1}`, for example
    `S = Spec ℤ`.

**Remark.** Here all three lines are trivial. So the integral `MUM-can` for complete intersections
says nothing about the discriminant until `⟨c₂(T_π)⟩` is identified with the divisor of the
localised `c₂`, that is, with `(disc)`. That identification is obligation I2, a local theorem. For
plane curves it is the discriminant/conductor comparison [M: Saito; Eriksson, *Discriminants and
Artin conductors*].

## 4. General lci relative curves: possible integrality mechanisms

| Mechanism | Idea | Assessment |
|---|---|---|
| Riemann–Roch without denominators, sign-tracked | Replace `ch`/`td` by integral polynomials in Chern classes (Jouanolou) at the level of isomorphisms; graded lines for signs | Not developed in [P]. The closed-immersion step via Koszul complexes is plausibly integral. The projective-bundle steps (`ℙⁿ_S`, `ℙ(N⊕𝒪)`) carry the denominators. A research project, with no known statement to aim at beyond the expected one |
| Adams–Riemann–Roch / explicit denominators | Functorial Adams–Riemann–Roch (Eriksson's thesis; Rössler, who derives explicit denominators) | Cited in [P, introduction, "Relations to other works"], which notes regularity conditions (Eriksson) and hypotheses such as smoothness of the morphisms (Rössler). So not directly applicable to singular fibres. That ψ^k gives control only after inverting `k` is [M] |
| A-posteriori comparison | Show that the ℚ-isomorphism has an `N`-th root by comparison with an independently known integral isomorphism | Available only where such an isomorphism is known: moduli (route ii) or explicit families (route iii-a). Not general |

None of these is a short path. The cheapest experiment is to check, on paper, whether the
denominators of the projective-bundle step cancel at the level of isomorphisms for `n = 2` (plane
curves), where section 3 predicts integrality up to sign. A positive answer would identify the
cancellation mechanism. A negative answer would show that integrality in section 3 comes only from
rigidity.

## 5. Recommendation

1. **Do not start EFiM Lean infrastructure** (Chern categories, line distributions, deformation to
   the normal cone).
2. **Continue the route-independent Lean work** (CUBE-H: divisor insertion and the norm line;
   SERRE).
3. **Add the complete-intersection case to the route (iii-a) regressions** as the place where
   (i) and (iii) provably meet: integral up to sign, with content in I2.
4. **Owner decision (route memo, decision (c)).** Either accept for general `X` a ℚ-statement
   (canonical ℚ-isomorphism, class equation modulo bounded torsion) together with integral
   statements for explicit families, or fund the research problem "integral DRR in relative
   dimension one without moduli".
