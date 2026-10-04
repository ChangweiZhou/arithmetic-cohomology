# Moving-lemma feasibility audit for CUBE-class

**Status: paper-level audit, requested before any Lean work on the general CUBE extension.**
Evidence tags:
- **[D]** derived here;
- **[M]** recalled, to be checked;
- **[L]** already in Lean in this repository.

## 0. Verdict

1. **The exact theorem needed is the global moving lemma (GML) of section 1.**
   - A local-on-`S` version is easier, but **does not suffice** for class-level statements in
     `Pic 𝓞_K`, because classes do not glue (section 2).
   - It would suffice for isomorphism-level statements glued by canonical isomorphisms. That is
     the determinant-coherence machinery being built on the SERRE side.
2. **GML is true, with an elementary proof** (section 3), for `X → S = Spec 𝓞_K` projective and
   flat with one-dimensional fibres whose closed fibres have no embedded points (property `S₁`).
   This holds for regular arithmetic surfaces.
   - The proof uses Serre's theorems A and B on `X`, the projection formula for line bundles
     pulled back from `S`, and an elementary Chinese-remainder argument for primitive sections of
     projective `𝓞_K`-modules.
   - It does not use Bertini over `ℤ`, regularity of `X` beyond `S₁` fibres, or Weil reciprocity.
3. **GML alone does not give CUBE-class.** With GML, CUBE-class reduces (section 4) to:
   - **(a)** the two signs of horizontal CUBE: the negative sign is done [L]; the positive sign is
     done in norm form [L];
   - **(b)** multiplicativity of the finite-flat norm class on `Pic(D)`;
   - **(c)** compatibility of restriction to `D` with tensor products.

   (b) and (c) are exactly the inputs missing for the clean positive sign. They are therefore the
   critical path whatever happens with GML.
4. **Lean feasibility.** GML is **not cheap but not research**: several modules (section 5).
   - **The main missing ingredient was Serre vanishing on `X`**, uniform over all fibres. Global
     generation on `ℙᴺ` existed [L, `TwistGeneration`]. Vanishing for large twists was not in the
     repository when this audit was written.
   - **Update:** Serre B on `ℙᴺ` and the transport to `X` are now in Lean (section 5). GML step 1
     is available as `arithmeticCurve_eventually_globallyGenerated_H1_vanishing`.
   - **Recommended order:** (b) and (c) first (needed anyway), then Serre B on `ℙᴺ` and
     transport to `X`, then GML, then CUBE-class.

## 1. The exact statement needed

> **(GML) Global horizontal moving lemma.** Let `π : X → S = Spec 𝓞_K` be projective and flat,
> with one-dimensional fibres whose closed fibres are `S₁`. Then for every line bundle `L` on `X`
> there are effective relative Cartier divisors `H₁, H₂ ⊂ X`, finite and flat over `S` (i.e.
> `RelEffCartierDivisor π`), with `L ≅ 𝒪(H₁) ⊗ 𝒪(H₂)^{-1}`.

Here `𝒪(H)` is the inverse of the ideal sheaf of `H`, i.e. `twistUpUnit` in
`DRR/Divisor/PositiveTwist.lean` [L].

**Hypotheses.**
- The repository's `ProjectiveFlatRelativeCurve` does not assume regularity. GML needs closed
  fibres without embedded points (`S₁`), which holds when `X` is Cohen–Macaulay, e.g. regular. This
  must be added as a hypothesis.
- No hypothesis on the generic fibre beyond relative dimension one is needed.

## 2. Why the local version does not suffice at class level

Locally on `S` the moving lemma is easier: near a closed point `v`, only the finitely many components
of `X_v` have to be avoided, after removing finitely many other fibres. But class-level CUBE is a
statement in `Pic(𝓞_K)`, and local class equalities do not glue.

Suppose `x ∈ Pic(S)` restricts to `0` on `S' = S ∖ Σ'` and on `S'' = S ∖ Σ''`, with `Σ' ∩ Σ'' = ∅`.
Then `x` lies in `⟨[p] : p ∈ Σ'⟩ ∩ ⟨[q] : q ∈ Σ''⟩`. This intersection can be nonzero: if
`Cl(K) = ℤ/2` and `[p] = [q] ≠ 0`, it contains `[p]`. [D]

Gluing **isomorphisms** instead requires canonical isomorphisms and their coherence, i.e. the
SERRE-side machinery. This is precisely what the class-level plan avoids duplicating.

## 3. Proof of GML [D]

Fix an ample `A` on `X` (from the embedding `X ⊂ ℙᴺ_S`). Let `M := L ⊗ A^n` and also `A^n`, with
`n ≫ 0` chosen below. It suffices to find a section `s ∈ Γ(X, M)` whose divisor has **no vertical
component**, and likewise for `A^n`. Then `L ≅ 𝒪(div s) ⊗ 𝒪(div t)^{-1}`.

1. **Serre A and B on `X`.** For `n ≫ 0`, `M` is globally generated and `H¹(X, M) = 0`.
2. **Uniform restriction to fibres.**
   - The ideal of `X_v` is `𝔭_v 𝒪_X ≅ π^* 𝔭_v`, using flatness.
   - By the projection formula and flatness of `𝔭_v`:
     `H^q(X, M ⊗ π^*𝔭_v) = H^q(X, M) ⊗ 𝔭_v`.
   - Hence `Γ(X, M)/𝔭_v Γ(X, M) ≅ Γ(X_v, M_v)` for **every** `v` at once.
3. **Good fibres.** All but finitely many `X_v` are smooth, hence geometrically integral. There the
   divisor of `s` contains `X_v` iff `s ∈ 𝔭_v Γ`.
4. **Bad fibres** (finitely many: non-smooth, reducible or non-reduced).
   - Pick a closed point `z` on each irreducible component of `(X_v)_red`.
   - For `n ≫ 0`, `Γ(X_v, M_v) → ⊕_z M(z)` is surjective (Serre B on the curve `X_v`, finitely many
     `v`).
   - So there is `s_v ∈ Γ(X_v, M_v)` with `s_v(z) ≠ 0` for every `z`.
5. **Primitivity with congruences (Chinese remainder theorem).**
   - Write `Γ = Γ(X, M) ≅ 𝓞_K^{r-1} ⊕ I` (Steinitz), with `r ≥ 3` for `n ≫ 0`.
   - We need `s ≡ s_v mod 𝔭_v Γ` for the bad `v`, and `s ∉ 𝔭Γ` for every prime `𝔭`. Write
     `J = ∏_{bad} 𝔭_v`.
   - Choose the first free coordinate `a₁ ≠ 0` with the right residue mod `J`. Then choose `a₂` with
     the right residue mod `J` and `a₂ ∉ 𝔮` for each of the finitely many primes `𝔮 ∤ J` dividing
     `a₁`.
   - Every prime then misses `(a₁, a₂)`, or is a bad prime where `s ≡ s_v ≠ 0`.
6. **The divisor is horizontal, finite and flat.**
   - **Horizontal:** by steps 3–5, `D = div(s)` contains no fibre component.
   - **Finite:** `D` is proper over `S`, and each `D ∩ X_v = div(s|_{X_v})` is finite.
   - **Flat:** `s|_{X_v}` is a non-zero-divisor on the `S₁` fibre `X_v`, since it is nonzero at a
     point of each component. The local criterion of flatness for a Cartier divisor in an
     `S`-flat scheme then gives flatness. Equivalently, `𝒪_D` is `𝓞_K`-torsion-free.
   - **Cartier:** `s` is a non-zero-divisor, so `D` is an effective relative Cartier divisor.

**Not used:** Bertini over `ℤ`, regularity of `X` beyond `S₁` fibres, and Weil reciprocity. Weil
reciprocity would be needed only to construct the Deligne pairing as a line bundle independent of
choices, which is not needed at class level.

## 4. GML ⇒ CUBE-class, given (b) and (c) [D]

Write `B(L, M) = λ(L⊗M) λ(𝒪) λ(L)⁻¹ λ(M)⁻¹` (`crossB` [L]). It is symmetric, since
`L⊗M ≅ M⊗L`, and satisfies the formal cocycle identity
`B(L⊗L', M) = B(L, L'⊗M) · B(L', M) · B(L, L')⁻¹`.

Let `L ≅ 𝒪(H₁ - H₂)` by GML. Then
`B(L, M) = B(𝒪(H₁), M(-H₂)) · B(𝒪(-H₂), M) · c(H₁, H₂)`, where `c` does not depend on `M`.

* The negative sign gives `B(𝒪(-H₂), M) = N_{H₂}(M|_{H₂})⁻¹` [L, `crossB_twistDownUnit`].
* The positive sign in norm form [L, `crossB_twistUpUnit`] gives `B(𝒪(H₁), M(-H₂))` as a quotient of
  norms. Using (b) and (c), this equals `N_{H₁}(M|_{H₁}) · N_{H₁}(𝒪(-H₂)|_{H₁})`.

So `B(L, M) = N_{H₁}(M|_{H₁}) · N_{H₂}(M|_{H₂})⁻¹ · c'(H₁, H₂)`.
- **Linearity in `M`:** by (b) and (c), `M ↦ N_H(M|_H)` is a homomorphism `Pic(X) → Pic(𝓞_K)`.
- **Biadditivity:** follows from linearity in `M` and symmetry.
- **Identification with the Deligne pairing:** by its defining property `⟨𝒪(H), M⟩ = N_H(M|_H)`,
  extended bilinearly.

That is CUBE-class. The quadratic algebra in `Mumford/MumZero.lean` and `Lattice/DeligneRR.lean`
then gives VAR [L].

## 5. Lean feasibility

| Piece | Status | Estimate |
|---|---|---|
| (b) norm multiplicativity on `Pic(D)`, class level | **done** [L, `NormMultiplicative.modDet_tensor_mul`, via an ideal `J` meeting `R` and `Pic(B/J) = 0`] | — |
| (c) restriction to `D` commutes with `⊗` on line bundles, at the level of `H⁰(D, -)` | **done** [L, `PullbackChart`, `AffineChartSections`, `NormLineTensor.curveNormLine_tensor`; a canonical `B`-module isomorphism] | — |
| Serre B on `ℙᴺ_{𝓞_K}` for finitely presented sheaves, from the twist resolutions [L] and dimension shifting [L, `DimensionShift`] | **done** [L, `SerreVanishing.projective_twisted_Hq_vanishing`: `H^q(F(n)) = 0` for `q > 0`, `n ≥ d_{N-q} - N`] | — |
| Global generation of `F(n)` for **all** `n ≥ n₀` on `ℙᴺ` | **done** [L, `EventualGlobalGeneration`, from the existing construction] | — |
| GML step 1 on `X`: `L ⊗ 𝒪_X(n)` globally generated with `H¹ = 0` for all `n ≥ n₀`; one `n` for `L` and `𝒪_X` | **done** [L, `CurveSerreVanishing.arithmeticCurve_eventually_globallyGenerated_H1_vanishing`, `arithmeticCurve_exists_common_twist`] | — |
| Uniform fibre restriction (step 2): projection formula for `π^* 𝔭` | open | medium |
| Closed subscheme `div(s)` and its finite flatness | open | medium–large |
| Chinese-remainder primitivity (step 5) | open | small |
| Assembly of GML | open | medium |

**Total.** Several weeks of modules, none research-level. (b) and (c) are done, which seals the
clean positive sign `B(𝒪(D), N) = N_{D/S}(N|_D)` [L, `crossB_twistUpUnit_eq_normLine`]. Serre
vanishing on `X` (GML step 1) is now done. The remaining critical path is GML steps 2–6.

## 6. Recommendation

1. Next Lean work: (b) and (c). They seal the clean positive sign
   `B(𝒪(D), N) = N_{D/S}(N|_D)` and are reused verbatim by CUBE-class.
2. Then Serre B on `ℙᴺ` and its transport to `X`, then GML with an explicit `S₁`-fibre hypothesis.
3. Isomorphism-level CUBE stays with the shared determinant-coherence machinery, as agreed.
