# MUM-global by generic-section descent

Branch `claude/mum-global-generic-section-20261004`, started from
`claude/mum-global-finite-cover-20261004` at `ba1c099`. Written 2026-10-05.

**Exit condition: PARTIAL SUCCESS. The unformalized remainder is listed exactly below.**

* **Mathematics.** The route closes. None of the four FAILURE statements is false (section 9):
  1. EFiM give an integral `N`-th power.
  2. Its target carries the same `⟨c₂(T_π)⟩` line.
  3. Its generic restriction is `μ_K^{⊗N}` up to an integral unit.
  4. Root descent holds.
* **Lean.** The whole integral descent is checked from explicit hypotheses:
  - root descent;
  - invertible lattices in `K`-lines, with tensor powers, tensor products, duals and orders of
    rational sections;
  - the criterion that the universal scalar must be a unit;
  - the descent theorem, which outputs an actual `𝓞_K`-linear isomorphism;
  - the `𝒪(-Δ)` order bookkeeping.

  It has 38 axiom receipts (`RequestProject/Mumford/GenericSectionAudit.lean`), all within
  `propext`, `Classical.choice`, `Quot.sound`. Nothing is assumed: no `MumfordIso`, no user axiom,
  no `sorry`.
* **Not formalized.** Four things, each a hypothesis of
  `ArithCoh.Mumford.mumford_generic_section_descent`:
  - three external theorems, (E-A) EFiM's integral power theorem, (E-C) EFiM's comparison with
    Deligne, and (E-G) Deligne's smooth isomorphism;
  - the line-level geometric constructions (`λ`, `⟨ω,ω⟩` and `⟨c₂(T_π)⟩` as `𝓞_K`-lattices in
    their canonical `K`-lines).

  **The generic smooth Deligne theorem is not the only unformalized input:** (E-A) is also
  external. (E-C) and (E-G) concern smooth curves only. (E-A) is a published theorem about the
  arithmetic surface itself: the `N`-th power of MUM, from an lci Riemann–Roch.
* `docs/MUM_GLOBAL_COMPLETION_2026-10-04.md` is **not** written, because no checked construction of
  the geometric isomorphism exists. **Stage 1 is not complete.**

**Sources.**
* arXiv was unreachable. `curl https://arxiv.org/pdf/2509.05077v2` was refused by the organization
  egress policy (`CONNECT tunnel failed, response 403`). Per the proxy policy it was not retried or
  routed around.
* The analysis uses the local TeX source of arXiv:2509.05077, `DRR-arxiv.tex` (3420 lines). This is
  the copy read for `docs/D1_EFIM_INTEGRALITY_ANALYSIS_2026-10-04.md`. "Line n" below refers to that
  file.
* Deligne's *Le déterminant de la cohomologie* and Moret-Bailly's lemma were not available. Their
  content is taken from EFiM's restatement and is tagged **[M]**: per constitution section 7, it
  must be re-checked against the originals before Stage 1 depends on it.

## 1. Root-descent lemma

**Statement.** Let `R` be a Dedekind domain with fraction field `K`. Let `L` be an invertible
`R`-lattice in a `K`-line `V`, and let `s ∈ V ∖ 0`. If `s^{⊗N}` generates `L^{⊗N}` for some
`N ≥ 1`, then `s` generates `L`. No class-number hypothesis is needed.

**Proof.**
1. Write `L = J · s`, with `J` the coefficient fractional ideal.
2. Then `L^{⊗N} = J^N · s^{⊗N}`.
3. Set `ord_v(s) := -ord_v(J)`, the order of `s` as a rational section of `L`.
4. Then `N · ord_v(s) = ord_v(s^{⊗N}) = 0` for every `v`.
5. So `ord_v(s) = 0` for every `v`, hence `J = 1` and `L = R s`.

The group of fractional ideals is free on the height-one primes, so it is torsion-free.

| Form | Lean (`ArithCoh.Mumford`) |
|---|---|
| (A) fractional ideals: `J^N = 1 ⇒ J = 1` | `nthPower_lattice_eq_one_implies_lattice_eq_one`, `eq_of_pow_eq_pow` |
| specified root: `I^N = (a^N) ⇒ I = (a)` | `eq_spanSingleton_of_pow_eq_spanSingleton_pow` |
| lines, via orders | `sectionOrd_powLattice` (`ord(s^{⊗n}) = n·ord(s)`), `sectionOrd_eq_zero_of_tensorPower`, `eq_span_iff_forall_sectionOrd_eq_zero` |
| lines, required endpoints | `tensorPower_generator_descends`, `rationalSection_integral_of_tensorPower_integral` (up to a unit of `R`), `powLattice_injective` |
| (B) local: `x^N ∈ R^× ⇒ x ∈ R^×` for any integrally closed `R` | `exists_unit_eq_of_pow_eq_unit` (`x`, `x⁻¹` are roots of monic `X^N - u^{±1}`) |
| the isomorphism `L ≃ R`, `s ↦ 1` | `latticeEquivOfGenerator`, `latticeEquivOfGenerator_self` |

**Why the `H¹(μ_N)` / class-group objection disappears.**

`H¹_fppf(Spec R, μ_N)` sits in the exact sequence
`0 → R^×/R^{×N} → H¹(R, μ_N) → Cl(R)[N] → 0`.

* A class is a pair `(I, b)` with `I^N = (b)`, modulo `(I, b) ~ (aI, a^N b)`.
* Torsion in `Cl(R)` means some `I` has `I^N` principal while `I` is not. So **in `Pic`**, a line
  with trivial `N`-th power need not be trivial.
* That is not the question here. The question is whether a **given** rational section `s`, whose
  `N`-th power is a generator, is itself a generator. The pair (`L`, trivialization `s^{⊗N}`)
  defines a class in `H¹(R, μ_N)`. Its restriction to `H¹(K, μ_N) = K^×/K^{×N}` is trivial,
  because `s` is a specified generic root.
* The restriction map `H¹(R, μ_N) → H¹(K, μ_N)` is injective. If `b = a^N`, then
  `(a⁻¹I)^N = (1)`, so `a⁻¹I = R` by (A).

Lean makes the location of the obstruction explicit. `exists_generator_iff_exists_generic_root`:
if `I^N = (b)`, then `I` is principal iff `b ∈ R^× · K^{×N}`. The `Cl[N]`-component is detected
by the generic Kummer class of `b`. The argument never passes through `Pic`, and no `N`-th root is
extracted anywhere.

## 2. Generic smooth Mumford section `μ_K`

**Theorem (Deligne).** Restated by EFiM at lines 2683–2703. Original: *Le déterminant de la
cohomologie*, and the letter to Quillen, Appendice C. **[M]**

Let `f : C → S` be smooth and proper of relative dimension one, with geometrically connected fibres
of genus `g`, over an arbitrary base `S`. There is a canonical isomorphism of line bundles
`μ_{C/S} : λ_f(𝒪_C)^{⊗12} ≃ ⟨ω_{C/S}, ω_{C/S}⟩`.

* **Category.** Smooth proper genus-`g` curves with geometrically connected fibres, over all
  schemes. Morphisms are cartesian squares.
* **Functoriality.** Compatible with arbitrary base change.
* **Construction.** It is item (1) of Deligne's DRR for curves (eq. `DRRforcurvesgeneral`,
  line 2687). For `g ≥ 2` it is "a reformulation of Mumford's isomorphism" (line 2703; Mumford's
  isomorphism is eq. `Mumfordiso`, line 47). For `g = 0, 1`, Deligne gives special constructions.
* **Sign.** The construction goes through moduli, whose global units over `ℤ` are `±1`. We use
  `μ_K` only up to sign, and its square is canonical. EFiM's comparison removes the sign by an
  extra squaring (line 2720). The descent needs the universal scalar only to be a unit (section 6),
  and `±1` are units. The integral isomorphism of section 7 is the restriction of `μ_K`, so it
  inherits exactly `μ_K`'s normalisation: canonical up to that sign.

**Reconciliation with the frozen conventions** (constitution, section 1).

| Item | Project convention | EFiM |
|---|---|---|
| determinant of the cohomology | `λ_π(L) = det Rπ_*L`, with `λ(P•) = det P⁰ ⊗ (det P¹)^∨` | `λ_f(E) = det Rf_*E` (line 54) |
| relative dualizing sheaf | `ω_π = det T_π^∨` | `ω_{X/Y} = (det T_f)^∨` (line 2522) |
| Deligne pairing | norm convention `⟨𝒪(D), M⟩ = N_{D/S}(M\|_D)` | Elkik's intersection bundle `⟨c₁(L)c₁(M)⟩`. Elkik's and Deligne's `c₂` bundles are canonically isomorphic (EFW Thm 3.22, cited at line 2703). |
| discriminant line | `𝒪(Δ_π) := ⟨c₂(T_π)⟩` | the same Elkik bundle of the lci virtual tangent bundle |

For smooth `f`, `T_f = ω^∨` is a line bundle, so `⟨c₂(T_f)⟩ ≅ 𝒪` canonically. This is the frozen
"smooth `π` gives `Δ_π = 0`".

**Construction of `μ_K`.**
* Apply the theorem to `X_K → Spec K`. It is smooth and geometrically connected by the frozen
  Stage-1 scope.
* `λ`, `⟨ω,ω⟩` and `⟨c₂(T_π)⟩` commute with the flat base change `Spec K → Spec 𝓞_K`. So
  `(M_X)_K = M_{X_K}`.
* `μ_K := μ_{X_K/K}`, composed with the canonical trivialization of `⟨c₂(T)⟩_K`, is a
  trivialization of `(M_X)_K`, where `M_X = λ^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ 𝒪(-Δ)`.

## 3. Exact specialised EFiM statement

**Theorem A** (line 131), characterised by Theorem `DRR-det-coh` (line 2347). For `f : X → S` flat,
surjective, locally projective, lci of relative dimension `n` over a quasi-compact `S`, there is a
canonical isomorphism of `ℚ`-line bundles `λ_f(E) ≃ ⟨ch(E)·td(T_f)⟩_{X/S}`. It is:
* compatible with base change;
* of bounded denominators;
* characterised by compatibility with regular closed immersions.

Uniqueness is proved by reduction to `ℙᴺ_ℤ`, whose units are `±1` (line 2384). It is moduli-free.

**Hypotheses for a regular projective flat arithmetic surface `π : X → S = Spec 𝓞_K`** (Part VIII).

| Hypothesis | Why it holds |
|---|---|
| quasi-compact base | `S` is affine. |
| flat, surjective | Flat and proper with `X ≠ ∅`, so the image is open and closed; `S` is connected. |
| locally projective | `π` is projective. |
| lci | `X ↪ ℙᴺ_S` is a closed immersion of regular schemes, hence a regular immersion: a regular quotient of a regular local ring is cut out by a regular sequence (Stacks 00NR). `ℙᴺ_S → S` is smooth. |
| condition `(C₁)` (line ~315) | Pure relative dimension one. |

**Specialisation `E = 𝒪_X`.**
* `td₂ = (c₁² + c₂)/12`, and `c₁(T_π) = -c₁(ω)`.
* So Theorem A gives, in `Pic(S)_ℚ`,
  `Φ : λ_π(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ ⟨c₂(T_π)⟩ = ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)`.

**Part VIII answer.** EFiM's target uses the intrinsic `⟨c₂(T_π)⟩` of the lci virtual tangent
bundle. This is the frozen `𝒪(Δ_π)`, and regular arithmetic surfaces satisfy the hypotheses.
Nothing in the route is specific to semistable fibres. The semistable case is therefore not held
hostage to the general one; it is the regression of section 8.

**Q1. An integral `Φ_N`, including `Δ`? Yes.**
* By bounded denominators (lines 497, 757, 769, 835), there is `N ≥ 1` such that `Φ^N` is an
  isomorphism of honest line bundles `M_X^{⊗N} ≃ 𝒪_S`. Its target contains `⟨c₂(T_π)⟩` exactly.
* `Pic(S)_ℚ` is strictly commutative with `π₁ = 𝒪(S)^× ⊗ ℚ` (lines 421–428). So `Φ_N` is
  determined up to torsion units of `𝓞_K`, i.e. roots of unity. They are units, so this is harmless
  (section 7).

**Q3. Base change? Yes**, by Theorem `DRR-det-coh`.

**Q4. Generic restriction.** Restricting along `Spec K → S` gives
`Φ_{N,K} = R_{X_K/K}(𝒪)^{12N}`, EFiM's isomorphism for the smooth curve `X_K/K`.
* The base change is Tor-independent because `π` is flat.
* `⟨c₂(T)⟩_K` is canonically trivial.

## 4. The bounded denominator `N`

**Q2.**
* `N` exists. It is uniform under base change by definition: line 769 requires `ν^N` to be "an
  isomorphism of functors … compatible with base change".
* It is bounded by the denominators of `ch` and `td` up to order (relative dimension + 1) (lines 835
  and 910). So it depends on `π` only through the relative dimensions of the factorisations used.
* A remark in the source after Theorem A, commented out, says `N` "depends only on the morphism"
  and "may be chosen uniformly after arbitrary base change".
* No explicit `N` is extracted, and none is needed: root descent applies to every `N ≥ 1`
  (`hN : N ≠ 0` is the only hypothesis on `N` in Lean).

## 5. Generic comparison

**Q5. Exact, up to a root of unity.**

Proposition `comparison-with-Deligne` (line 2707): for smooth projective curves over a
quasi-compact base, the isomorphism of Theorem A coincides with Deligne's DRR (eq.
`DRRforcurvesgeneral`) as isomorphisms of `ℚ`-line bundles.

For `E = 𝒪`, Deligne's DRR is item (1), `μ`, composed with the canonical trivializations
`⟨𝒪, ω^{-1}⟩ ≅ 𝒪` and `⟨c₂(𝒪)⟩ ≅ 𝒪`. Hence
`Φ_{N,K} = ζ · μ_K^{⊗N}`, with `ζ` torsion in `K^×`.

**EFiM's proof** (lines 2711–2721):
1. Reduce to line bundles, and fpqc-locally to `(g, n)`-marked families.
2. Pass to the universal family over `Pic^d(𝒞/ℳ_{g,n})` over `ℤ`.
3. The ratio is an invertible function that descends to `ℳ_{g,n}`.
4. Its global units over `ℤ` are `{±1}`, by Moret-Bailly, Lemme 2.3.3 for `g ≥ 1` **[M]**, and by
   `ℳ_{0,3} ≅ Spec ℤ` for `g = 0`.
5. An extra square removes the sign.

## 6. The benchmark scalar

**Part V.** Let `c := Φ_{N,K} / μ_K^{⊗N} ∈ K^×`. Exactly one property of `c` is needed: **`c` is a
unit of `𝓞_K`.**

`integral_iff_spanSingleton_eq_one` (Lean): given an integral `Φ_N = c μ^{⊗N}`, `μ` maps `L₁` onto
`L₂` **iff `(c) = (1)`**.
* A factor such as a prime `p` changes the vertical valuations, and the descent then fails.
* The audit file checks two regressions: `2` is not a unit of `ℤ`, so the descent fails; `-1` is a
  unit, so the sign is harmless.
* With section 5, `c = ζ`, a root of unity. Up to the sign of `μ_K`, `c` is `±1`.

**Q6. Does functoriality plus one benchmark fix `c`? No.**

1. **Functoriality makes `c` a natural unit.** For every smooth genus-`g` family `C → T`, the ratio
   `c(C/T) ∈ 𝒪(T)^×` of the two base-change-compatible isomorphisms is compatible with pullback.
2. **At places of good reduction this is enough.** There `c(X_K)` is the pullback of
   `c(X_{𝒪_v}/𝒪_v) ∈ 𝒪_v^×`.
3. **At a place of bad reduction it is not.**
   - A natural unit can be non-constant along a family, for example a power of the discriminant on
     `T = Spec 𝓞_K[t, 1/disc(t)]`. Then it has non-zero valuation at a point of bad reduction.
   - Every family joining `X_K` to a benchmark curve of good reduction crosses degenerate fibres.
     Knowing that `c` stays a unit across them is MUM at the singular fibres, the circularity found
     in round 1.
   - So a benchmark value can be transported only if natural units are **constant**.
4. **Constancy is the moduli input.** By Yoneda, a natural unit on smooth genus-`g` curves is a
   global unit of `ℳ_g`. Constancy is therefore the statement `Γ(ℳ_{g,n}/ℤ, 𝒪^×) = {±1}`, which is
   the input of EFiM's comparison.

So the scalar is fixed by (E-C), and the needed input concerns **smooth curves only**:
* no singular fibre;
* no `Δ`;
* no comparison of two arithmetic MUM statements.

We looked for a moduli-free proof of this smooth rigidity statement and found none. This is not
concluded merely because EFiM use moduli; it is the reason given in item 3.

## 7. Integral descent

**Part VI.** `ArithCoh.Mumford.mumford_generic_section_descent` (`GlobalMumford.lean`).

*Inputs:*
* `K`-lines `V₁, V₂` with invertible lattices `L₁, L₂` (`IsLineLattice`);
* a `K`-isomorphism `μ : V₁ ≃ V₂`;
* `N ≠ 0` and a unit `u` of `R` such that `u · μ^{⊗N}` carries `L₁^{⊗N}` onto `L₂^{⊗N}`.

*Output:* `μ(L₁) = L₂`, and with it the actual `R`-linear isomorphism
`mumfordLatticeEquiv : L₁ ≃ₗ[R] L₂`, which is `μ` on elements.

**Instantiation.**

| Lean | Geometric meaning |
|---|---|
| `L₁` | `λ_π(𝒪)^{⊗12}`, an `IsLineLattice` (`IsLineLattice.powLattice`) |
| `L₂` | `⟨ω,ω⟩ ⊗ 𝒪(Δ_π)` (`IsLineLattice.tensorLattice`) |
| `μ` | `μ_K` (E-G) |
| `u` | `ζ` (E-A + E-C) |
| `hΦ` | `Φ_N` (E-A) |

*Output:* `μ_K` extends to `λ_π(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)`. This is MUM as an isomorphism of
`𝓞_K`-modules, not a class equality.

**The equivalent `M_X` form.**
* `mumfordSection_generates`: `μ_K` generates `M_X`.
* `mumfordTrivialization`: `M_X ≃ₗ[R] R`, sending `μ_K ↦ 1`.

**Canonicity.** The isomorphism is the restriction of `μ_K`, so it does not depend on `N` or `Φ_N`;
`Φ_N` only certifies integrality. It is canonical exactly as `μ_K` is: up to the sign of section 2.
It commutes with base change wherever `μ_K` and the lattices do.

**What the hypotheses still need from geometry.** Each line must be realised as an invertible
`𝓞_K`-lattice in its canonical `K`-line. The bridges `isLineLattice_of_isLattice` (Mathlib's
`Submodule.IsLattice`) and `isLineLattice_detIdeal` (the class-level determinant layer's
`detIdeal`) show that any such realisation lands in `IsLineLattice`. The realisations themselves
are Part IX; see section 10.

## 8. Node regression

Take the node `xy = π^e` at a closed point `z` over `v`, with `f_z = [k(z) : k(v)]`.

**Paper-level computation of `c₂(T_π)` at the node.**
1. `T_π = [T_ℙ|_X → N_{X/ℙ}]`, and `T¹ = coker = Ext¹(Ω, 𝒪) = 𝒪/(x, y) ≅ R/(π^e)`.
2. `Θ = Hom(Ω, 𝒪) ≅ ω^∨`. Both are reflexive of rank one on the normal surface, and they agree off
   `z`.
3. So `[T_π] = [ω^∨] - [T¹]` in `K₀`.
4. `c₂(T_π) = -c₂(T¹) = length(T¹)·[z] = e·[z]`.
5. Hence the contribution of `z` to `𝒪(Δ)` is `e · f_z · [v]`.

**Lean, lengths:**
* `nodeDefect_length`: for `e = 1`, `coker(Ω → ω) ≅ R/(π)` has length `1`.
* `nodeDefect_length_thickness`: length `e · [S/(t) : k]`.
* `semistable_defect_length`: total length `Σ_z e_z f_z`.
* `nodeDefect_length_dvr`: length `e` over a DVR.

**Lean, orders:**
* `sectionOrd_divisorLine`: the canonical section of `𝒪(Δ)` has order `δ_v`.
* `discriminant_node_order`: order `Σ_z e_z f_z` at `v` and `0` elsewhere. For one rational node
  with `e = 1`, the order is `1`: one copy of the prime.
* `sectionOrd_mumford_correction`: in `M' ⊗ 𝒪(Δ)^∨`, with `M' = λ^{12} ⊗ ⟨ω,ω⟩^{-1}`,
  `ord_v(μ ⊗ 1_Δ^∨) = ord_v(μ) - δ_v`.
* `sectionOrd_mumford_correction_eq_zero_iff`: hence MUM holds at `v` iff the generic section has
  order `δ_v` before the `𝒪(-Δ)` correction, and then order `0` after it.

**Additivity** in `e` (`length_quotient_pow`) and in the residue degree
(`length_eq_finrank_residue`) holds on the length side. On the order side it holds by
`count_divisorIdeal`.

**Consistency check.** An elliptic curve with multiplicative reduction `I_n`:
* regular model: `n` nodes with `e = 1`;
* minimal Weierstrass model: one node with `e = n`;
* both give `δ_v = n = ord_v(Δ_min)`.

A regular model has `e = 1` at every split node.

**Still open.** Identifying the actual fibres with these local models (étale-local coordinates) and
the general lci `−Art` identification. Both are unchanged from the status table.

## 9. Exit condition

**FAILURE list.**

| # | Statement | Verdict | Where |
|---|---|---|---|
| 1 | EFiM give an integral `N`-th power. | **True** | section 3, Q1; bounded denominators |
| 2 | It has the same `Δ`/`c₂` line. | **True** | section 3; Part VIII |
| 3 | The generic restriction is `μ_K^N` up to an integral unit. | **True**, the unit being a root of unity | section 5 |
| 4 | Root descent holds. | **True, checked in Lean** | section 1 |

**External inputs, isolated exactly.**

| Input | Statement | Concerns | Enters Lean as |
|---|---|---|---|
| **(E-A)** | EFiM Theorem A / `DRR-det-coh` for `π`, with `E = 𝒪`: an integral `Φ_N : M_X^{⊗N} ≃ 𝒪_S`, compatible with base change | the arithmetic surface, including singular fibres | `hΦ` |
| **(E-C)** | Proposition `comparison-with-Deligne`: `Φ_{N,K} = ζ μ_K^{⊗N}`. Uses `Γ(ℳ_{g,n}/ℤ, 𝒪^×) = ±1` **[M]**. | smooth curves only | the shape `u • μ^{⊗N}` of `hΦ` |
| **(E-G)** | Deligne/Mumford `μ_{C/S} : λ(𝒪)^{12} ≃ ⟨ω,ω⟩` for smooth families **[M]** | smooth curves only | `μ` |
| **(L)** | `λ`, `⟨ω,ω⟩`, `⟨c₂(T_π)⟩` realised as invertible lattices in their canonical `K`-lines, with the generic identifications | line-level infrastructure, Part IX | `h₁`, `h₂` |

(E-C) and (E-G) together are the "smooth generic normalisation". (E-A) is the `N`-th power of MUM,
supplied by an lci Riemann–Roch. It is a published theorem, not an assumed integral MUM. The descent
removes `N` without any class-group condition.

## 10. Part IX: line-level engineering

| Item | Status |
|---|---|
| 3. tensor powers and duals | **Done**, lattice level: `powLattice`, `tensorLattice`, `dualLattice`, with `(J s)^{⊗n} = J^n s^{⊗n}`, `(I s) ⊗ (J t) = IJ (s ⊗ t)`, `(J s)^∨ = J⁻¹ s^∨`, and orders multiplying, adding and negating accordingly. |
| object | **Done**: a line is an invertible `𝓞_K`-lattice in its `K`-line (`IsLineLattice`), bridged to `Submodule.IsLattice`. `divisorLine` gives `𝒪_S(D)`. |
| 1, 2. determinant line of a two-term complex, and the canonical isomorphism for quasi-isomorphisms | Not started here. This is Sparkie's S6 obligation 2 (`docs/S6_FINITE_MODEL_SERRE_2026-10-05.md` on `iteration-10-sparkie-s6-serre-lambda` at `1f175aa`), so it is not duplicated. Interface: `isLineLattice_detIdeal` shows that `detIdeal b Λ` (`DRR/Lattice.lean`) is the coefficient ideal of `⋀^{top} Λ` in the frame `b.det`. Sparkie's line `det P⁰ ⊗ (det P¹)^∨` lands in `IsLineLattice` with coefficient ideal `detIdeal(P⁰) · detIdeal(P¹)⁻¹`. |
| 4. Deligne pairing line | Not started. Class-level CUBE-H and the norm line `curveNormLine` exist. The lattice version needs the norm `N_{D/S}` as a map of lattices. |
| 5. the `c₂`/`Δ` line | Lattice side done (`divisorLine`). Its identification with `⟨c₂(T_π)⟩` is the I2-type local theorem of section 8. |
| 6. canonical generic identification | Not started. It is (E-G) composed with flat base change. |

## 11. Lean index

All files are under `RequestProject/Mumford/`, namespace `ArithCoh.Mumford`.

| File | Contents |
|---|---|
| `RootDescent.lean` | fractional-ideal and local root descent; `exists_generator_iff_exists_generic_root` |
| `GenericLine.lean` | `lineSpan`, `IsLineLattice`, `powLattice`, `tensorLattice`, `dualLattice`, `sectionOrd`, `divisorLine`, the descent theorems, `latticeEquivOfGenerator` |
| `GlobalMumford.lean` | `integral_iff_spanSingleton_eq_one`, `mumford_generic_section_descent`, `mumfordLatticeEquiv`, `mumfordTrivialization`, `sectionOrd_mumford_correction`, `discriminant_node_order`, `isLineLattice_detIdeal` |
| `GenericSectionAudit.lean` | 38 `#print axioms` receipts and the scalar regressions |

The round-1 finite-cover audit (`FiniteCoverTransport.lean`,
`docs/MUM_FINITE_COVER_TRANSPORT_2026-10-04.md`) is kept unchanged. Its negative conclusion stands:
finite-cover transport to `ℙ¹` is circular in degree `≥ 3`.
