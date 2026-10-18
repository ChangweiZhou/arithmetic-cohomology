# DRR Mumford route audit (S5-DRR-B, sections VIII and XII)

**Status: mathematical audit. Nothing here is machine checked** (no Lean toolchain in this session).
Evidence tags: **[P]** supplied preprint (arXiv 2509.05077v2, `DRR-arxiv.tex`, label given),
**[T]** `zhou_arithmetic_cohomology.tex`, **[S]** repository or Mathlib source,
**[D]** derived here, **[M]** recalled from the literature and only corroborated by web-search
snippets (the full papers could not be fetched: the egress policy blocks `arxiv.org`, `eudml.org`,
`numdam.org`, `semanticscholar.org` and the author's CNRS page). Every **[M]** item should be
re-checked against its source before anything depends on it.

> **Decision update (project owner, after review of commit `4a73e6b`).** See
> `docs/DRR_STAGE1_CONSTITUTION.md`, which is authoritative where it differs from this audit.
> 1. **Frozen target:** `λ_π(L)^{12} ≃ 𝒪(Δ_π) ⊗ ⟨ω_π,ω_π⟩ ⊗ ⟨L, L⊗ω_π^{-1}⟩^{6}`.
> 2. **Wording freeze.** The sentence "the uncorrected formula is false whenever a fibre is singular"
>    is withdrawn. The frozen statement is: *for the general arithmetic-surface setting, the formula
>    without `Δ_π` is not the correct theorem.* Case by case: smooth `π` gives `Δ_π = 0`; for regular
>    semistable singular fibres the correction is explicitly nonzero node by node ([T] F.03, D.20);
>    for arbitrary lci singular fibres the identification of the correction with the localised
>    `c₂(T_π)`, its multiplicities and its positivity are to be **proved**, not bundled into a
>    definition. Passages below that read more strongly are to be read in this weakened sense.
> 3. **`MumfordIso` is an interface, not a solution.** Stage 1 has not recovered DRR while `MUM-glob`
>    is open. `ℙ¹`, plane cubics and hyperelliptic curves are regressions and case studies.
> 4. **This thread stops here.** `MUM-glob` is a separate research round; the earlier prohibition on
>    the preprint's machinery is reopened for that round only (section 5).

## 0. Verdict

1. **For the general arithmetic-surface setting, the formula without `Δ_π` is not the correct theorem.**
   The S5-DRR-B prompt's M1 omits the correction. The correct statement is
   `λ_π(𝒪)^{12} ≅ ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)` (section 2). By case: `π` smooth gives `Δ_π = 0` (Deligne/Mumford);
   regular semistable singular fibres give an explicitly nonzero correction node by node (the project's
   own TeX, `F.03` and `D.20`: "not the reduced bad-prime divisor"); for arbitrary lci singular
   fibres the identification of the correction with localised `c₂(T_π)`, its multiplicities and its
   positivity are theorems still to be proved or imported explicitly. The correction is invisible to
   `VAR1` and to `VAR2`.
2. **"regular + flat + relative dimension one ⇒ lci" is true [M] but cannot be derived from the
   pinned Mathlib** (no regular local rings, no lci, no Koszul-regular immersions [S]). A separate
   structure carrying the lci data is required (section 3).
3. **No low-infrastructure proof of the constant 12 is known to me.** Every proof I can identify
   uses moduli-space rigidity or a K-theoretic deformation-to-the-normal-cone machine (section 5).
   M1 is isolated as a single named sublemma, stated with the discriminant. A structure `MumfordIso`
   (section 6) is an **interface** that lets the rest of DRR proceed; it is not an axiom and not the
   uncorrected statement, and **Stage 1 is not finished while it is merely assumed**.
4. Over `Spec 𝓞_K` the preprint's rational form of the theorem has **no class-level content**
   (`Pic(𝓞_K) ⊗ ℚ = 0`), see section 2.4. Integral statements must be stated in `Pic(𝓞_K) = Cl(K)`.

## 1. What the project currently assumes [S][T]

* `ProjectiveFlatRelativeCurve K` has fields `X, f, dimension, embedding, closed, overBase, flat,
  relDimOne` only (`Round4E/ProjectiveCurve.lean:84`). No regularity, integrality, reducedness,
  connectedness, Gorenstein or lci data. `relDimOne` is used by no theorem so far.
* The manuscript's setting ([T] lines 112–116): `f : X → S` projective flat, **`X` regular and
  integral**, generic fibre a smooth geometrically connected curve, **`f` Gorenstein** so that
  `ω = ω_{X/S}` is invertible; "regular semistable arithmetic surfaces satisfy this hypothesis";
  "no semistability assumption is used until a result explicitly asks for it". `F.03` (Mumford) is
  stated **for semistable `f`** with `𝒪(Δ_f)` and records "nonsemistable models ... local and
  archimedean anomaly must be supplied" ([T] line 751).
* The S5-DRR-B prompt states M1 without `Δ` and for "a regular/projective/flat arithmetic
  surface". That is the gap.

## 2. Why the uncorrected formula is not the correct general theorem

### 2.1 What [P] actually proves

* Theorem A: for `f` **flat, locally projective, lci**, an isomorphism of **ℚ-line bundles**
  `λ_f(E) ≅ ⟨ch(E)·td(T_f)⟩_{X/S}`, `T_f` the *virtual* tangent complex ([P] `thm:A`).
* The curve formula `λ_f(E)^{12} ≅ ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E⊗ω^{-1}⟩^{6} ⊗ ⟨c₂(E)⟩^{-12}` is stated for
  **smooth proper** `f` of relative dimension one ([P] `eq:DRRforcurvesgeneral`). It is built from
  `λ(𝒪)^{12} ≅ ⟨ω,ω⟩` (Mumford for `g ≥ 2`; Deligne's special constructions in his letter to Quillen,
  Appendix C, for `g = 0,1`), `λ(L-𝒪)^2 ≅ ⟨L,Lω^{-1}⟩`, and a definition of `⟨c₂(E)⟩`.
* For smooth `f` of relative dimension one `T_f` is a line bundle, so `c₂(T_f) = 0`. For an lci `f`
  that is not smooth, `td₂(T_f) = (c₁(T_f)^2 + c₂(T_f))/12` and `c₂(T_f)` is supported on the
  critical locus of the fibres. The relative-dimension-two analogue in [P] shows this term
  explicitly: smooth surfaces give `λ(𝒪)^{24} ≅ ⟨c₁(K)·c₂(Ω)⟩^{-1}`; in relative dimension 0 the
  discriminant appears as `(det π_*𝒪_T)^2 ≅ Δ_{T/S}`.

### 2.2 The corrected Mumford statement (the frozen target)

For `π : X → S` lci of relative dimension one (in particular `X` regular, section 3):

`λ_π(𝒪)^{12} ≅ ⟨ω,ω⟩ ⊗ ⟨c₂(T_π)⟩ =: ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)`. (M1c)

Here `𝒪(Δ_π)` is *defined* as the intersection line `⟨c₂(T_π)⟩` of the formalism of [P]; this
definition assumes no divisor, no multiplicities and no positivity. What is known or expected about it
is a list of **separate obligations**, none of which may be bundled into the definition:

| Id | Statement | Status |
|---|---|---|
| I0 | `π` smooth: `T_π` is a line bundle, `c₂(T_π) = 0`, `𝒪(Δ_π)` trivial | [P]: smooth case is Deligne's theorem |
| I1 | regular semistable: the correction is nonzero node by node; local reason `[T] D.20`: for `A = R[[x,y]]/(xy-π)` the map `Ω_{A/R} → ω` is injective with cokernel `k` of length one | `[T] F.03`, `D.20`; Mumford's `κ₁ = 12λ - δ` on `M̄_g` [M]; the local lemma is within reach, the global bookkeeping with residue degrees is not yet done |
| I2 | general lci: `𝒪(Δ_π) ≅ 𝒪(Σ_p δ_p [p])` with `δ_p` the length of the localised `c₂(Ω_{X/S})` at `p`, equal to `-Art_p(X/S)`; and `δ_p ≥ 0` | **to be proved or imported explicitly.** Saito's theorem on Deligne's discriminant (Duke 1988), Bloch's conductor formula, Ogg's formula for elliptic curves `v(Δ_min) = f + m - 1` [M]; search snippets corroborate existence of these results, the statements were not read. Not assumed here |

In the semistable elliptic case the algebraic Mumford map runs `⟨ω,ω⟩ → λ(𝒪)^{12}` (`1 ↦ Δ`) and vanishes to
order `v_p(Δ_min)` at each bad prime [D, section 2.3]; whether this direction and the vanishing pattern hold
in general is part of I2.

### 2.3 A consistency check in the semistable case: elliptic curves [D, M]

Let `π : X → S` be a relatively minimal, semistable, regular genus-one model with a section, `ℒ := π_*ω`. Then
`π_*𝒪 = 𝓞_K`, `R¹π_*𝒪 = ℒ^{-1}` (Serre duality; no torsion in the semistable case), so
`λ(𝒪) = ℒ`. Also `ω = π^*ℒ` has fibre degree 0, hence `⟨ω,ω⟩ = ⟨π^*ℒ, π^*ℒ⟩ = 𝒪`. The formula without
`Δ_π` would say `ℒ^{12} ≅ 𝒪`. The classical discriminant `Δ(E,ω_can) ∈ H⁰(S, ℒ^{⊗12})` vanishes at each
bad prime to order `v_p(Δ_min) ≥ 1`, so `ℒ^{12} ≅ 𝒪(Δ_min)` and the arithmetic degree is
`12 deg ℒ̄ = log N(𝔇_min) + (archimedean term)` (Faltings height of an elliptic curve). The formula
without `Δ_π` would force `[𝔇_min] = 1 ∈ Cl(K)` and zero finite contribution to the height. In this
case the canonical isomorphism over the smooth locus does not extend across a bad prime. This is a
check of the *semistable* case only; it says nothing about arbitrary lci singular fibres.

### 2.4 The rational statement is empty at class level over `Spec 𝓞_K` [D]

`Pic(𝓞_K) = Cl(K)` is finite, so `Pic(𝓞_K) ⊗ ℚ = 0`. In the Picard category of ℚ-line bundles on `Spec 𝓞_K`
all objects are isomorphic and `Isom` is a torsor under `𝓞_K^× ⊗ ℚ`. Hence [P] Theorem A, applied
to a single arithmetic surface, asserts existence of a canonical *point* of that torsor, not existence
of an isomorphism. Its content over `Spec 𝓞_K` is in functoriality, in metrics at infinity, and in
the local discriminants. **Integral statements must be formulated in `Pic(𝓞_K)` itself**, where the
equation `[λ(𝒪)]^{12} = [⟨ω,ω⟩]·[𝒪(Δ_π)]` is a genuine statement in a nontrivial finite group.

## 3. Is a regular flat surface lci?

Mathematically yes [M]. Locally `X ↪ 𝔸^n_S` (finite type); `𝔸^n_S` is regular; if `A → B` is a
surjection of regular local rings then `ker` is generated by part of a regular system of parameters
(Matsumura, Thm 14.2), so the immersion is Koszul-regular and `π` is lci. Then `L_{X/S}` is a
two-term complex of virtual rank one and `ω_π = det L_{X/S}` is invertible; the generic fibre is smooth
(characteristic 0). Fibres are Cohen–Macaulay (lci), so no embedded points.

In the pin [S]: no `IsRegularLocalRing`, no regular rings, no Koszul-regular immersion, no lci
morphism, no scheme-level cotangent complex; only `Algebra.Extension.cotangentComplex`
(`RingTheory/Extension/Cotangent/Basic.lean:62`) and weakly regular sequences. Therefore:

* **Do not claim "regular ⇒ lci" in Lean.** Introduce `LCIArithmeticSurface` as a **temporary formal
  refinement** *extending* the legacy structure (the mathematical object stays a regular projective flat
  arithmetic surface; eventually either prove that regular surfaces produce this structure or package the
  missing Mathlib bridge explicitly) with the exact local data: a finite affine cover with presentations
  `A_i = B[t₁..t_m]/(f₁..f_c)`, `f` a Koszul-regular sequence, `m - c = 1`, plus gluing. The
  Jacobian/conormal generator gives `ω_π|_{U_i}` (the Morrow comparison of [T]/the prompt, item III).
* Independence of the presentation (OMEGA1) is the content of homotopy invariance of the cotangent
  complex; Mathlib has `Algebra.Extension` machinery and the Jacobi–Zariski sequence
  (`Kaehler/JacobiZariski.lean`) but no comparison of two presentations as a canonical isomorphism of
  determinants. This is a real sublemma, not bookkeeping.
* Duality must **not** be a field of this structure.

Other hypotheses M1 needs: `H⁰(X,𝒪) = 𝓞_K` (follows from `X` integral and generic fibre geometrically
integral: `π_*𝒪` is a finite `𝓞_K`-algebra inside `H⁰(X_K,𝒪) = K`). Torsion in `H¹(X,𝒪)` occurs
exactly when some fibre has `h⁰(𝒪_{X_p}) > 1`, e.g. non-reduced multiple fibres; this is why `λ` is
defined through the perfect-complex determinant and not through `H⁰, H¹`.

## 4. What is formal and what is not

Assume the quadratic structure (`CUBE`: `b` biadditive) and Serre symmetry. Then [D]:

`q(ω^n) = n·q(ω) + C(n,2)·b(ω,ω) = C(n,2)·b(ω,ω)` (since `q(ω) = 0`),

so `λ(ω^n) = λ(𝒪) + C(n,2) b(ω,ω)`. Mumford's classical isomorphism
`λ(ω^n) ≅ λ(ω)^{6n²-6n+1}` ([P] `eq:Mumfordiso`), with `λ(ω) = λ(𝒪)`, has exponent
`6n(n-1) + 1 = 12·C(n,2) + 1`. Comparing: **M1 `⟺` `b(ω,ω) = 12 λ(𝒪)` `⟺` `λ(ω²) ≅ λ(𝒪)^{13}`.**

So the entire content of M1 is the single relation between `RΓ(X,ω^{⊗2})` and `RΓ(X,𝒪)`. The
number 12 is invisible to additivity, duality and the quadratic structure: it is the coefficient
`1/12 = B₂/2!` of `x²` in `td(x) = x/(1-e^{-x})`. M1 is also not an isomorphism of graded lines unless `g = 1`
(`12χ(𝒪) ≠ 0` against a degree-0 pairing line), which is why [P] works in the ungraded/rationalised
Picard category.

## 5. Routes A–D from the prompt, and alternatives

| Route | Needs | Verdict |
|---|---|---|
| **A. Deligne diagonal/determinant construction** | `X ×_S X`, flat base change for `π`, `𝒪(Δ)`, relative Atiyah sequences | I could not verify any elementary diagonal argument that produces the constant 12. The one place [P] discusses Deligne's proof of the smooth case, it rests on Mumford's isomorphism, itself obtained from GRR on moduli of curves and "subtle algebraic and topological features" of those spaces ([P] introduction, §6.1). Large infrastructure; **do not start** |
| **B. Restriction to relative Cartier divisors + normalization** | `G7` (divisors finite flat over `S`, norm functor) | Proves the **quadratic part** (cube, `⟨O(D),M⟩ = N_{D/S}(M|_D)`), which is needed for DP1/VAR1 anyway. It cannot reach M1: replacing `λ(L)` by `λ(L) ⊗ c` for every line bundle `L` on `X` (`c` a fixed line on `S`) preserves every divisor-sequence relation `λ(M) = λ(M(-D)) ⊗ det π_*(M|_D)` (one `λ` of a line bundle on each side) and the Serre symmetry, but multiplies the Mumford relation by `c^{12}` [D]. Not a route to M1 |
| **C. Embedding + regular-immersion DRR for `E = 𝒪_X`** | deformation to the normal cone in universal Chern categories, line distributions, projective-bundle formalism | This is the preprint's architecture. It was excluded for Stage-1 layers A–D; **reopened for the separate MUM-global round** (decision update 4): compare narrowly a relative-dimension-one specialisation of it, not the arbitrary-dimensional theory. A *specialised* version is feasible independently: complete intersections in `ℙ^N` have a **Koszul** resolution by sums of `𝒪(-d_I)`, which sidesteps the missing Hilbert syzygy theorem (S3B gives only partial resolutions with nonzero terminal kernel [S]). Then `λ(𝒪_X)` and `ω_X` (adjunction) are explicit and M1 reduces to identifying a unit governed by the discriminant of the defining forms [M]. Proves M1 for a *class* (plane curves first), not in general |
| **D. Cube characterization reducing to a base model** | universal families over `ℤ` (moduli stacks), rigidity `H⁰(ℳ,𝒪^×) = {±1}` | This is how [P] compares with Deligne (§6.1: universal isomorphisms on `Pic^d` over `ℳ_{g,n}` over `ℤ`, uniqueness up to `±1` from Moret-Bailly). Over one `Spec 𝓞_K` there is no rigidity (units `𝓞_K^×` act). **Not available** |
| **E. (new) Finite covers of `ℙ¹`; hyperelliptic first** | double-cover algebra `g_*𝒪_X = 𝒪 ⊕ L^{-1}`, `L² ≅ 𝒪(B)` | `λ(𝒪_X) = λ_{ℙ¹}(𝒪) ⊗ λ_{ℙ¹}(L^{-1})`, both explicit via `p1OKModel` and `projectiveCoefficient`; M1 becomes an identity with the discriminant of the branch divisor (explicit Mumford isomorphism for hyperelliptic curves: Kausz, Lockhart, de Jong [M]). Feasible case study for `g ≥ 2`; not general |
| **F. (new) Generic fibre + local lattice computation** | a canonical `K`-isomorphism on the generic fibre | Over a field the isomorphism is canonical only in families; fixing any `φ_K` reduces M1 to local valuations, but then existence of `φ_K` with `v_p(φ_K) = δ_p` for all `p` is exactly the class equation: no gain |
| **G. Tate/adelic central extension (Beilinson–Schechtman style)** | Tate vector spaces, 2-dimensional adeles | The constant `-2(6n²-6n+1)` is the Virasoro central charge of the `bc`-system of weight `n` [M]; local-to-global. **Excluded this round** (prompt: no 2D adeles) |

Ranking by missing infrastructure (case studies first, general routes after): **C-special (complete
intersections) < E (hyperelliptic) < G < A < full C ≈ D (not available).** None of the case studies is a
replacement for the general theorem.

**MUM-global research round (separate).** Its single question is: *how do we prove (MUM) for a general
regular arithmetic surface with the least new infrastructure?* The candidates to compare narrowly are
(i) a relative-dimension-one specialisation of Eriksson–Freixas i Montplet, (ii) a specialised
Deligne/Mumford construction, (iii) a new local–global determinant proof. Arbitrary-dimensional
line-distribution theory is not to be formalised automatically, but the one piece of machinery that may
prove the theorem is not forbidden.

## 6. The single missing sublemma, stated precisely

Let `π : X → S = Spec 𝓞_K` be an `LCIArithmeticSurface` with `X` integral, `H⁰(X,𝒪) = 𝓞_K`, and let
`P_𝒪` be the S4 finite projective model of `𝒪_X`.

**`MUM(X)` (class level; necessary, not sufficient).** `[λ(P_𝒪)]^{12} = [⟨ω_π,ω_π⟩] · [𝒪(Δ_π)]` in `Pic(𝓞_K)`, with
`⟨ω,ω⟩ := b(ω,ω)` the determinant cross-effect and `𝒪(Δ_π) := ⟨c₂(T_π)⟩` (section 2.2; identification
obligations I0–I2 are separate).

**`MUM-can` (canonical form; the actual endpoint).** There is a morphism `μ : ⟨ω,ω⟩ → λ(𝒪)^{12}` (or the
isomorphism `λ(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)`), compatible with base change and with the model comparisons,
which is an isomorphism for `π` smooth (Deligne/Mumford). This requires an **actual canonical
identification of the ambient `K`-lines** (a canonical generic-fibre isomorphism); equality of classes in
`Pic(𝓞_K)` does not supply it. Constructing that identification is part of `MUM-glob`.

**Decomposition.**
* `MUM-0` (formal): given `CUBE` and `SERRE`, `MUM(X) ⟺ [λ(ω²)] = [λ(𝒪)]^{13}·[𝒪(Δ_π)]` (section 4).
* `MUM-loc` (local, within reach): the node computation `[T] D.20` as a Lean lemma about
  `R[[x,y]]/(xy-π)` or its algebraic version: `coker(Ω_{A/R} → ω_{A/R})` has length one. This is the
  algebraic heart of "`Δ_f` counts nodes" and is independent of the global theorem.
* `MUM-id` (identification of the correction): obligations I1, I2 of section 2.2.
* `MUM-glob` (global, **the missing sublemma**): the class equation and, above all, the canonical
  generic-fibre identification. No proof from the existing machinery is known; known proofs are
  moduli/rigidity (Mumford, Deligne, Moret-Bailly) or K-theoretic (preprint).

**Interface only.** `structure MumfordIso (X) : Type` carrying the isomorphism object (not a `Prop` named for
the theorem, not an axiom) and a theorem
`drr_of_mumford (M : MumfordIso X) : ∀ L, λ(L)^12 ≅ ⟨ω,ω⟩ ⊗ ⟨L,Lω^{-1}⟩^6 ⊗ 𝒪(Δ_π)`
(which is exactly `VAR2 + M`) let the variation part and the geometric side proceed in parallel. They do
**not** finish Stage 1. Constructing `MumfordIso X` for general regular projective flat arithmetic surfaces
is the MUM-global round. `ℙ¹_{𝓞_K}` (smooth, `Δ = 0`, all terms explicit), plane curves/complete
intersections (route C-special) and hyperelliptic curves (route E) are regressions that exercise the
interface; they are not a replacement for the theorem.

## 7. Normalization cases (prompt IX)

* **`ℙ¹_{𝓞_K}`** (`g = 0`). `λ(𝒪) = 𝓞_K`, `ω = 𝒪(-2)`, `λ(ω) = (det H¹(𝒪(-2)))^{-1}`, `λ(ω²) = (det H¹(𝒪(-4)))^{-1}` of rank 3;
  all free, so M1 holds at class level with `Δ = 0` and the content is a unit (sign). Computable from
  `p1OKModel` [S]. With a base twist `L = 𝒪(n)⊗π^*M` the whole of VAR2 is verified by hand in
  `DRR_NORMALIZATION_AUDIT.md`, section 6.
* **`g = 1`.** Weierstrass cubic `X ⊂ ℙ²_{𝓞_K}` with a section: `ω = π^*ℒ`, M1 reads `ℒ^{12} ≅ 𝒪(Δ)` with
  `Δ` the Weierstrass discriminant (`Δ = -b₂²b₈ - 8b₄³ - 27b₆² + 9b₂b₄b₆`, `1728Δ = c₄³ - c₆²` [M]). The
  pieces are explicit: `0 → 𝒪(-3) → 𝒪 → 𝒪_X → 0` on `ℙ²`, `H¹(𝒪_X) ≅ H²(ℙ²,𝒪(-3))`, and Serre duality on `ℙ²`
  (the residue machinery of the `ℙ¹` stage is the model). This is the natural stretch fixture (a regression, not a substitute for the general theorem).
* **`g ≥ 2`.** A hyperelliptic fixture `y² = f(x)`, `deg f = 2g+2` (route E). No fixture exists in the repository [S].
* The proof must not use `g ≥ 2` unless the final theorem excludes low genus. The classical situation
  is `g ≥ 2` by moduli (Mumford) and `g = 0,1` by special constructions ([P] §6.1); any general
  argument has to cover `g = 0,1` as well.

## 8. Division of labor (decided by the project owner)

| Round | Content |
|---|---|
| **Sparkie** (algebraic) | project-local characteristic ideal of a finite torsion `𝓞_K`-module → `Det` → COHFORM → model independence → exact-sequence multiplicativity → `VAR1`/`VAR2` conditional on `CUBE`, `SERRE` |
| **Aristotle** (geometric) | `LCIArithmeticSurface` → `ω_π` (OMEGA1) → trace → Grothendieck duality (GD1/GD2) → local discriminant / node calculation (`MUM-loc`) |
| **MUM-global** (separate research round) | `MUM-glob` only, with the three candidates of section 5 compared narrowly |
| **Never** | the formula without `Δ_π` as the general theorem; duality as a structure field; a `Prop` named after the theorem; declaring DRR finished on the strength of `MumfordIso` |
