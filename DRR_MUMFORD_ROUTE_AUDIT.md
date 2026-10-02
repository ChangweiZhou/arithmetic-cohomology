# DRR Mumford route audit (S5-DRR-B, sections VIII and XII)

**Status: mathematical audit. Nothing here is machine checked** (no Lean toolchain in this session).
Evidence tags: **[P]** supplied preprint (arXiv 2509.05077v2, `DRR-arxiv.tex`, label given),
**[T]** `zhou_arithmetic_cohomology.tex`, **[S]** repository or Mathlib source,
**[D]** derived here, **[M]** recalled from the literature and only corroborated by web-search
snippets (the full papers could not be fetched: the egress policy blocks `arxiv.org`, `eudml.org`,
`numdam.org`, `semanticscholar.org` and the author's CNRS page). Every **[M]** item should be
re-checked against its source before anything depends on it.

## 0. Verdict

1. **M1 as stated in the S5-DRR-B prompt is true only for smooth `π`.** For a regular arithmetic
   surface with a singular fibre the canonical Mumford map has a zero along the discriminant and the
   correct statement is `λ_π(𝒪)^{12} ≅ ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)` with `Δ_π ≥ 0` supported on the bad primes
   (section 2). The project's own TeX already says this (`F.03`, `𝒪(Δ_f)`, "not the reduced
   bad-prime divisor"). The correction is invisible to `VAR1` and to `VAR2`.
2. **"regular + flat + relative dimension one ⇒ lci" is true [M] but cannot be derived from the
   pinned Mathlib** (no regular local rings, no lci, no Koszul-regular immersions [S]). A separate
   structure carrying the lci data is required (section 3).
3. **No low-infrastructure proof of the constant 12 is known to me.** Every proof I can identify
   uses moduli-space rigidity or a K-theoretic deformation-to-the-normal-cone machine (section 5).
   M1 should be isolated as a single named sublemma, stated with the discriminant, and carried as an
   explicit hypothesis object, never as an axiom and never in its uncorrected form.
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

## 2. Where the uncorrected formula fails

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

### 2.2 The corrected Mumford statement

For `π : X → S` lci of relative dimension one (in particular `X` regular, section 3):

`λ_π(𝒪)^{12} ≅ ⟨ω,ω⟩ ⊗ ⟨c₂(T_π)⟩ =: ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)`,  `Δ_π = Σ_p δ_p [p]`, `δ_p ≥ 0`. (M1c)

* Smooth locus: `δ_p = 0`. This is exactly Deligne's/Mumford's isomorphism there.
* Regular semistable: `δ_p` = number of nodes of the fibre counted with residue degrees; the local
  reason is `[T] D.20`: for `A = R[[x,y]]/(xy-π)` the map `Ω_{A/R} → ω` is injective with cokernel
  `k` of length one, so the cotangent defect has length one per node.
  Matches `[T] F.03` and Mumford's `κ₁ = 12λ - δ` on `M̄_g` [M].
* General regular `X`: `δ_p = -Art_p(X/S)` (Artin conductor), Saito's theorem on Deligne's
  discriminant ("Conductor, discriminant, and the Noether formula of arithmetic surfaces", Duke 1988)
  and Bloch's conductor formula `-Art = deg c₂(Ω)_{loc}` [M]. For the minimal regular model of an
  elliptic curve this is Ogg's formula `v(Δ_min) = f + m - 1` [M]. (Search snippets corroborate
  Saito's theorem and Ogg's formula; the exact statements were not read.)
* The algebraic Mumford map runs `⟨ω,ω⟩ → λ(𝒪)^{12}` and vanishes to order `δ_p` at `p`; it is an
  isomorphism exactly where `π` is smooth [D from the elliptic case below].

### 2.3 A concrete check: elliptic curves [D, M]

Let `π : X → S` be a relatively minimal, semistable, regular genus-one model with a section, `ℒ := π_*ω`. Then
`π_*𝒪 = 𝓞_K`, `R¹π_*𝒪 = ℒ^{-1}` (Serre duality; no torsion in the semistable case), so
`λ(𝒪) = ℒ`. Also `ω = π^*ℒ` has fibre degree 0, hence `⟨ω,ω⟩ = ⟨π^*ℒ, π^*ℒ⟩ = 𝒪`. Uncorrected M1
would say `ℒ^{12} ≅ 𝒪`. The classical discriminant `Δ(E,ω_can) ∈ H⁰(S, ℒ^{⊗12})` vanishes at each
bad prime to order `v_p(Δ_min) ≥ 1`, so `ℒ^{12} ≅ 𝒪(Δ_min)` and the arithmetic degree is
`12 deg ℒ̄ = log N(𝔇_min) + (archimedean term)` (Faltings height of an elliptic curve). The
uncorrected statement would force `[𝔇_min] = 1 ∈ Cl(K)` and zero finite contribution to the height,
which is false in general. Even over a field with class number one, the canonical isomorphism over
the smooth locus does not extend across a bad prime.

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

* **Do not claim "regular ⇒ lci" in Lean.** Introduce `LCIArithmeticSurface` *extending* the legacy
  structure with the exact local data: a finite affine cover with presentations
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
| **C. Embedding + regular-immersion DRR for `E = 𝒪_X`** | deformation to the normal cone in universal Chern categories, line distributions, projective-bundle formalism | This is the preprint's architecture; **excluded by the project decision** (new proof from existing machinery). A *specialised* version is feasible: complete intersections in `ℙ^N` have a **Koszul** resolution by sums of `𝒪(-d_I)`, which sidesteps the missing Hilbert syzygy theorem (S3B gives only partial resolutions with nonzero terminal kernel [S]). Then `λ(𝒪_X)` and `ω_X` (adjunction) are explicit and M1 reduces to identifying a unit governed by the discriminant of the defining forms [M]. Proves M1 for a *class* (plane curves first), not in general |
| **D. Cube characterization reducing to a base model** | universal families over `ℤ` (moduli stacks), rigidity `H⁰(ℳ,𝒪^×) = {±1}` | This is how [P] compares with Deligne (§6.1: universal isomorphisms on `Pic^d` over `ℳ_{g,n}` over `ℤ`, uniqueness up to `±1` from Moret-Bailly). Over one `Spec 𝓞_K` there is no rigidity (units `𝓞_K^×` act). **Not available** |
| **E. (new) Finite covers of `ℙ¹`; hyperelliptic first** | double-cover algebra `g_*𝒪_X = 𝒪 ⊕ L^{-1}`, `L² ≅ 𝒪(B)` | `λ(𝒪_X) = λ_{ℙ¹}(𝒪) ⊗ λ_{ℙ¹}(L^{-1})`, both explicit via `p1OKModel` and `projectiveCoefficient`; M1 becomes an identity with the discriminant of the branch divisor (explicit Mumford isomorphism for hyperelliptic curves: Kausz, Lockhart, de Jong [M]). Feasible case study for `g ≥ 2`; not general |
| **F. (new) Generic fibre + local lattice computation** | a canonical `K`-isomorphism on the generic fibre | Over a field the isomorphism is canonical only in families; fixing any `φ_K` reduces M1 to local valuations, but then existence of `φ_K` with `v_p(φ_K) = δ_p` for all `p` is exactly the class equation: no gain |
| **G. Tate/adelic central extension (Beilinson–Schechtman style)** | Tate vector spaces, 2-dimensional adeles | The constant `-2(6n²-6n+1)` is the Virasoro central charge of the `bc`-system of weight `n` [M]; local-to-global. **Excluded this round** (prompt: no 2D adeles) |

Ranking by missing infrastructure: **C-special (complete intersections) < E (hyperelliptic) < G < A < full C ≈ D (not available).**

## 6. The single missing sublemma, stated precisely

Let `π : X → S = Spec 𝓞_K` be an `LCIArithmeticSurface` with `X` integral, `H⁰(X,𝒪) = 𝓞_K`, and let
`P_𝒪` be the S4 finite projective model of `𝒪_X`.

**`MUM(X)` (class level).** `[λ(P_𝒪)]^{12} = [⟨ω_π,ω_π⟩] · [𝒪(Δ_π)]` in `Pic(𝓞_K)`, where `⟨ω,ω⟩ := b(ω,ω)` is the
determinant cross-effect and `Δ_π = Σ_p δ_p [p]`, `δ_p` the length of the localised `c₂(Ω_{X/S})` at `p`.

**`MUM-can` (canonical form).** There is a morphism `μ : ⟨ω,ω⟩ → λ(𝒪)^{12}`, compatible with base change and
with the model comparisons, which is an isomorphism over the smooth locus of `π` and whose cokernel at `p` has
length `δ_p`. For `π` smooth it is an isomorphism (Deligne/Mumford).

**Decomposition.**
* `MUM-0` (formal): given `CUBE` and `SERRE`, `MUM(X) ⟺ [λ(ω²)] = [λ(𝒪)]^{13}·[𝒪(Δ_π)]` (section 4).
* `MUM-loc` (local, within reach): the node computation `[T] D.20` as a Lean lemma about
  `R[[x,y]]/(xy-π)` or its algebraic version: `coker(Ω_{A/R} → ω_{A/R})` has length one. This is the
  algebraic heart of "`Δ_f` counts nodes" and is independent of the global theorem.
* `MUM-glob` (global, **the missing sublemma**): the class equation itself. No proof from the
  existing machinery is known; known proofs are moduli/rigidity (Mumford, Deligne, Moret-Bailly) or
  K-theoretic (preprint).

**Recommended Lean form.** `structure MumfordIso (X) : Type` carrying the isomorphism object (not a
`Prop` named for the theorem, not an axiom), and a theorem
`drr_of_mumford (M : MumfordIso X) : ∀ L, λ(L)^12 ≅ ⟨ω,ω⟩ ⊗ ⟨L,Lω^{-1}⟩^6 ⊗ 𝒪(Δ_π)`,
which is exactly `VAR2 + M`. Discharge `MumfordIso` for `ℙ¹_{𝓞_K}` (smooth, `Δ = 0`, all terms
explicit), then plane curves/complete intersections (route C-special), then hyperelliptic (route E).

## 7. Normalization cases (prompt IX)

* **`ℙ¹_{𝓞_K}`** (`g = 0`). `λ(𝒪) = 𝓞_K`, `ω = 𝒪(-2)`, `λ(ω) = (det H¹(𝒪(-2)))^{-1}`, `λ(ω²) = (det H¹(𝒪(-4)))^{-1}` of rank 3;
  all free, so M1 holds at class level with `Δ = 0` and the content is a unit (sign). Computable from
  `p1OKModel` [S]. With a base twist `L = 𝒪(n)⊗π^*M` the whole of VAR2 is verified by hand in
  `DRR_NORMALIZATION_AUDIT.md`, section 6.
* **`g = 1`.** Weierstrass cubic `X ⊂ ℙ²_{𝓞_K}` with a section: `ω = π^*ℒ`, M1 reads `ℒ^{12} ≅ 𝒪(Δ)` with
  `Δ` the Weierstrass discriminant (`Δ = -b₂²b₈ - 8b₄³ - 27b₆² + 9b₂b₄b₆`, `1728Δ = c₄³ - c₆²` [M]). The
  pieces are explicit: `0 → 𝒪(-3) → 𝒪 → 𝒪_X → 0` on `ℙ²`, `H¹(𝒪_X) ≅ H²(ℙ²,𝒪(-3))`, and Serre duality on `ℙ²`
  (the residue machinery of the `ℙ¹` stage is the model). This is the natural stretch fixture.
* **`g ≥ 2`.** A hyperelliptic fixture `y² = f(x)`, `deg f = 2g+2` (route E). No fixture exists in the repository [S].
* The proof must not use `g ≥ 2` unless the final theorem excludes low genus. The classical situation
  is `g ≥ 2` by moduli (Mumford) and `g = 0,1` by special constructions ([P] §6.1); any general
  argument has to cover `g = 0,1` as well.

## 8. Handoff

| Task | Owner | Content |
|---|---|---|
| H1 | S5-B | `LCIArithmeticSurface` with local presentations; `ω_π` locally; node lemma `MUM-loc` |
| H2 | S5-B | OMEGA1 on `ℙ¹` and plane curves as regressions; GD1 on `ℙ¹`, plane curves |
| H3 | S5-A | VAR2 conditional on `CUBE` and `SERRE`; `drr_of_mumford` |
| H4 | S5-B | `MumfordIso (ℙ¹)`, then plane cubic (route C-special), then hyperelliptic (route E) |
| Never | all | Uncorrected M1 for a structure that allows singular fibres; `RHom`/duality as a field; a `Prop` named after the theorem |
