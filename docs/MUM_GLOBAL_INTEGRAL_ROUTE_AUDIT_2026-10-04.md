# MUM-global: is there an integral, moduli-free proof of `λ(𝒪)^{12} ≅ ⟨ω,ω⟩ ⊗ 𝒪(Δ)`?

**Status: paper-level audit, requested after D1. No Lean infrastructure is proposed.** Evidence tags:
- **[P]** the Eriksson–Freixas preprint arXiv 2509.05077v2, read for D1;
- **[D]** derived here;
- **[M]** recalled from the literature, to be checked against the source before use.

The acceptable outcomes were either an explicit integral proof chain, with every theorem stated and
its integrality checked, or a clean negative result.

## 0. Verdict: negative

* **Every known integral proof uses moduli rigidity.** No explicit integral, moduli-free proof chain
  for `MUM-can`, or even for the integral class equation in `Pic 𝓞_K`, is available.
  - The degree-one DRR is moduli-free: CUBE plus SERRE plus the norm, the programme this
    repository is formalising. The Mumford constant `λ(𝒪)^{12}` versus `⟨ω,ω⟩` is the only part
    that needs it.
  - All integral proofs of the Mumford constant obtain the global normalisation from a moduli space
    whose global units are `±1`. These are Mumford, Deligne, Moret-Bailly, and Saito via Deligne
    (section 2).
* **Three candidate mechanisms were audited** (section 3):
  - Riemann–Roch without denominators: it does not reach the degree-two Todd term.
  - Functorial Adams–Riemann–Roch with two coprime Adams degrees: it gives the integral **class**
    equation on paper, but needs a functorial ARR for lci projective morphisms of regular
    arithmetic surfaces, which is research-level and far from Lean.
  - Hilbert-scheme rigidity: this is a moduli argument in disguise.
* **The precise missing input** (section 4) is an integral, base-change-compatible normalisation of
  the generic Mumford isomorphism. Equivalently, it is an `N`-th root of the canonical section of
  `M^N` that D1 found in EFiM, where `M := λ^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ 𝒪(-Δ)`. No paper known to us
  supplies it without moduli.
* **Recommendation.** Keep MUM-global at owner decision (c) of the route memo, and do not build
  infrastructure. Work that is useful under every outcome:
  - CUBE and SERRE, which give VAR and DRR for `L` modulo the Mumford constant;
  - the local bookkeeping `Δ_v = Σ` over nodes, since every route needs the local discriminant;
  - explicit-family regressions.

## 1. The target, and what is already moduli-free

For a regular arithmetic surface `π : X → S = Spec 𝓞_K` with smooth generic fibre of genus `g`:

`λ(𝒪)^{12} ≅ ⟨ω,ω⟩ ⊗ 𝒪(Δ)` (MUM),

canonically and compatibly with base change. Here `Δ = Σ_v art_v [v]` is the discriminant
(Artin-conductor) divisor.

* **Already moduli-free [D].** Write `λ(L) = λ(𝒪) + q(L)`. CUBE gives that `q` is quadratic with
  cross-effect `⟨ , ⟩`. SERRE gives `q(ω - L) = q(L)`. Together they give
  `λ(L)^2 ≅ λ(𝒪)^2 ⊗ ⟨L, L ⊗ ω^{-1}⟩`, and also `λ(ω^2) ≅ λ(𝒪) ⊗ ⟨ω,ω⟩` (`Mumford/MumZero.lean`).
* **Not determined by the quadratic structure [D].** The constant term `λ(𝒪)` is not determined by
  it. MUM is equivalent to `λ(ω^2) = 13 λ(𝒪) - Δ` (`mum_zero`). So MUM is genuinely additional
  information, and every route must supply it.

**The class-level reformulation [D].** Over `S = Spec 𝓞_K`, let `M := λ^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ 𝒪(-Δ)`.
- MUM at class level says `[M] = 0` in `Cl(K)`. Equivalently, there is a generic isomorphism
  `φ : λ^{12}_K ≅ ⟨ω,ω⟩_K` with `ord_v φ = art_v` for every `v`, after correcting `φ` by `K^×`.
- EFiM (D1) give a canonical trivialisation of `M^N`, so `N·[M] = 0`. The open question is whether
  that section has a canonical `N`-th root.
- Changing `φ` by `c ∈ K^×` changes the orders by a principal divisor. So **any** generic `φ` with
  locally computable orders would prove the class equation. The difficulty is producing one
  without moduli: over the field `K`, `φ` is only determined up to `K^×`, and computing `ord_v φ`
  needs a local normal form compatible with the chosen `φ`.

## 2. Inventory of integral proofs and their moduli input

| Result | Integral input | Where moduli enters |
|---|---|---|
| Mumford's isomorphism `det Rf_* ω^n ≅ (det Rf_* ω)^{6n²-6n+1}` for smooth curves | GRR on `M_g` | "follows from an application of GRR on moduli spaces of curves and relies on subtle algebraic and topological features of these spaces" [P, introduction] |
| Deligne's DRR for curves, `λ(L)^{12} ≅ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω^{-1}⟩^6` | built "using a version of" Mumford's isomorphism [P, introduction] | Mumford's isomorphism on `M_g`; rigidity (units constant) for canonicity [M] |
| Moret-Bailly, Noether formula for semistable arithmetic surfaces (1989) | Deligne plus extension over `M̄_g` | properness of `M̄_g` over `ℤ` and its units [M] |
| T. Saito, Noether formula with Artin conductor for regular arithmetic surfaces (Duke 1988) | Deligne's isomorphism on the generic fibre, plus a **local** comparison discriminant = Artin conductor | the global normalisation is Deligne's, hence moduli [M] |
| EFiM (2025) | ℚ-isomorphism for general lci families | comparison with Deligne over `M_{g,n}` over `ℤ`, Moret-Bailly Lemme 2.3.3 [P]; integrality open (D1) |

**The local part is moduli-free [M].** Saito's local theorem, discriminant = Artin conductor at each
`v`, is a statement about one family over a DVR given the generic normalisation. For semistable
fibres it reduces to node counting (MUM-local, done in Lean, and the bookkeeping item of the plan).
The moduli dependence is entirely in the global normalisation.

## 3. Candidate moduli-free mechanisms

### 3a. Riemann–Roch without denominators (Jouanolou, Fulton–Lang) [M]

- **What it gives.** Integral polynomial formulas for the Chern classes of `i_* E` along a regular
  closed immersion `i`.
- **What MUM needs.** The degree-two Todd term, with denominator `12 = denominator of td₂`, of the
  relative tangent complex of `X/S`. In any factorisation `X ⊂ ℙⁿ_S → S` (D1) this goes through the
  **projective bundle** step, which RR without denominators does not cover.
- **What exists.** Integral formulas for `c_k(i_* E)` are known at the level of classes, but not as
  canonical isomorphisms of determinant lines.
- **Assessment: no.**

### 3b. Functorial Adams–Riemann–Roch with two coprime degrees [D, M]

- **Statement used [M].** Adams–Riemann–Roch for `ψ^k` holds after inverting `k`.
  - If its specialization proves that the fixed Mumford error line `M` vanishes after inverting
    `k`, then some `k^a [M] = 0` follows. That specialization and its denominator control still
    need proof; the arithmetic `K₀` statement alone does not establish this premise.
  - If both `2^a [M] = 0` and `3^b [M] = 0` are established, they give `[M] = 0` by Bézout [D].
- **Isomorphism level [D], corrected 2026-10-08.** Write `φ_2` for an actual integral
  trivialisation of `M^{2^a}` and `φ_3` for one of `M^{3^b}`. Bézout constructs an actual integral
  trivialisation of `M` without a compatibility premise. To recover **both supplied powers
  exactly**, one additionally needs `φ_2^{3^b} = φ_3^{2^a}` on `M^{2^a 3^b}`. Canonical
  normalization remains a separate issue. The explicit scalar and integral linear equivalence
  are now proved in `RequestProject/Mumford/CoprimeComparison.lean`.
- **Requirements.** A functorial ARR with explicit control for projective lci morphisms between
  regular schemes, including singular fibres.
  - **Hypothesis correction 2026-10-08:** Rössler's arithmetic ARR, Theorem 3.6, allows projective,
    flat, smooth-over-`ℚ`, lci morphisms. It does not require smooth finite fibres. Its statement
    is in arithmetic `K₀ ⊗ ℤ[1/k]`, with an explicit `R`-genus correction; it does not itself
    supply the two scalar lattice maps above. See the
    [author's primary paper](https://people.maths.ox.ac.uk/rossler/mypage/pdf-files/arr.pdf).
  - Passing from that theorem to the **fixed** Mumford error line requires determinant/Chern
    calculations, denominator control, actual lattice realization, and metric normalization.
    In particular, pure coprime powers of that line are not established by this audit.
- **Lean.** This means λ-operations on determinant categories, Bott cannibalistic classes and a
  fixed-point formula: larger than EFiM.
- **Assessment, updated 2026-10-08.** Coprime descent at the integral-map level is now proved,
  conditional on actual powered comparisons. Their geometric construction remains a research
  problem. Numerical Noether needs only one nonzero powered integral comparison and its actual
  norm, so it need not wait for a canonical unpowered root. See
  `docs/DRR_MUMFORD_NOETHER_BRIDGE_2026-10-08.txt` for the precise formalized endpoints.

### 3c. Hilbert-scheme rigidity [D, M]

- **The idea.** Embed by a fixed power of `ω` and work on the Hilbert scheme `H` of such curves over
  `ℤ`. The MUM isomorphism on the universal family is unique up to `𝒪(H)^×`.
- **What it needs.** `𝒪(H)^× = {±1}`, after removing a locus of codimension at least two. That is a
  property of a parameter space of curves, i.e. a moduli argument with a different presentation.
  `H` is not proper, so its units are not automatically constant.
- **Complete intersections.** D1 covered these (open subsets of affine spaces, units `±1`, content in
  I2). A general `X` is not a complete intersection.
- **Assessment.** Not moduli-free. It is no easier than `M̄_g`.

### 3d. Explicit families

These are moduli-free and integral:
- Weierstrass cubics, via the discriminant `Δ`;
- hyperelliptic curves, via discriminants of binary forms (Kausz; de Jong) [M];
- plane curves, via discriminants of ternary forms.

They cover only their families. **Assessment.** Regressions only, as already decided in the route
memo (decision (b)).

## 4. The exact missing theorem

Any integral moduli-free proof must supply the following.

> **(N) Integral normalisation.** For every regular arithmetic surface `X/𝓞_K` with smooth generic
> fibre, a trivialisation of `M = λ^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ 𝒪(-Δ)` that is canonical and compatible
> with base change along `𝓞_K → 𝓞_L`.

* **What (N) would give [D].** Given EFiM's canonical trivialisation of `M^N`, (N) is equivalent to
  that trivialisation having a canonical `N`-th root.
* **Where (N) comes from today.** Only from moduli (section 2). Section 3b is the one known
  mechanism that could give the class-level shadow of (N) without moduli.

## 5. Consequences for the plan

1. **No MUM-global Lean infrastructure** (no Chern categories, no ARR, no Hilbert schemes).
2. **Continue the route-independent work.**
   - CUBE: horizontal divisor calculus, then the moving-lemma audit, then CUBE-class.
   - SERRE.
   - VAR follows from CUBE and SERRE.
   - MUM bookkeeping: node lengths with residue degrees. This is the local discriminant, needed by
     every route including moduli. **Done for the local models** [L,
     `Mumford/SemistableBookkeeping.lean`]: the cotangent defect of `xy = t^e` over `S` has
     `R`-length `e · [S/(t) : k]`, and finitely many nodes give `∑_z e_z [k(z) : k(v)]`.
     Identifying a given fibre with these models (étale-local coordinates) is not formalised.
3. **Owner decision (c) of the route memo stands.** Choose among:
   - a ℚ-level general statement (EFiM) plus integral explicit families;
   - a moduli route (`M̄_g` over `ℤ`), which is a large formalisation;
   - funding the research problem in section 3b.
4. **Paper check before any decision.** Read Saito (1988) and Eriksson, *Discriminants and Artin
   conductors*, to confirm exactly where the global normalisation enters. Read Eriksson's thesis
   and Rössler's ARR to confirm their hypotheses for singular fibres.
