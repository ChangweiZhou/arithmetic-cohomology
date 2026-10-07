# MUM-global via finite covers: benchmark, transport, and the first failed identity

**Status.** The mathematics of Parts I–VII was carried out. **The route stops at Part III.**
- After the identities A–G, the transport identity that remains is the degree-two
  Grothendieck–Riemann–Roch identity (I) for the cover.
- On the benchmark `ℙ¹_S`, (I) is equivalent to `MUM(X)` itself.

What the round did **not** produce:
- No Mumford isomorphism is constructed.
- Nothing is assumed and no `MumfordIso` appears.
- No claim is made that moduli are necessary.

Lean: the formal bookkeeping of the calculation is in `Mumford/FiniteCoverTransport.lean`, with six
receipts in `Mumford/MumfordAudit.lean`.

Evidence tags:
- **[D]** derived here;
- **[L]** Lean-checked in this repository;
- **[M]** literature fact, to be checked against the source before anything depends on it.

## 0. Verdict

1. **Benchmark (Part I): the mathematics works** [D].
   - For `P = ℙ(E) → S`, with `E` finite projective of rank 2:
     - `λ(𝒪_P) = 𝒪_S`, via `1`;
     - `ω = 𝒪(-2) ⊗ π^* det E`;
     - `⟨ω, ω⟩ ≅ (det E)^{4} ⊗ (det E)^{-4} = 𝒪_S`;
     - `Δ = 0`.
   - So `MumDef(ℙ(E)) ≅ 𝒪_S` canonically, with no trivialisation of `E`.
   - **It cannot yet be built in Lean as an isomorphism of lines.** On this branch and on
     `iteration-10-sparkie-s6-serre-lambda` at `b2bf2ef`, the following are classes in `Pic 𝓞_K`:
     `λ` (`curveLambda`), the Deligne pairing (`crossB`) and the norm line (`curveNormLine`).
     Sparkie's `S6_CURRENT_SITUATION` lists the determinant-of-cohomology line as missing.
2. **Finite cover (Part II): plausible, not elementary.** A finite, flat, generically étale
   `X → ℙ(E)` comes from a base-point-free pencil.
   - The obstacle is avoiding base points at all places of `𝓞_K` at once. This is the same
     difficulty as GML steps 3–5.
   - For a free `E`, finite morphisms to `ℙᵈ_{𝓞_K}` exist by capacity theory [M] (section 3).
   - Part II is not needed for the verdict.
3. **Transport (Part III): computed from first principles** [D, L `mumDef_transport`].
   - Result:
     `MumDef(X) ≅ MumDef(Y)^{⊗d} ⊗ GRR₂(f)^{-1}`,
     `GRR₂(f) := IC₂(f_*𝒪_X)^{12} ⊗ ⟨det f_*𝒪_X, det f_*𝒪_X⟩^{-6} ⊗ ⟨𝒪(R), 𝒪(R)⟩_X ⊗ 𝒪(Δ_{X/Y})`.
   - The three corrections contribute `⟨ω_Y, 𝒪(B)⟩` with exponents `+3, -2, -1`. These cancel.
   - **The first identity not supplied by A–G is (I) `GRR₂(f) ≅ 𝒪_S`.** This is degree-two
     Grothendieck–Riemann–Roch for `f`: `12 ch₂(f_*𝒪_X) = f_*(c₁(T_f)² + c₂(T_f))`.
4. **(I) is not dimension zero. On the benchmark it is `MUM(X)` itself** (Part IV) [D, L].
   - (I) contains `IC₂` of the rank-`d` bundle `f_*𝒪_X`.
     - The dimension-zero substitute (N), `λ_Y(V) ≅ λ_Y(𝒪)^{r-1} ⊗ λ_Y(det V)`, is **false**.
     - Section 5.1 gives an explicit counterexample on `ℙ¹_{𝓞_K}`.
   - On `Y = ℙ¹_S`, take `D = f⁻¹(∞)`.
     - Beilinson's resolution of the diagonal gives
       `IC₂(f_*𝒪_X) ≅ λ_X(𝒪)^{r'} ⊗ λ_X(f^*𝒪(-1))^{-(r'+1)}`.
     - The insertion sequence gives `λ_X(f^*𝒪(-1)) ≅ λ_X(𝒪) ⊗ (det 𝒪_D)^{-1}`.
     - Therefore (I) is equivalent to

       **(★) `λ_X(𝒪_X)^{12} ≅ (det_{𝓞_S} 𝒪_D)^{12} ⊗ ⟨𝒪(R), 𝒪(R)⟩_X ⊗ 𝒪(Δ_{X/Y})`.**

     - (★) is `MUM(X)` with its right-hand side written in cover coordinates (section 5.2).
   - **The cover makes the right-hand side of `MUM` dimension zero:** norms over `D` and over the
     ramification divisor `R`, and a term localised on `R`. It gives no handle on
     `λ_X(𝒪_X)^{12}`. That is the whole difficulty (constitution, section 3).
5. **Exactly `d = 2` closes** (section 5.3).
   - `f_*𝒪_X/𝒪_Y = det f_*𝒪_X` is a line bundle, so `IC₂ = 𝒪`, `λ_X(𝒪)` is explicit, and (★)
     becomes the local identity `𝒪(Δ_{X/Y}) ≅ ⟨𝒪(B), 𝒪(B)⟩`.
   - A general Stage-1 surface has no such cover. `d` is at least the gonality of `X_K`, which is
     `≥ 3` unless `X_K` has a degree-2 map to `ℙ¹_K`.
6. **Parts VI–VII are moot**, and Part VII's diagram is degenerate. For two covers whose product
   map is generically injective, the normalisation of the image is `X` itself (section 7).
7. **The exact identities.**
   - Unavailable: (I), equivalently (★).
   - False: the dimension-zero substitute (N).
   - Not used: Part IX's excluded arguments.

## 1. Conventions

These are the constitution's, section 1:
- `λ_π(L) = det Rπ_*L`, with cohomological indexing;
- the Deligne pairing in the norm convention, `⟨𝒪(D), M⟩ = N_{D/S}(M|_D)`;
- `ω = det T^∨`;
- `𝒪(Δ) = ⟨c₂(T_π)⟩`;
- `MumDef(X/S) := λ(𝒪)^{12} ⊗ ⟨ω, ω⟩^{-1} ⊗ 𝒪(-Δ)`.

Lines on `S` are written multiplicatively here, and additively in Lean.

## 2. Part I — the benchmark [D]

Let `E` be a finite projective `𝓞_S`-module of rank 2, `P = ℙ(E) := Proj Sym E`, `𝒪(1)` the
tautological quotient, `π_*𝒪(1) = E`.

- **`λ(𝒪_P) = 𝒪_S`**, with basis the constant `1`, since `H¹(𝒪_P) = 0`.
- **`ω = π^* det E ⊗ 𝒪(-2)`**, from the Euler sequence `0 → Ω → π^*E ⊗ 𝒪(-1) → 𝒪 → 0`.
- **`⟨𝒪(1), 𝒪(1)⟩ ≅ det E`.**
  - Locally choose `s ∈ E` unimodular. Then `D = Z(s)` is the section given by `E → E/𝓞s`.
  - `𝒪(1)|_D = E/𝓞s ≅ det E`, via `e ↦ s ∧ e`.
  - This is the line-level form of `π_*(c₁(𝒪(1))²) = c₁(E)`, and does not depend on `s`.
- **`⟨𝒪(1), π^*N⟩ = N` and `⟨π^*N, π^*N'⟩ = 𝒪`.**
- Hence **`⟨ω, ω⟩ = ⟨𝒪(1), 𝒪(1)⟩^{4} ⊗ (det E)^{-2·2} = (det E)^{4} ⊗ (det E)^{-4} ≅ 𝒪_S`**
  [L exponent check `benchmark_omega_omega_exponent`].
- **`Δ_P = 0`**, since `P → S` is smooth.

So `MumDef(ℙ(E)) ≅ 𝒪_S`. No basis of `E` is chosen. Signs come from the bilinearity isomorphisms
of the pairing and the Koszul rule.

**Consistency with DRR.**
- `λ(𝒪(n)) = det Sym^n E = (det E)^{n(n+1)/2}`.
- `⟨𝒪(n), 𝒪(n) ⊗ ω^{-1}⟩^6 = (det E)^{6(n(n+2) - n)} = (det E)^{6n(n+1)} = λ(𝒪(n))^{12}`
  [L `benchmark_drr_exponent`].

**Lean status.** Formalising the benchmark needs three missing objects:
- `λ` as a line, i.e. the determinant of a perfect complex with canonical isomorphisms;
- the Deligne pairing as a line;
- Serre duality on `ℙ¹` at line level.

None exists on any branch. At class level the benchmark is vacuous, since every module involved
is free. This is why the class level carries no normalisation (constitution decision 4).

## 3. Part II — the finite cover [D, M]

**Claim.** For `X` in Stage-1 scope there is a finite, flat, generically étale `f : X → ℙ(E)`.

- **Flatness.** A finite morphism between regular schemes of the same dimension is flat
  ("miracle flatness"; `X` regular, hence Cohen–Macaulay) [M: Matsumura, Thm. 23.1].
- **Generic separability.** `char K = 0`.
- **Construction.** Take a rank-2 `E ⊂ H⁰(X, L)` with `L` relatively ample, such that:
  - `E ⊗ 𝒪_X → L` is surjective (no base points);
  - `E` has rank 2 on every fibre component, so no curve is contracted.

  Then `f` is proper and quasi-finite, hence finite.
- **The difficulty.**
  - A general choice over `K` has no base points on `X_K`. The remaining bad set then lies over
    finitely many places.
  - Repairing those places by CRT and Serre B (GML step 1, [L]) can create new bad places unless
    the choice is controlled at all places at once.
  - Example: with `s₀` chosen and `D₀ = div(s₀)`, the second section must generate `L|_{D₀}`.
    This needs `[L|_{D₀}]` to come from `Pic 𝓞_K`.
  - Allowing a non-free `E` gives room, but not a proof.
- **Literature.** For free `E`, finite morphisms `X → ℙᵈ_{𝓞_K}` exist by capacity theory [M:
  Chinburg–Moret-Bailly–Pappas–Taylor, *Finite morphisms to projective space and capacity theory*].

## 4. Part III — the transport from first principles [D]

**Setting.**
- `π_X`, `π_Y` are regular arithmetic surfaces over `S`.
- `f : X → Y` is finite, flat and generically étale of degree `d`.
- `A := f_*𝒪_X`.
- `R` is the different divisor, `ω_{X/Y} = Hom_Y(A, 𝒪_Y)^~ = 𝒪_X(R)`.
- `B := f_*R` is the discriminant divisor.

### 4.1 The identities A–G

| | Identity | Level | Status |
|---|---|---|---|
| A | `λ_X(𝒪_X) ≅ λ_Y(A)` | line | true and canonical: `f` is affine and `Rπ_{X*} = Rπ_{Y*} f_*` |
| B | `f_*ω_{X/S} ≅ Hom_Y(A, ω_{Y/S})` | sheaf | true: finite duality, `f` lci |
| C | `(det A)^{⊗2} ≅ 𝒪_Y(-B)`, via the trace form | line bundle on `Y` | true; change of basis is `Algebra.discr_of_matrix_vecMul` (Mathlib) |
| D | `ω_{X/S} ≅ f^*ω_{Y/S} ⊗ 𝒪_X(R)` | line bundle on `X` | true |
| E | `⟨f^*M, L⟩_X ≅ ⟨M, N_f L⟩_Y`; `N_f 𝒪(R) = 𝒪(B)`; `det f_*L ≅ N_f L ⊗ det A` | line | true: norm convention and transitivity of norms |
| F | CUBE-H: `B(𝒪(±D), N) = N_D(N|_D)^{±1}` | `Pic` class | [L], class level |
| G | `[T_{X/S}] = f^*[T_{Y/S}] + [T_{X/Y}]`, with `L_{X/Y} ≃ Ω_{X/Y}` (rank 0, supported on `R`) | K-theory | true; see below |

Notes on the table:
- In G, `H⁻¹(L_{X/Y})` sits inside a locally free sheaf and vanishes generically, so it is zero.
- G gives `𝒪(Δ_X) ≅ 𝒪(Δ_Y)^{⊗d} ⊗ ⟨ω_Y, 𝒪(B)⟩ ⊗ 𝒪(Δ_{X/Y})`, with
  `Δ_{X/Y} := ⟨c₂(Ω_{X/Y})⟩`. This needs the `⟨c₂⟩` line and its Whitney isomorphism.
- **Only A involves the determinant of cohomology.**

### 4.2 The three corrections

- **ω** (from D and E):
  `⟨ω_X, ω_X⟩ ≅ ⟨ω_Y, ω_Y⟩^{⊗d} ⊗ ⟨ω_Y, 𝒪(B)⟩^{⊗2} ⊗ ⟨𝒪(R), 𝒪(R)⟩_X`.
- **Δ** (from G): `𝒪(Δ_X) ≅ 𝒪(Δ_Y)^{⊗d} ⊗ ⟨ω_Y, 𝒪(B)⟩ ⊗ 𝒪(Δ_{X/Y})`.
- **λ**: `λ_Y(A)^{12} ⊗ λ_Y(𝒪_Y)^{-12d}`.
  - A–G give no identity for this term.
  - The only tool is Riemann–Roch on `Y` for the rank-`d` bundle `A`:

    `(RR_d)  λ_Y(V)^{12} ≅ λ_Y(𝒪)^{12r} ⊗ ⟨det V, det V ⊗ ω^{-1}⟩^{6} ⊗ IC₂(V)^{-12}`.

  - Here `IC₂` is Deligne's second Chern class line. For a filtration with line quotients `L_i`,
    `IC₂ = ⊗_{i<j} ⟨L_i, L_j⟩`.
  - The formula follows from the line-bundle DRR applied to the `L_i`.
  - By C, `⟨det A, det A ⊗ ω_Y^{-1}⟩^6 ≅ ⟨det A, det A⟩^6 ⊗ ⟨ω_Y, 𝒪(B)⟩^{3}`.

### 4.3 Proposition (transport defect) [D; L `mumDef_transport`]

`MumDef(X) ≅ MumDef(Y)^{⊗d} ⊗ GRR₂(f)^{-1}`, where

`GRR₂(f) := IC₂(A)^{12} ⊗ ⟨det A, det A⟩^{-6} ⊗ ⟨𝒪(R), 𝒪(R)⟩_X ⊗ 𝒪(Δ_{X/Y})`.

The `⟨ω_Y, 𝒪(B)⟩` exponents are `+3` (λ), `-2` (ω) and `-1` (Δ). They cancel. So a canonical
`mumfordTransfer_f` exists iff

**(I) `GRR₂(f) ≅ 𝒪_S` canonically.**

### 4.4 (I) is degree-two Grothendieck–Riemann–Roch for `f` [D]

Numerically:
`12 c₂(f_*𝒪_X) = 6 c₁(f_*𝒪_X)² - f_*(R·R) - f_*c₂(Ω_{X/Y})`,
that is, `ch₂(f_*𝒪_X) = f_* td₂(T_f)`.

Checks:
- **Double cover**, branched along a smooth `B = 2L`, tame.
  - `c₁ = -L`, `c₂ = 0`, `R² = 2L²`, `c₂(Ω_{X/Y}) = 4L²`.
  - Then `0 = 6L² - 2L² - 4L²`.
- **Cyclic triple cover**, branched along a smooth `B₀ = 3L`, with `R = 2R₀`.
  - `c₁ = -3L`, `c₂ = 2L²`, `R² = 12L²`, `c₂(Ω_{X/Y}) = 18L²`.
  - Then `24L² = 54L² - 12L² - 18L²`.
  - This agrees with `e(X) = 3e(Y) - 2e(B₀)`.

## 5. Part IV — (I) is not a dimension-zero identity

### 5.1 The dimension-zero substitute is false

- **What a local argument can produce.** An argument done locally on `Y` where `A` is free, and
  glued by the determinant character, produces isomorphisms between line bundles on `Y`. These are
  built from `det A`, `𝒪(B)` and norms. Applied to `λ_Y`, the only resulting rank-reduction formula
  is

  `(N)  λ_Y(V) ≅ λ_Y(𝒪_Y)^{⊗(r-1)} ⊗ λ_Y(det V)`.

  This holds for line bundles. It also holds for rank 2 with a unit section, via
  `0 → 𝒪 → V → det V → 0`.
- **Counterexample.** (N) is false in rank 2.
  - On `Y = ℙ¹_{𝓞_K}`, for `M ∈ Pic 𝓞_K`, let `V = π^*M(1) ⊕ π^*M^{-1}(-1)` and `V' = 𝒪_Y²`.
  - Both have rank 2 and `det ≅ 𝒪_Y`, and they are Zariski-locally isomorphic.
  - `λ(V) = det(M ⊗ H⁰(𝒪(1))) ⊗ λ(π^*M^{-1}(-1)) = M^{⊗2} ⊗ 𝒪_S`, while `λ(V') = 𝒪_S`.
  - So `λ(V)^{12} ⊗ λ(V')^{-12} = M^{⊗24}`. This is nontrivial when the order of `[M]` does not
    divide 24, e.g. `K = ℚ(√-47)` with `Cl(K) ≅ ℤ/5` [M].
  - The difference is `IC₂(V) = ⟨π^*M(1), π^*M^{-1}(-1)⟩ = M^{-2}`.
- **For algebras.** `λ_Y(A)` depends only on the `𝒪_Y`-module `A`. The algebra structure enters
  only through C–G, which are statements about determinants, norms and pairings of line bundles
  (`c₁` level). The `c₂`-level information that (I) needs is `IC₂(A)`.

### 5.2 On the benchmark, (I) is `MUM(X)` [D; L `grrTwo_benchmark`, `mumDef_benchmark_iff`]

Let `Y = ℙ¹_S`, `H := f^*𝒪(1) = 𝒪_X(D)`, with `D = f⁻¹(∞)` finite flat over `S` of degree `d`.

- **Beilinson.** The diagonal of `ℙ¹_S ×_S ℙ¹_S` is cut out by `x₀y₁ - x₁y₀`, so
  `0 → 𝒪(-1) ⊠ 𝒪(-1) → 𝒪 ⊠ 𝒪 → 𝒪_Δ → 0`. For any vector bundle `V`,
  `[V] = π^*[V₀] - π^*[V₋₁]·[𝒪(-1)]` in `K₀(ℙ¹_S)`, where `V₀ := Rπ_*V` and
  `V₋₁ := Rπ_*V(-1)`.
- **Chern classes.** Use `h = c₁(𝒪(1))`, `h² = 0`, `CH²(S) = 0`, and `r' := rk V₋₁ = deg V`. Then:
  - `c₁(V) = c₁(V₀) - c₁(V₋₁) + r'h`;
  - `c₂(V) = h·(r' c₁(V₀) - (r'+1) c₁(V₋₁))`;
  - hence **`IC₂(V) ≅ λ(V)^{r'} ⊗ λ(V(-1))^{-(r'+1)}`**.
  - Check on the counterexample of section 5.1: `r' = 0` and
    `IC₂ = (det V₋₁)^{-1} = (M ⊗ (M^{-1} ⊗ H¹(𝒪(-2)))^{-1})^{-1} = M^{-2}`.
- **For `V = A`.**
  - `V₀ = Rπ_{X*}𝒪_X`, `V₋₁ = Rπ_{X*}H^{-1}`, and `r' = χ(X_K, H^{-1}) = 1 - g - d`.
  - The insertion sequence [L `lambdaClass_insertion`, class level] gives
    `λ_X(𝒪(-D)) ≅ λ_X(𝒪) ⊗ (det 𝒪_D)^{-1}`.
  - Hence `IC₂(A) ≅ λ_X(𝒪_X)^{-1} ⊗ (det 𝒪_D)^{r'+1}`.
  - Also `det A ≅ π^*(det 𝒪_D) ⊗ 𝒪(r')`, since `A|_∞ = 𝒪_D`. So
    `⟨det A, det A⟩ ≅ (det 𝒪_D)^{2r'}`.
  - Therefore
    `GRR₂(f) ≅ λ_X(𝒪_X)^{-12} ⊗ (det 𝒪_D)^{12} ⊗ ⟨𝒪(R), 𝒪(R)⟩_X ⊗ 𝒪(Δ_{X/Y})`,
    and **(I) ⟺ (★)**.
- **`MUM(X)` directly on the same data.**
  - `⟨ω_X, ω_X⟩ ⊗ 𝒪(Δ_X) ≅ ⟨ω_Y, 𝒪(B)⟩³ ⊗ ⟨R, R⟩ ⊗ 𝒪(Δ_{X/Y})`.
  - On `ℙ¹_S`, `⟨ω_Y, 𝒪(B)⟩ = ⟨𝒪(-2), π^*(det 𝒪_D)^{-2}(-2r')⟩ = (det 𝒪_D)^4`.
  - So the right-hand side is the same as in (★), and **(★) is `MUM(X)`**.

**Conclusion.** For `X → ℙ¹_S`, the transport identity is equivalent to `MUM(X)`.
- Every quantity in it except `λ_X(𝒪_X)` is dimension zero over `S`: norms over `D` and `R`, and
  `Δ_{X/Y}` localised on `R`.
  - This holds when `R` is horizontal.
  - Vertical components of `R` can occur in residue characteristics dividing a ramification
    index. They contribute intersection numbers on special fibres instead.
- `λ_X(𝒪_X)^{12}` is not, and the cover gives no handle on it.
- Any proof of the transport for this cover is a proof of `MUM(X)`.

### 5.3 Why `d = 2` closes and `d ≥ 3` does not

**`d = 2`.**
- `A/𝒪_Y = det A ≅ π^*(det 𝒪_D)(r')`, with `r' = -1 - g`.
- `λ_X(𝒪) = λ(π^*(det 𝒪_D)(-1-g)) ≅ (det 𝒪_D)^{-g}` explicitly. Here
  `det H¹(𝒪(-1-g)) ≅ 𝒪_S` by Serre duality with `Sym^{g-1}(𝒪²)`.
- `ω_{X/Y} ≅ f^*(det A)^{-1}`, so `⟨R, R⟩ = ⟨det A, det A⟩² = (det 𝒪_D)^{-4(g+1)}`.
- (★) becomes `𝒪(Δ_{X/Y}) ≅ (det 𝒪_D)^{-8(g+1)} = ⟨𝒪(B), 𝒪(B)⟩`. This is a statement localised
  on `R ≅ B` [L `doubleCover_benchmark_regression`].
- **Tame example.** Take `B : x² = π`, tangent to the special fibre. The double cover
  `y² = x² - π`, i.e. `(y - x)(y + x) = -π`, is a node of thickness 1. Its contribution is
  `1 = v(disc(B/S)) = v(4π)` for `v ∤ 2`.
- **Residue characteristic 2 (wild).** This needs a separate local analysis [M: Kausz; de Jong].

**`d ≥ 3`.**
- `A/𝒪_Y` has rank `d - 1 ≥ 2`. It is not determined by `det A` and local data (section 5.1).
- `λ_X(𝒪) = λ(A/𝒪_Y)` is not explicit, and (★) is the full `MUM(X)`.

**Which `X` have `d = 2`?** We need a degree-2 map `X_K → ℙ¹_K`.
- For genus `≥ 2`, `X_K` must be hyperelliptic, and its hyperelliptic quotient conic must be
  `≅ ℙ¹_K`.
- A non-hyperelliptic `X_K` has gonality `≥ 3`.
- So the route does not reach the general Stage-1 surface.

### 5.4 What continuing this route would require

1. **Line-level objects.** Determinant-of-cohomology lines, Deligne pairing lines, and `c₂` lines
   with Whitney isomorphisms (constitution decision 4).
2. **Deligne's `IC₂`** for vector bundles of rank `≥ 2` on relative curves, with its RR (`RR_d`).
3. **A proof of (I):** an integral, line-level, degree-two GRR for finite flat covers of regular
   arithmetic surfaces.
   - A–G do not supply it.
   - On `ℙ¹_S`, (I) is (★), i.e. `MUM(X)`.
   - The constitution's section 3 observation about the constant 12 applies to (I) unchanged:
     (I) is an identity between `λ_X(𝒪)^{12}` and dimension-zero data.

## 6. Part V — `Δ` and nodes

- **`Δ` is localised along `R`.** G localises `Δ_X - dΔ_Y` along `R`.
- **Singular points over smooth points of `Y`** are ramification points, since étale maps
  preserve smoothness.
- **Regression** (section 5.3): the tangency `x² = π` gives a node of thickness 1, matching
  `v(disc(B/S)) = 1`.
- **Thickness on a regular model.** A split node `xy = tᵉ` has `e = 1`; for `e ≥ 2` the local ring
  is not regular.
  - The repository's count `Σ_z e_z [k(z) : k(v)]` (`semistable_defect_length`) is the count on a
    semistable model.
  - It agrees with the regular model after each `A_{e-1}` point is resolved into `e` nodes of
    thickness 1.
- **`Δ` does not touch the λ-term.** `Δ` enters the transport only through G, which does not
  involve λ.

## 7. Parts VI–VII — functoriality and independence

These are moot without (I). Three further points:

- **Composition.** From `MumDef(X) = d_f·MumDef(Y) - GRR₂(f)` (additively),
  `GRR₂(g ∘ f) = GRR₂(f) + d_f·GRR₂(g)`.
  - Compositional transports would follow from this cocycle identity at line level.
  - The cocycle identity is itself a degree-two GRR statement.
- **Independence via `Z`.** Suppose `K(X) = K(f₁^*t, f₂^*t)`. This holds when `K(X)/K(t)` is
  primitive, e.g. full symmetric monodromy.
  - Then `X → (f₁, f₂)(X)` is finite and birational. Since `X` is normal, the normalisation `Z`
    of the image is `X`.
  - The diagram `X → Z → ℙ(E_i)` is then trivial, and composition gives no relation between the
    two transports.
- **Units.** Two trivialisations of the line `MumDef(X)` differ by `u ∈ 𝓞_K^×`. For `K` with
  infinite unit group, `u = 1` needs more than a sign argument.

## 8. Lean added this round

**`RequestProject/Mumford/FiniteCoverTransport.lean`.** Formal and additive, in the style of
`MumZero`, with every geometric input an explicit hypothesis.
- `mumDef_transport`: `MumDef(X) = d·MumDef(Y) - GRR₂(f)`, from A–G and `RR_d`.
- `grrTwo_benchmark`: on `ℙ¹_S`, `GRR₂(f) = -12 λ_X(𝒪) + T`, with `T` free of `λ_X(𝒪)`.
- `mumDef_benchmark_iff`: given `MumDef(ℙ¹) = 0`, `MumDef(X) = 0 ⟺ 12 λ_X(𝒪) = T`.
- Exponent checks for the benchmark and the double-cover regression.

**`RequestProject/Mumford/MumfordAudit.lean`.** Six receipts. Axioms are subsets of
`{propext, Quot.sound}`.

Not added: no line-level object, no Mumford isomorphism, no `MumfordIso`. Dimension-zero lemmas
were not added either: the change-of-basis identity Part IV asks for is already in Mathlib
(`Algebra.discr_of_matrix_vecMul`), and no positive endpoint of the route needs more.

## 9. Owner decision

The finite-cover route does not prove `MUM`; it reformulates it as (★). The options are:
- **(a)** Prove (★)/(I) directly. This is the integral degree-two GRR for finite covers of `ℙ¹_S`,
  i.e. `MUM(X)`.
- **(b)** Restrict an integral theorem to surfaces with a degree-two cover of `ℙ¹_S`. There (★) is
  local, except for the wild residue characteristic 2.
- **(c)** Choose among the earlier route options in `MUM_GLOBAL_ROUTE_SELECTION_2026-10-04.md`.

Every route needs the line-level determinant infrastructure (Sparkie, S6) and GML steps 2–6
leading to CUBE-class.
