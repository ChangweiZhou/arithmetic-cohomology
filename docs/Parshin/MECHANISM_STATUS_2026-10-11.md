# Genus-3 hyperelliptic contact: mechanism status (11 Oct 2026)

**Scan points.**

| Branch | Commit |
|---|---|
| `codex/parshin-branch` | `e4ee9358` |
| `codex/parshin-ramification` (re-created, see §5) | `4ca6432e` |
| `main` | `c5d9f6d4` |
| `codex/faltings-branch` | `e28876b0` |

The scan was read-only and no Lean was compiled here. Each claim carries one of these tags:
- [repo]: stated in the repo;
- [derived]: derived here;
- [checked]: recomputed here.

The main five commits after `c5d9f6d4` (`eabdefc5` … `db0e1ab0`, M5 area defects and the dbar graph transport) are **not covered**.

## 0. Answer

**No mechanism found since 10 Oct gives an upper bound for the hyperelliptic contact H on general genus-3 curves.**

| Item | New? | Effect on H |
|---|---|---|
| Endpoint jets (`e4ee9358`) | the second-order jet is not new (it is the genus-2 Wronskian); the third-order jet is new | no bound: explicit 5-adic counterexample |
| Involution-compatible plumbing (`e4ee9358`) | new geometric description | identifies the contact parameter, does not bound it |
| 2-torsion incidence (`4ca6432e`) | new mechanism | same divisor as residual Petri up to a unit; no bound |
| Corrected Arakelov ledger (`5e54f8b5`) | new finite inequality | finite places controlled; the global term G is H restated |
| Prym mixed triple + pair (`c66f6b6f`) | extension of an existing mechanism | lies inside H̄; says nothing about contact |

Upper bounds still exist only on three families:

| Family | Mechanism |
|---|---|
| Picard | H = 0 and I = 2D₁ |
| Ciani | elliptic quotients and the 2-adic skeleton budget |
| double conic | the divisor relation 8H ~ Δ₀ on the parameter line |

## 1. Endpoint jets and plumbing (`e4ee9358`) [repo, Lean for the algebra]

**Setup.** On a genus-2 curve M with forms f(u)du and g(u)du, let A(u) = (∫₀ᵘf, ∫₀ᵘg) and D(u,v) = det(A(u), A(v)).

- **Second-order jet:** D = ½Wr(P)·uv(v−u) + (1/6)Wr′(P)·uv(v²−u²) + O(5).
- **Boundary identity:** on D₁, (det ν/s²)|_{D₁} = ε·Wr(P) with ε a unit. So the second-order jet is the residual Petri section.
- **Third-order jet:** at a Weierstrass point, Wr′(P) ≠ 0.
- **Counterexample.** On M_m: y² = x(x−1)(x−2)(x−3)(x−4) + 5^{2m}, P = (0, 5^m):
  - W(P_m) = 5^m/1728;
  - W′(P_m) = (24 + 25·5^{2m})/41472;
  - so v₅(J₂) = m and v₅(J₃) = 0.

  A unit third-order jet does not limit how deep the contact goes.
- **No canonical correction term.** Off the boundary, the term in h = a·w + s·b depends on the chosen extension of the coordinate w: for example h = w − s becomes h = w′ after w′ = w − s. Only the truncated equality min(e,n) = min(v(w),n) is intrinsic.
- **Plumbing.** Take uv = s with u ↦ −u and v ↦ −v; the quotient is UV = s². In this equivariant frame h = w·(unit). The arc s = π, w = π^N still gives det ν = π^{N+2}.

## 2. 2-torsion incidence (`4ca6432e`) [repo source; Lean for the rational and local algebra]

**Criterion.** For a smooth genus-3 curve C: C is hyperelliptic ⇔ there exist P ≠ Q with [P − Q] ∈ J(C)[2]. On a hyperelliptic C this gives 28 classes [Wᵢ − Wⱼ].

**Obstruction at the separating node.** The central fibre is C₀ = M ∪_{P₀} E with P₀ a Weierstrass point of M.
- Extend t_ij = [Wᵢ − Wⱼ] (i, j ≠ 0) as a relative 2-torsion point; the extension is finite étale since 2 is invertible.
- The first-order obstruction to writing it as a point difference is
  ρ_ij = d log((x−aᵢ)/(x−aⱼ)) = (aᵢ − aⱼ)dx/((x−aᵢ)(x−aⱼ)), evaluated at P₀.
- The ρ_ij satisfy two relations:
  - ρ_ij + ρ_jk = ρ_ik;
  - div ρ_ij = Σ_{k≠i,j} W_k − Wᵢ − Wⱼ, which has degree 2 = deg K_M. [checked]
- **Example** (M: y² = ∏_{k=0}^{5}(x−k), x = u² at W₀):
  - ρ₁₂ = −u du + O(u³);
  - Wr = −(u/15)(du)³ + O(u³);
  - so the leading ratio is 15. [checked]

**Incidence divisor.** Eliminating the two endpoints leaves G_ij = s·H_ij, with H_ij(0,w,z) = w·(unit).
- The source's conclusion is H_ij = u_ij·h with u_ij a unit, where h = det ν/s². So both define the same residual divisor.
- The ratios ρ_ij/ρ_kℓ are units at W₀ that vary with the branch points. They carry information that h does not, but they do not constrain v_π(h).
- The arc s = π^n, h = π^m satisfies every relation above for every m.

**Open in the source.**
- The channels split as 28 = 10 + 15 + 3, by where the two branch points lie (M–M, M–E, E–E).
- Only the 10 M–M channels have been computed. The M–E channels need twisting by a twister line bundle; the E–E channels need a different local parity.
- The relative Jacobian, the Čech class and H_ij = unit·h are not formalized.

## 3. Corrected Arakelov ledger (`5e54f8b5`) [repo]; cross-check [derived, checked]

**Identity** (Zhang, de Jong (4.4) and Thm 4.1): W = (4/7)(G + Φ_∞) + B_fin.
- G is the Gross–Schoen height.
- B = ε + (4/7)φ = 12λ − δ, computed per reduction graph.
- Graph bound: 0 ≤ B ≤ (13/14)δ₀ + (17/7)δ₁. It uses Cinkir's τ ≤ L/12, θ ≤ 3L, and the bridge value 17/7.
- Sufficient condition for W ≤ 3(D₀ + D₁) + C: G + Φ_∞ ≤ (29/8)D₀ + D₁ + C. This is open. [checked: (7/4)(3 − 13/14) = 29/8 and (7/4)(3 − 17/7) = 1]

**The B values equal the Kausz coefficients on H̄.**
- Kausz's discriminant on H̄ is Λ ∈ λ²⁸ with div Λ = 3ξ₀ + 8ξ₁ + 8δ₁; here ξ₀ and ξ₁ are the two nonseparating types of hyperelliptic stable curve. With Δ₀|_{H̄} = ξ₀ + 2ξ₁ and Noether this gives
  W = (2/7)ξ₀ + (10/7)ξ₁ + (17/7)δ₁ − (3/7)Σlog‖Λ‖ − δ + c.
- The exact B values of the note match:

  | Graph | B |
  |---|---|
  | loop | 2/7 |
  | two parallel edges with a = b | 2L/7 + 12r/7 = 10/7 |
  | bridge | 17/7 |

- So Kausz's formula is identity (I) with G = 0. On hyperelliptic curves the Gross–Schoen cycle with a Weierstrass base point is torsion [lit].
- Off H̄, combine (I) with the note's χ′₁₈ formula W = (4/3)H + D₀/3 + 3D₁ + (archimedean terms):

  **G = (7/3)H + (7/4)(D₀/3 + 3D₁ − B_fin) + (archimedean terms).**

  This combination is my own derivation. The open bound on G + Φ_∞ is therefore the bound on H.

## 4. Kausz route combined with the existing route [derived, class level]

- **Classes.** Set G′ := 28λ − 3δ₀ − 8δ₁. Kausz's Λ gives G′|_{H̄} = O(2ξ₁), and G′ = 0 on the elliptic-tail pencil (λ = 1, δ₀ = 12, δ₁ = −1).
- **Identities.**
  - 28H̄ + δ₀ + 12δ₁ = 9G′.
  - Check on the double-conic line: 28 + 8 + 0 = 36 = 9·4.
  - (T) ⇔ G′ ≤ (19/3)δ₀ + (4/3)δ₁.
- **Interpretation.** I believe G′ is the class pulled back from the GIT quotient of plane quartics, which contracts the ξ₀ part of H̄ to the double conic [lit, from memory, not checked]. The repo's weighted model q = aU, U² = f is then the weighted blowup chart:
  - a is the equation of the exceptional divisor H̄ (det ν = −a);
  - f restricted to the conic is the point of H̄;
  - Λ is the discriminant of that binary octic.
- **Archimedean side.** Near H̄: log‖Ξ‖ = log|a| + (9/28)log‖Λ‖ + (boundary terms). The metric normalization is open.
- **Effect.** In the G′ form, H no longer appears, but the content is unchanged. The statement becomes: weighted Dixmier–Ohno invariant height ≤ (19/3)D₀ + (4/3)D₁ + (archimedean terms) + C. Two local terms remain: ξ₁ (elliptic bridges, G′|_{H̄} = 2ξ₁) and primes of GIT-unstable reduction.
- **Not read.** Kausz's main theorem, its hypotheses and its archimedean estimate. The original was not reachable from this environment.

## 5. Other changes in the scan

- **Branch divergence.** `codex/parshin-ramification` was re-created. It has 5 commits that are not on `codex/parshin-branch`:
  - `39110b88`, `a96092dc`, `17ce8f6a`: pre-squash versions of `fc7e8411`, `f9c5ccc0`, `653eecc3`;
  - `c66f6b6f` and `4ca6432e`: these exist only there.
- **Prym mixed triple + pair (`c66f6b6f`).**
  - Universal minor: −(a₁−a₆)(a₁−a₇)(a₁−a₈)(a₂−a₃)(a₂−a₆).
  - It is a unit without the earlier separation hypothesis on the exterior roots.
  - The curves are hyperelliptic, y² = ∏⁸(x−aᵢ). The geometric lattices are open.
- **main (DRR).**
  - **M2:** essentially closed. The zeta-determinant ratio for the actual cA operator (`complexFibreAreaScale_actual_zetaDeterminant_ratio`) no longer has an `hscale` hypothesis. The spectral-norm ratio is c^{E.constantTerm/2}. I did not check whether the heat constant term `E.constantTerm` has been identified with its RR value.
  - **M3:** reduced. There are now actual H⁰/H¹ metrics, the determinant line det H⁰ ⊗ (det H¹)^∨ with the L² norm, and the spectral normalization −log det′/2 attached to it. The links to the algebraic λ (M4, M5) are still conditional.
- **Faltings (`e28876b0`).**
  - Fixed: the code now sets G_F = exp(−green), and the docstrings now say the measure and metric are supplied. This fixes the sign contradiction from the 11 Oct audit.
  - Still missing: any constraint tying `green` to the Laplacian equation.
  - `6834389b` (the Jorgenson–Kramer bridge) is marked unverified.
- **Unchanged since `HOSTILE_AUDIT_2026-10-11.md`:**
  - `MumfordDictionary` assumes its conclusion;
  - `codex/drr-branch` keeps the uninhabited degree bridge;
  - `codex/mumford-branch` holds no Mumford work.
- **Build evidence.** All new Parshin and main commits are `[skip ci]` with local receipts only.

## 6. What remains

There is one open inequality, in any of these equivalent forms:

| Form | Inequality |
|---|---|
| h-form | 3h ≤ D + δ + C |
| H-form | H ≤ 2D₀ + 2δ + L + C |
| Gross–Schoen form (sufficient) | G + Φ_∞ ≤ (29/8)D₀ + D₁ + C |
| GIT form | h_{G′} ≤ (19/3)D₀ + (4/3)D₁ + (archimedean terms) + C |

The finite places are controlled in every form: B ≤ (13/14)δ₀ + (17/7)δ₁, and on H̄ the Kausz coefficients are 2/7, 10/7, 17/7. All three local mechanisms identify the residual divisor, and none constrains how far an arithmetic curve can approach it:
- Petri h;
- endpoint jets;
- 2-torsion incidence H_ij.

**Concrete next items.**
1. Read Kausz's theorem, and check whether it gives (T) on H̄₃, i.e. −(3/7)Σlog‖Λ‖ ≤ 4δ + C.
2. Compute the M–E and E–E torsion channels (§2). These are the only listed local computations whose outcome is not yet known.
3. Lean: formalize the class identities 28H̄ + δ₀ + 12δ₁ = 9G′ and G′|_{H̄} = 2ξ₁ from the Cornalba–Harris relation.
4. Merge or retire the divergent `codex/parshin-ramification`.
