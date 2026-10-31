# Note (31 October 2026): audit of the Price/theta and vertical-localization notes

**Status:** audit and assessment. It contains no new Lean theorem and changes no Lean source. Each claim carries one of these labels:

- **[checked]**: verified in this session, by hand line by line or by running code.
- **[derived]**: algebra carried out in this note.
- **[assessment]**: an opinion.

**Audited commits, on `codex/parshin-branch`:**

- `e2855893f`, `PRICE_EXISTING_THETA_AND_PARSHIN_FOUR_QUESTIONS_2026-10-31.md`. Price's numerical exactness for theta sizes, cochain bounds that keep torsion, and a reply to `NOTE_2026-10-30_WHAT_IS_STILL_MISSING_FOR_PARSHIN.md`.
- `615cf3775`, `DOLBEAULT_VERTICAL_LOCALIZATION_AND_SHARP_THETA_REDUCTION_2026-10-31.md`, with `vertical_localization_research/localization_checks.py` and `verification_summary.json`. The coefficients are twisted by a vertical divisor D, and the finite correction is computed exactly.

## Summary

Every result checked below is correct, and the notes add genuine tools. However, the central "vertical localization" is the arithmetic analogue of *twisting by fibres*, not of Parshin's Betti localization H²_c(U, ℂ) → H²(Y, ℂ). The step identified as missing in the 30 October note is still missing. The remaining estimate (9.2) of the vertical-localization note is the problem restated. It stops being that only once a concrete finite model with independently controlled cochains is written down, and none is proposed. **[assessment]**

## 1. What was verified

**Checked by hand [checked], Price/theta note:**
- Prop. 4.1: β = h¹(N) + h¹(W) − h¹(E) and 0 ≤ β ≤ min{h(W), h¹(N)}.
- The six partial sums in Prop. 4.2.
- The cochain bounds (5.1) and (5.3), including the Poisson rescaling Θ_{L#}(A⁻²) ≤ Aⁿ Θ_{L#}(1).
- The half-integral shear example of §6.2. Its β ≈ 0.01274 agrees with the earlier elliptic table at x = ½, y = 1.
- The genus-one Parshin check of §3.4: Δ ≤ 12s + 6(2b−2) + 18.
- The degree formula of §8.3.

**Checked by hand [checked], vertical-localization note:**
- The exact sequences (3.1)–(3.5), so that [Λ_D : Λ] = #H¹(D, L₀|_D), where Λ = H⁰(ω) and Λ_D = H⁰(ω(D)).
- The graph/component formula (4.1) and its genus-three table.
- The two-sided bound (5.2).
- The identity (6.1): the primal and dual theta changes add up exactly to log of the index.
- The spectral bound, Lemma 7.1, and Theorem 7.2.
- The polarity bound (8.1), the height bound (9.1), and the thickening calibration of §9.

**Checked by running code [checked]:**
- `localization_checks.py` ran to completion and printed `all_checks_passed`. Its SHA-256 equals the value recorded in `verification_summary.json`, `89bbddfaca918b7b7d65c1a21109ca6f43df6a44c62a5afa3d4f31b3be45f82f`. The reported maximum theta-identity error, 6.14e−91, was reproduced.
- An independent brute-force spot check passed on every sample:
  - 40 random rank-3 lattices for 0 ≤ β ≤ min{h(W), h¹(N)};
  - 40 random rank-2 lattices for Lemma 7.1.
  
  These are floating-point checks, not proofs. The script is reproduced in the appendix.

**Not checked:** the statements and numbering of Price's theorems.

## 2. Genuinely useful contributions

1. **β ≤ h¹(N), universally.** This identifies the lifting defect as Price's connecting term, and it combines with the graph bound to give (4.3). **[checked]**
2. **Torsion-aware cochain bounds.** The spectral refinement (7.2) charges only the directions in which the differential expands. These are ready to formalize as consumers of `RequestProject/Lattice/{Defs,Gaussian,GaussianQuotient,ThetaRows}.lean`. **[checked; assessment]**
3. **A concrete candidate for the Hodge object F:** H²_cmp(L₀), with L₀ = f*𝔡_K⁻¹, whose character lattice is Λ = H⁰(X, ω). This mirrors the function-field fact that H^{0,2}(Y) = H¹(B, R¹f_*O_Y) is dual to H^{2,0}(Y). It answers "what is F" at the coherent level; neither the 30 October review note nor the 30 October metric-budget note had done so. **[assessment]**
4. **Exact finite bookkeeping for the vertical twist.** The index and its theta cost are known exactly, with no hidden archimedean loss. **[checked]**

## 3. Main finding: the vertical triangle is not Parshin's localization

**What the triangle is [assessment].** The triangle 𝒞(L(−D)) → 𝒞(L) → RΓ(D, L_D) is the arithmetic analogue of H²(Y, O(−D)) → H²(Y, O). It is not the analogue of H²_c(U, ℂ) → H²(Y, ℂ).

**What it does in function fields [derived].** For a semistable fibration Y → B and D a sum of k full fibres, H²(Y, O(−D)) is dual to H⁰(K_Y(D)), and f_*K_Y(D) = f_*ω_{Y/B} ⊗ ω_B(S′). When the relevant H¹ terms vanish, h⁰(K_Y(D)) = p_g + g·k. So the twisted ambient still contains p_g, and it grows by exactly the finite index. This matches b_D = g·log Nv per full fibre in the arithmetic computation. No topological bound comes out of this sequence.

**Where Parshin's bound comes from.** Its source is that H²_c(U) is the cohomology of a local system on the punctured base. Hodge theory transfers the coherent vanishing H²(D, O_D) = 0 into the Betti sequence; that vanishing is trivial because D is a curve.

**What the note does and does not do.** The note constructs the coherent half. Its surjectivity (3.2) rests on the same trivial vanishing, now over an Artinian base. The Hodge-theoretic transfer to an object whose size is computed independently is not addressed.

**Consistent with the note's own text:**
- §9: thickening the divisor reproduces the original arithmetic degree.
- The warning that choosing P_D¹ = M_D reproduces the unknown Hodge size.
- §10: "the relative coefficient triangle is not automatically Parshin's entire filtered absolute de Rham localization".

**Consequence [assessment].** Estimate (9.2), namely h¹(P_D¹) + κ_D − b_D ≤ d(α_g·ℬ + γ_g·d_K + C), contains no independently controlled quantity until a specific finite model P_D is given. The finite two-term models I know of introduce an auxiliary horizontal divisor (Čech covers, or the restriction sequence for L(nH) → L(nH)|_{nH}). Their cochain sizes then involve the height of that divisor. This is the same point-height issue as in §6 of `ADELIC_PARSHIN_REFINED_COMPARISON_AND_METRIC_BUDGET_2026-10-30.md`.

**One overstatement [assessment].** §10 of the vertical-localization note says "the following part of the four-step analogy is now explicit", listing the vertical relative lift as the second step. That is too strong: the lift constructed is the coherent analogue, not Parshin's Betti lift.

## 4. On the reply to the 30 October note

- **Accepted.** The phrase "Tate's global Euler characteristic formula … rank analogue … ranks do not see heights" was imprecise. With finite coefficients, Tate's formula computes cardinalities.
- **Not from the 30 October note.** The statement withdrawn in §0 of the Price note, "there is no arithmetic exactness/size calculus", does not appear in either 30 October note on this branch. **[checked]** (a search of both files)
- **Still standing [assessment].** In both new notes, the remaining estimate ((8.1) of the Price note, (9.2) of the vertical-localization note) bounds a *Hodge-side* cochain size. No independent computation of the size of the étale/Betti side appears. The notes themselves call this the remaining substantial estimate.

## 5. Suggested next tests

1. **Write down one finite model.** For a declared genus-three class, give one actual finite model P_D, and state which terms of h¹(P_D¹) + κ_D are bounded, and by which data.
2. **Genus-one compatibility check [derived].** From (9.1) and the Noether formula, any claimed upper bound for h¹(P_D¹) + κ_D must be at least d(h_λ − d_K/2) + b_D. For the reduced bad fibres, b_D = Σ log Nv is reduced-support sized, whereas h_λ ≈ (1/12)(Σ m_v log Nv + δ_F) up to normalization. So the model's cochain side must see the full thickness m_v and Faltings's δ with coefficient at least 1/12. A proposed bound that misses either cannot be correct.

## Appendix: spot-check script

Python 3 with numpy, standalone. The theta sums are truncated to the box [−12, 12]ⁿ.

```python
import numpy as np, itertools
rng = np.random.default_rng(1)
R = range(-12, 13)
def theta(G):
    s = 0.0
    for v in itertools.product(R, repeat=G.shape[0]):
        v = np.array(v); s += np.exp(-np.pi * v @ G @ v)
    return s
h  = lambda G: np.log(theta(G))
h1 = lambda G: np.log(theta(np.linalg.inv(G)))
w41 = w71 = 1e9
for _ in range(40):
    A = rng.normal(size=(3, 3)) * rng.uniform(0.6, 1.6); G = A @ A.T + 0.3 * np.eye(3)
    GN = G[:1, :1]; GW = np.linalg.inv(np.linalg.inv(G)[1:, 1:])   # sub / quotient metrics
    beta = h(GN) + h(GW) - h(G)
    w41 = min(w41, min(h(GW), h1(GN)) - beta, beta)
    B = rng.normal(size=(2, 2)) + 0.5 * np.eye(2); GL = B @ B.T + 0.2 * np.eye(2)
    T = rng.normal(size=(2, 2)) * rng.uniform(0.3, 2.0)
    while abs(np.linalg.det(T)) < 0.2: T = rng.normal(size=(2, 2))
    C = np.linalg.cholesky(GL).T; GT = C.T @ T.T @ T @ C
    J = sum(np.log(max(1, s)) for s in np.linalg.svd(T, compute_uv=False))
    w71 = min(w71, h(GT) + J - h(GL))
print(w41, w71)   # observed: 1.5e-06 and 0.144, both positive
```
