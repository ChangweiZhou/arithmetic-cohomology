# Scan record, 2026-10-10 (fourth pass): new commits, three-step exercise

This record follows `DISCUSSION_RECORD_2026-10-10_THIRD_SCAN.md` (`9be989f`, corrected in `5ae58d5`). It covers the commits after those, in three steps:

1. mechanisms;
2. Deligne-pairing forms;
3. extension to all of M₃.

No Lean code is added.

**Status tags:**

- **[repo]** cites a module with a focused-check log or a passing CI run; axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **[note]** is a paper-level note.
- **[unaudited]** is Lean with no passing check at the time of writing.
- **[derived]** was derived for this record and is not machine-checked. The pure-algebra identities marked [derived] were checked with SymPy.

**Conventions** (as in the earlier records):

- h = h_F, W = ⟨ω̄,ω̄⟩, Δ = Δ₀ + Δ₁, δ = δ_F.
- Noether in genus 3: 12h = W + Δ + δ − 12 log 2π.
- j_ν is the Petri section of P = λ₂ ⊗ λ⁻⁴. L := Σ_σ log‖j_ν‖_σ, normalized.
- H := H_Petri = I − 2D₁, with [H] = 9λ − δ₀ − 3δ₁.
- Ξ = j_ν ⊗ 1_Δ ∈ H⁰(M̄₃, λ⁹), with div Ξ = H + Δ₀ + 3Δ₁. This needs gate D and the Mumford isomorphism (third record, §2.2).
- ℓ = −log|t| near a node of a complex fibre.

---

## 0. What was scanned

Scan points:

- `codex/parshin-ramification` at `5ae58d5`;
- `main` at `3bb7185`;
- `research/picard-serre-node-and-direct-degree-20261010` at `5543a0f`;
- the three new branches below, at their heads at scan time.

The CI column gives the status when this record was written.

| Location | Commits | Content | Check status |
|---|---|---|---|
| `codex/parshin-ramification` | `cb12a5a` (+ merge `b08d1f9`) | `DoubleConicCompensation` | [repo] 44 declarations, 3196 jobs |
| `research/picard-serre-node-…` | `ae253c1`…`5543a0f`, then `1eb66a8` | completed-cover domain and fraction field; squarefree node discriminant; trace/norm coordinates; note `PICARD_QUADRATIC_SQUAREFREE_NORMALITY_2026-10-10.md` | CI failed on `a0fc2ad`…`5543a0f`; **passed on `1eb66a8`** (run 19) |
| `main` | `8a520e7`, `3226433`, `339c17b`, `6b862f9`, `fd859df`, `3bb7185`; later `be7ac03`, `73b2095` | zeta-determinant normalization; harmonic kernel; determinant scaling; positive Dolbeault isometry; area scaling; `claude/drr-gap-attack` merged; Wentworth branch merged | receipts in `docs/verification/`; Wentworth CI passed |
| `codex/faltings-two-papers-20261010` (new) | `134a139`…`2c1fdf7` | graph slice of Faltings 1984 and 2021 | [unaudited]: runs 5, 6, 11 failed; 7–10 cancelled; run 12 on `2c1fdf7` in progress |
| `codex/wentworth-fourier-insertion-20261010` (new) | `2406277`…`d7b83da` | Fourier jump elimination; insertion telescope | [repo]: runs 4–5 passed; merged into `main` as `be7ac03` |
| `codex/drr-spectral-determinant-line-bridge-20261010` (new) | `1d9c867`…`b53e821` | degree-one Dolbeault range basis; candidate spectral metric; heat/Dirichlet reindexing | [unaudited]: no CI runs; its handoff says uncompiled |

---

## 1. Step 1: mechanisms

Labels continue from N7–N14 of the third record.

### N15. `DoubleConicCompensation` [repo]

**Target equivalence** (`target_defect`, `target_iff`). Given W = (4/3)H + D₀/3 + 3D₁ + δ/3 − (4/3)L + c:

  W − 3(D₀ + D₁ + δ) = (4/3)(H − 2D₀ − 2δ − L) + c,

  W ≤ 3(D₀ + D₁ + δ) + C ⇔ H − 2D₀ − 2δ − L ≤ ¾(C − c).

**Countermodel** (`ledger_no_uniform_bound`). With nonnegative entries, the identity alone gives no uniform bound on W.

**Local algebra of f = (z − y²)² − a²(1 + z⁴)**, the X = 1 chart of (XZ − Y²)² = a²(X⁴ + Z⁴):

- `singular_iff`: a point is singular ⇔ y = 0, 2a²z² = 1 and 4a⁴ = 1 (a ≠ 0, 2 ≠ 0).
- `two_singular_points`: over an algebraically closed field there are exactly two singular points, (0, ±z).
- `singular_hessian`: the Hessian coefficients are nonzero.
- `centered_expansion`, `center_parameter`: 4a²·f(0, z) = 1 − 4a⁴ at the critical centre.
- `special_chart_jacobian`: u² = 1 + y⁸ is smooth in odd characteristic, so the reduction at 5 is smooth.

**Finite ledger.** Set M = 4·5^{4m} − 1 (`movingInteger`).

- `ledger_prime_support`: every prime factor q of M satisfies q ≠ 2, 5.
- `finiteLedger_exact`: Σ_q 2·v_q(M)·log q = 2·log M.
- `finiteLedger_lower`: 2·log M > 8m·log 5.
- `finite_compensation`: m·log 5 − 2·(2·log M) < −15m·log 5.
- `weightedPetri_length`: the weighted Petri cokernel over ℤ₅ at a = 5ᵐ has length m.

**Open:**

- the thickness formula rs = (1 − 4a⁴)/(8a²) as an isomorphism of completed local rings;
- the weighted-Proj geometry, dualizing sheaf and Petri identification;
- matching the ledger with the stable boundary degree;
- the prime 2 and the archimedean place.

### N16. Node normality by the squarefree route (research branch; CI passed at `1eb66a8`)

- `nodeDiscriminant_squarefree`: W² − 4s is squarefree in R[[W]] when R is a domain, s ≠ 0 and 2 is a unit.
- `squarefree_fraction_denominator`: in a GCD domain, if b²·D is integral with D squarefree, then b is integral.
- `picard_discriminant_fraction_integral` is the same statement specialised to the node.
- `quadratic_coordinates_of_trace_norm`: integral quadratic coordinates from the trace and norm equations.
- Completed cubic cover:
  - `completed_cover_domain_complete_local_pid`: it is a domain;
  - `completed_cover_birational_denominators` and `completed_cover_fraction_surjective`: it has the same fraction field as the node.
- **Not yet concluded:** `IsIntegrallyClosed (SeriesNode s)`. The note composes these pieces with `weierstrass_root_equiv`.
- This is the third paper proof of node normality, after the grading proof and the Serre proof. It needs 2 to be invertible.

### N17. Archimedean results on `main` [repo]

- **Zeta determinant.** Holomorphy, independence of the Mellin cutoff and of the admissible expansion, and a finite-part formula for ζ′(0).
- **Harmonic kernel.** It equals resolvent eigenspace 1; its dimension equals the zero-mode count.
- **Scaling.** det′(cΔ)/det′Δ = c^{ζ(0)}, where ζ(0) = constant coefficient − zero modes (`6b862f9`).
- **Isometry.** ∂̄ is an onto isometry from each positive degree-0 eigenspace to the degree-1 eigenspace (`3bb7185`).
- **Area scaling** (`ComplexFibreAreaScalingEnergy`):
  - scaling the area density by c multiplies the L² pairing by c (`complexFibreIntegratedLinePairing_areaScale`);
  - the smooth ∂̄ image is preserved (`complexFibreLineL2SmoothDbar_areaScale`).
- **Constant ledger, primary sources** (`CONSTANT_LEDGER_PRIMARY_SOURCES_2026-10-10.md`):
  - the printed discrepancies in Addendum (9) (λ^{+1/2}) and Prop. 3.3 (extra π) are confirmed against the source's own derivations;
  - offset: a_old(0) = −a_Add(0) + 4·log 2π;
  - Faltings 1984, p. 411 is unverified.

### N18. Faltings 1984 and 2021, graph slice [unaudited]

- **`SharedGraph`.** Write ⟨u,u⟩ = −Σ_e (u(src e) − u(dst e))²/length(e). It is ≤ 0 (`verticalIntersection_nonpos`), and on a connected graph its radical is the constants.
- **`GraphPoisson`.** The Poisson equation on a finite connected weighted graph has a unique solution modulo constants, and a unique one after mean-zero normalization.
- **`CycleProjection`.** For cycle rank 1, the weighted projection has a sup norm bounded independently of the edge lengths.
- **`TentCorrection`.** The tent kernel min(r(1−q), (1−r)q) has interval integrals r(1 − r)/2 and 1/12.
- **`TwoVertexGreen`** (separating node, genera a, b, length s):
  - the Green matrix has off-diagonal entry +s·ab/(a+b)²;
  - `printed_negative_offdiag_incompatible` records that the paper's printed minus sign on p. 83 is inconsistent with the paper's own Poisson and mean-zero equations;
  - the graph δ is 4s·ab/(a + b), which is (8/3)s for (a, b) = (1, 2).
- **`OneLoopDelta`** (nonseparating, one loop): the linear coefficient is (4g − 1)/(3g), which is 11/9 at g = 3. The model term 6·log det Y is kept separate.

### N19. Wentworth Fourier and insertion [repo; merged into `main`]

- `fourier_transfer_elimination`: elimination of the Fourier boundary equations.
- The universal multiplier error is 2n·q/(1 − q).
- The universal circle spectrum is 2(n + 1), with multiplicity 2. The determinant normalization ½ is conditional on the classical values ζ_R(0) and ζ_R′(0).
- `insertion_telescope`: F(n) = cⁿ·∏_{k<n} sample_k·F(0), with c = 2π. The direction was checked against pp. 4–5 of the Addendum.

### N20. DRR determinant-line bridge [unaudited]

- Drafts of a Hilbert basis for the closed degree-one Dolbeault range, from the resolvent eigenbasis.
- A candidate spectral metric on a modeled ℂ-line.
- Reindexing of the heat and Dirichlet series over positive spectral indices.
- Its handoff says this is not to be merged before it compiles.

---

## 2. Step 2: Deligne-pairing forms

### 2.1 Two targets [repo for the equivalences]

| Target | H-form | Used by |
|---|---|---|
| **(B)** W ≤ 3Δ + C | H ≤ 2Δ₀ + L − ¼δ_F + C | records 1–3 (called "BMY(3)" there) |
| **(T)** W ≤ 3(Δ + δ_F) + C | H ≤ 2Δ₀ + 2δ_F + L + C | Picard theorem (`PICARD_THICKNESS_CANONICAL_THEOREM.md`), `PicardGeneralMechanism.signed_defect`, `DoubleConicCompensation.target_iff` |

(B) implies (T) when δ_F is bounded below. The two conditions differ only in the archimedean term: −¼δ_F against +2δ_F.

### 2.2 Archimedean allowances near the boundary [derived, conditional]

**Inputs:**

1. log‖Ξ‖ = L − δ_F + c (third record, §2.2; needs gate D and Mumford).
2. div Ξ = H + Δ₀ + 3Δ₁. Ξ vanishes to order 1 along Δ₀ and order 3 along Δ₁.
3. The Hodge metric on λ is continuous across Δ₁ (compact type) and has a log-log term across Δ₀. So log‖Ξ‖ = −3ℓ + O(1) near Δ₁ and −ℓ + O(log ℓ) near Δ₀.
4. δ_F = (4g₁g₂/g)·ℓ + O(1) = (8/3)ℓ + O(1) near Δ₁, and δ_F = ((4g − 1)/(3g))·ℓ + O(log ℓ) = (11/9)ℓ + O(log ℓ) near Δ₀. These are the N18 graph slopes, matching Wentworth 1991, with edge length ℓ = −log|t|.

**Consequence:**

- near Δ₁: L = −3ℓ + (8/3)ℓ = −(1/3)ℓ + O(1);
- near Δ₀: L = −ℓ + (11/9)ℓ = (2/9)ℓ + O(log ℓ).

**Allowances.** The allowance is the part of the right-hand side beyond 2Δ₀ + C, place by place:

| Place | (B): −¼δ + L | (T): 2δ + L |
|---|---|---|
| finite, smooth reduction | 0 | 0 |
| finite, separating node of thickness n | 0 | 0 |
| finite, nonseparating node of thickness n | 2n·log p (from 2Δ₀) | 2n·log p (from 2Δ₀) |
| archimedean, near Δ₀ | −(1/12)ℓ + O(log ℓ) | (8/3)ℓ + O(log ℓ) |
| archimedean, near Δ₁ | −ℓ + O(1) | 5ℓ + O(1) |
| archimedean, compact part of M₃ ∖ H₃ | O(1) | O(1) |

**Check.** δ − L = 3ℓ near Δ₁ and ℓ near Δ₀. This is the archimedean part of 9h = −log‖Ξ‖. It has the same coefficients (3 and 1) as the finite terms 3Δ₁ and Δ₀ in 9h = H + Δ₀ + 3Δ₁ + δ − L + c.

### 2.3 The double-conic family as a curve B ⊂ M̄₃ [derived; finite part matches N15]

The family is (XZ − Y²)² = a²(X⁴ + Z⁴), equivalently XZ − Y² = aU, U² = X⁴ + Z⁴, parameterized by a.

**Intersection numbers on B:**

| Quantity | Value | Source |
|---|---|---|
| H·B | 1 | at a = 0 the member is hyperelliptic; the Petri cokernel is R/(a) (`IterationTwentyEight`), so contact order 1 in a |
| Δ₀·B | 8 | at 2a² = ±1 there are 2 nodes each (`singular_iff`); thickness v(2a² ∓ 1) |
| Δ₁·B | 0 | the nodes are on an irreducible quartic |
| λ·B | 1 | div Ξ = 9λ gives 9(λ·B) = 1 + 8, an integer as required |
| κ·B | 4 | 12 − 8 |
| slope c_B | ½ | 4/8 |

**Finite places at a = 5ᵐ:**

- H_fin = m·log 5, at 5 only;
- 2Δ₀ = 2·(2 log(2a² − 1) + 2 log(2a² + 1)) = 4·log M;
- this is `finiteLedger` and `finite_compensation`.

**Archimedean place.** As a → ∞ the stable limit is the Fermat quartic:

- Write μ = 1/a. Near (0:1:0), with x = X/Y and z = Z/Y, the equation is μ²(xz − 1)² = x⁴ + z⁴.
- Substituting x = μ^{1/2}x′, z = μ^{1/2}z′ gives (1 − μx′z′)² = x′⁴ + z′⁴. In the limit this is x′⁴ + z′⁴ = 1.
- The four lines X⁴ + Z⁴ = 0 become rational tails with one node each, so they are contracted.
- The Fermat quartic is smooth and not hyperelliptic, so δ_F and L stay bounded.

**Balance:**

- H − 2Δ₀ − 2δ − L < −15m·log 5 + O(1), so both (T) and (B) hold on this family.
- Conditions: the geometric identifications listed under N15, and the 2-adic terms. On this family (a = 5^m), |a − c|₂ is constant for every listed critical c: |5^m|₂ = 1 and |5^m ∓ 1/√2|₂ = |5^m ∓ i/√2|₂ = 2^{1/2}. That the 2-adic terms are therefore bounded is not proved; the 2-adic model terms need a separate calculation. (The earlier counterexample a = 2^k is not on this family; see HOSTILE_AUDIT_2026-10-11.md item 16.)

**Height check.** 9h ≈ m·log 5 + 2·log M ≈ 9m·log 5, so h ≈ m·log 5 = (λ·B)·h(a).

### 2.4 N18 in pairing terms [derived reading]

- **`SharedGraph` is the vertical part of the Deligne pairing.** For V = Σ aᵢΓᵢ, V·V = −aᵀL_p·a ≤ 0, with equality only when V is a multiple of the whole fibre. This is the sign of the term ¼V·V in V_η = ½ω·V + ¼V·V (first record, §5.1).
- **`TwoVertexGreen` and `OneLoopDelta`** are the graph parts of δ_F at the generic points of Δ₁ and Δ₀. They supply input 4 of §2.2.

### 2.5 N16, N17, N19 in pairing terms [derived reading]

- **N16** is gate A on the local side: the stable model is normal at its nodes, so K = ⟨ω,ω⟩ is formed there. It adds no pairing term.
- **N17: degree-0 to degree-1 isometry.** The nonzero spectra in degrees 0 and 1 agree, so one det′Δ serves the Quillen metric.
- **N17: area scaling.** This is the degree-0 half of the constant-scaling DRR check in the third record (§2.7). The L² norm on det H⁰ gains c^{h⁰/2}. The statement that H¹ is unchanged still needs the degree-one identification (N20).
- **N19** gives the factor 2π per insertion step in the Addendum's determinant recursion. It enters only the constants.

---

## 3. Step 3: which new pieces extend to all of M₃

| Piece | Holds on | All of M₃? |
|---|---|---|
| (T) and (B) as H-conditions (§2.1) | every x not inside H₃, given the W formula | yes, as identities |
| Archimedean allowances (§2.2) | generic points of Δ₀ and Δ₁ | the open boundary strata; points with several nodes need graph δ for cycle rank > 1 (open on the Faltings branch) |
| Double-conic balance (§2.3) | one curve B | no. On a fixed curve B meeting ∂, the test is H·B against 2Δ₀·B plus the archimedean terms. On a complete curve B ⊂ M₃, Δ₀·B = Δ₁·B = 0, so only a field term can pay |
| N15 local algebra | this pencil | no |
| N16 squarefree normality | every node R[[U,V]]/(UV − s) with 2 invertible | yes in odd residue characteristic; the completed-cover parts are Picard only |
| N17 spectral results | every compact Riemann surface and line bundle | yes |
| N18 graph lemmas | every dual graph; cycle projection only for rank 1 | partly |
| N19 | universal constants | yes |
| N20 | every fibre, once compiled | not yet |

**Open, restated for (T):** H_fin ≤ 2Δ₀ + 2δ_F + L + (field term) + C.

---

## 4. Consistency notes

1. **The double-conic balance agrees.** The chat computation λ·B = 1, Δ₀·B = 8, H·B = 1 matches N15's finite ledger: 2·log M = 2·log(2a² − 1) + 2·log(2a² + 1).
2. **Records 1–3 used (B).** Each now carries a banner pointing to §2.1.
3. **Possible sign error in `OneLoopDelta`.** It models δ as +6·log det Y + ((4g−1)/(3g))·s. In genus 1, δ(E) = −log(|Δ(τ)|·(Im τ)⁶) − 8·log 2π, which gives −6·log Im τ. The linear coefficient checks (1 at g = 1).
4. **CI changed while this scan ran.** The research branch is now green at `1eb66a8`. Wentworth passed and is merged into `main`. Faltings has no passing run yet.

---

## 5. To verify before use

- **The sign of the log det Y term** in N18's one-loop δ, against Faltings 2021, p. 83.
- **The edge-length normalization** ℓ = −log|t| in Faltings 2021 Theorem 7.
- **The Hodge-metric behaviour of λ** near Δ₀ and Δ₁ (input 3 of §2.2).
- **The 2-adic terms** of the double-conic family.
- **Gate D and the Mumford isomorphism**, which §2.2 and §2.3 inherit through Ξ.

---

## 6. Concrete next steps

1. **Lean: node thickness for the double conic.** Construct the formal square roots in `centered_expansion` and the completed local isomorphism rs = (1 − 4a⁴)/(8a²). This gives node thickness v_q(4a⁴ − 1) and hence the stable-boundary form of `finiteLedger`.
2. **Lean: node normality.** Conclude `IsIntegrallyClosed (SeriesNode s)` by composing `nodeDiscriminant_squarefree`, `quadratic_coordinates_of_trace_norm` and `weierstrass_root_equiv` (research branch, now green).
3. **Faltings branch.** Check the `OneLoopDelta` sign against p. 83 and the genus-1 formula. Get a passing CI run.
4. **Test §2.2 directly.** Compute log‖j_ν‖ near Δ₁ and Δ₀ on a one-parameter complex family, without going through Ξ, and compare with −(1/3)ℓ and (2/9)ℓ.
5. **Graph δ for cycle rank > 1**, for the multi-node strata.
