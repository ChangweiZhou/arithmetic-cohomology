# Faltings 1984 §6 (pp. 412–416): moduli rows N05, N06, N07, N12, N13 (node geometry)

Shared coordination file for the two Deligne-session workers. Each worker edits only its own
sections. Status words: **proved** (Lean, receipted, axioms ⊆ [propext, Classical.choice,
Quot.sound]), **open** (not proved; what remains is listed). A theorem with explicit premises
is proved *relative to those premises*; every such premise is listed as open below.

Row definitions: `FRR_ROADMAP_NOETHER.md` and
`docs/FALTINGS_1984_POST_RR_ALL_ASSERTIONS_2026-10-11.md` on `claude/gifted-allen-66nogn`;
analysis in `M9M_PROBE.md` there.

---

## N05, N06 (Koecher principle, boundary codimension) — other worker's section

(Reserved for the N05/N06 worker.)

---

## N07 — theta-divisor and theta-characteristic covers (worker wN)

### N07-F2: the finite fibre (proved)

Statement (fibre of `P → M_g` and of `Q → A_g` as a set with its `Sp(2g)`-action):
the quadratic refinements `q(u+v) = q(u) + q(v) + ω(u,v)` of the Weil form `ω` on
`𝔽₂^{2g} = (Fin g → ZMod 2)²` are exactly the forms `q_{[a;b]}(x,x') = Σ xᵢx'ᵢ + aᵢx'ᵢ + bᵢxᵢ`;
there are `2^{2g}` of them; the Arf invariant (sign of the Gauss sum `Σ(−1)^q = ±2^g`) of
`q_{[a;b]}` is `a·b`; for `g ≥ 1` there are `2^{g−1}(2^g+1)` even and `2^{g−1}(2^g−1)` odd
ones; an even (odd) form has `2^{g−1}(2^g ± 1)` zeros; `Sp(2g, 𝔽₂)` (Mathlib's
`Matrix.symplecticGroup (Fin g) (ZMod 2)`) acts by `q ↦ q ∘ A`, preserving parity.

| Lean name | file |
|---|---|
| `thetaRefinementEquiv`, `card_thetaRefinement` | RequestProject/Deligne/Noether/ThetaRefinementF2.lean |
| `gaussSum_charForm`, `gaussSum_refinement`, `thetaParity_charForm`, `thetaParity_eq_dot`, `two_mul_card_zeros`, `two_mul_card_even_char`, `two_mul_card_odd_char` | RequestProject/Deligne/Noether/ThetaParityF2.lean |
| `card_even_thetaRefinement`, `card_odd_thetaRefinement`, `isThetaRefinement_comp`, `thetaParity_comp_equiv` | RequestProject/Deligne/Noether/ThetaCountF2.lean |
| `f2Symp_eq_J`, `f2Symp_matAct`, `f2SpEquiv`, `thetaRefinement_sp` | RequestProject/Deligne/Noether/ThetaSymplecticF2.lean |

Namespace `ArithCoh.Deligne.Noether`. Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-31_N07F2_theta_characteristics.txt`,
audit `Verification/DeligneN07F2Audit.lean` (19 declarations, all
[propext, Classical.choice, Quot.sound]).

Link to the Θ lane: `F2Char g` is definitionally the carrier of `ArithCoh.Theta.HalfChar (Fin g)`
(on `claude/gifted-allen-66nogn`), and `f2Dot c.1 c.2 = (HalfChar.dot c : ZMod 2)`; so
`thetaParity_charForm` says the Arf parity of `q_c` is the parity of `θ[c]` in
`HalfChar.theta_neg`. (The adapter lemma is not written, because the two branches do not yet
share a build; it is a one-line cast lemma once they do.)

### N07-HP: half periods (proved)

Statement: for `Ω` with `Im Ω` positive definite (`(Ω.map Complex.im).PosDef`):
`r + Ωs = 0` (r, s real) ⇒ `r = s = 0`; for every `z` with `2z ∈ Λ_Ω = ℤ^g + Ωℤ^g` there is a
unique `[a;b] ∈ F2Char g` with `z − ½(b + Ωa) ∈ Λ_Ω`; and
`½(b+Ωa) + ½(b'+Ωa') − ½((b+b') + Ω(a+a')) ∈ Λ_Ω`.

| Lean name | file |
|---|---|
| `realC_add_mulVec_eq_zero`, `halfPeriod_two_smul`, `halfPeriod_injective`, `halfPeriod_exists`, `halfPeriod_existsUnique`, `halfPeriod_add` | RequestProject/Deligne/Noether/HalfPeriods.lean |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N07HP_half_periods.txt`, audit
`Verification/DeligneN07HalfPeriodsAudit.lean` (6 declarations, all [propext, Classical.choice, Quot.sound]).

### N07 — what remains open

1. **N07-pt (curve side).** For a compact Riemann surface X: theta characteristics
   (L with L² ≅ K_X) form a torsor under J(X)[2] ≅ 𝔽₂^{2g}, and `L ↦ (α ↦ h⁰(L⊗α) + h⁰(L) mod 2)`
   is a bijection onto the quadratic refinements of the Weil pairing (Atiyah, Mumford,
   Johnson), with parity `h⁰(L) mod 2`. Needs: Jacobian, Weil pairing on J[2], Mumford's
   parity-invariance theorem. Nothing in the tree. **Open.**
2. **N07-pt (ppav side).** *Proved part* (below, N07-HP): half periods of `ℂ^g/Λ_Ω` mod `Λ_Ω`
   ↔ `F2Char g`, additively; `2^{2g}` classes. *Open part:* "a translate `Θ + c` is symmetric
   iff `2c ∈ Λ_Ω`" (needs that Θ has trivial translation stabilizer, i.e. ampleness /
   irreducibility of Θ), and "`div θ[a;b] = Θ + ½(b + Ωa)`" (the Θ lane has
   `thetaChar_eq_shift` on `claude/gifted-allen-66nogn`; adapter not yet written because the
   branches do not share a build).
3. **Riemann's theorem** `Θ = W_{g−1} + κ` identifying (1) and (2) fibrewise — Θ lane T10/T11.
   **Open.**
4. **The covers and the cartesian square over ℤ[1/2].** Algebraic stacks `Q → A_g`,
   `P → M_g`, finite étale of degree `2^{2g}` over ℤ[1/2], Torelli map, cartesian square.
   No stacks, A_g, M_g in Mathlib or any branch (M9M_PROBE §3). **Open, research-scale.**
   The finite combinatorics above is the fibre of these covers.

---

## N13 — one-node geometry (node part; worker wN)

The theta/spin part of N13 (generic vanishing of spin cohomology) belongs to the Θ session.

### N13-node (proved, relative to the listed intersection-theory premises)

Setting: regular model, special fibre `F = Y + Z`, `Y ∩ Z = {p}` a node with local branch
equations `x, y`, `𝔪_p = (x, y)`, `π = x·y` (`Ô_p ≅ Λ[[x,y]]/(xy − π)`, thickness one).

| statement | Lean name | file |
|---|---|---|
| `(Y·Z)_p = ℓ_{O_p}(O_p/(x,y)) = 1` when `(x,y)` is maximal | `node_localIntersection_eq_one` | RequestProject/Deligne/Noether/NodeGeometry.lean |
| `ord_Y(π) = ord_Z(π) = 1` (for `ord_Y x = 1`, `ord_Y y = 0`, sym.), i.e. `div π = Y + Z` | `node_fibreMultiplicity` | same |
| `Y·F = Z·F = 0`, `Y·Z = 1` ⇒ `Y² = Z² = −1` on `IntersectionPairing` | `node_selfIntersection` | same |
| the same with `Y·Z` given as the local length at the single node | `node_geometry_of_local` | same |
| the component matrix with multiplicities `(1,1)` and `M₀₁ = 1` is `!![-1,1;1,-1]` | `nodeMatrix_unique` | same |
| Theorem 4(a) (`fibreIntersection_zero_iff_multiple_of_full_fibre`) applies: radical = `ℝ·F` | `nodeMatrix_radical`, `nodeMatrix_reachable` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13N12_node.txt`, audit
`Verification/DeligneN13N12NodeAudit.lean` (11 declarations, all [propext, Classical.choice, Quot.sound]).

Model node (non-vacuity of the local premise): in `k[x,y]`, `(x,y) = ker(constantCoeff)` is
maximal and `ℓ(k[x,y]/(x,y)) = 1` — `span_X01_eq_ker`, `modelNode_localIntersection`,
RequestProject/Deligne/Noether/NodeModel.lean; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N13M_model_node.txt`, audit
`Verification/DeligneN13ModelAudit.lean` (2 declarations, [propext, Classical.choice, Quot.sound]).

### N13-node — what remains open

The consumer objects (`IntersectionPairing`, component matrices) are abstract: the tree has
no intersection theory on an actual regular arithmetic surface. Hence these premises are open:
1. `C·F = 0` for a vertical component `C` (`O(F) = π^*O` restricts trivially) — needs Cartier
   divisors/degree on the special fibre of an actual model.
2. `Y·Z = Σ_{p∈Y∩Z} ℓ(O_p/(x_p,y_p))` (local-length definition of the intersection number).
3. Existence of the local presentation `𝔪_p = (x,y)`, `π = xy` at a node of a regular model
   (structure of the complete local ring at an ordinary double point of thickness one).
4. Valuations `ord_Y`, `ord_Z` with the stated values (DVR at the generic points of Y, Z).

---

## N12 — boundary coefficients c_j = 1 (worker wN)

### N12 — proved (relative to the listed premises)

| statement | Lean name | file |
|---|---|---|
| separating node, `p_a(Y)=j`, `p_a(Z)=g−j`, adjunction, `2𝓛 = ω+Y`: `ω·Y = 2j−1`, `ω·Z = 2(g−j)−1`, bidegree of 𝓛 is `(j−1, g−j)`, `deg 𝓛 = g−1` | `node_spin_bidegree` | RequestProject/Deligne/Noether/N12NodeLocal.lean |
| Deligne-RR quadratic term `4⟨𝓛, 𝓛−ω⟩ = Y² − ω²` | `node_spin_quadratic` | same |
| `ord_{Δ_j} = c_j + Y²`, `ord_{Δ_j} = 0` ⇒ `c_j = 1` (j ≥ 1) | `boundaryCoeff_sep_eq_one` | same |
| Δ₀: `λ₁₃ = λ₂ + ΣΔ_i`, `λ₁₃ = λ₂ + Σc_iΔ_i` in a ℚ-space, `c_i = 1` (i ≥ 1), `Δ₀ ≠ 0` ⇒ `c₀ = 1` | `boundaryCoeff_zero_eq_one` | same |

Same receipt/audit as N13-node.

### N12 — what remains open

1. **The order formula** `ord_{Δ_j}(comparison) = c_j + Y²` near a generic point of Δ_j:
   family Deligne–Riemann–Roch `λ(𝓛)^2 = λ(O)^2 ⊗ ⟨𝓛, 𝓛⊗ω^{-1}⟩` over a disc/DVR through Δ_j,
   with `ord⟨O(Y),O(Y)⟩ = Y²`; Faltings' extended isomorphism with coefficients `c_i`. **Open**
   (needs DRR in families over a degenerating base and Deligne pairings of vertical divisors).
2. **The order is 0**: spin cohomology of `𝓛|_{Y∪Z}` vanishes generically (Θ session, N13 spin
   part) and `θ[κ_Y]·θ[κ_Z] ≠ 0` for the limit period matrix `diag(Ω_Y, Ω_Z)` (Fay/Jorgenson
   block limits; separating plumbing not yet in the tree). **Open.**
3. The geometric premises of N13-node (above). **Open.**
4. **Global Δ₀ inputs**: Mumford's relation on M̄_g (GRR on M̄_g), Faltings' extension of his
   isomorphism to M̄_g with *some* `c_i ∈ ℚ` (needs N05/N06 and M̄_g), and `Δ₀ ≠ 0` in
   `Pic(M̄_g) ⊗ ℚ` (e.g. a complete test curve with `deg Δ₀ ≠ 0`). **Open, research-scale**
   (M9M_PROBE §2(b), §3: no M̄_g in Mathlib or any branch).

---

## Handoff (worker wN, 2026-10-31)

Local commits on branch `wN` (worktree `scratchpad/drr-i`, base `origin/codex/mumford-branch`
f37d4a427), not pushed (waiting for the drr merge): N07F2, N13N12, N07HP, N13M.

No consumer shape for these rows exists yet on `claude/gifted-allen-66nogn` (polled `rr/`:
Iface{Admissible,Audit,Delta,LambdaMetric,Mumford,OmegaMetric,Pairing}; no `FaltingsIfaceModuli`).
When it appears, the adapters are: `F2Char g` = `HalfChar (Fin g)` (definitional),
`f2Dot = (HalfChar.dot : ZMod 2)`; node numbers on `IntersectionPairing` /
component matrices as in `node_geometry_of_local`, `nodeMatrix_unique`.

Next steps, in order of feasibility:
1. (small) Adapter lemmas to the Θ lane once branches share a build: `f2Dot` vs `HalfChar.dot`;
   `div θ[a;b] = Θ + halfPeriod Ω [a;b]` from `thetaChar_eq_shift`.
2. (medium) Weil pairing on `½Λ/Λ` from the Riemann form `E(r+Ωs, r'+Ωs') = r·s' − s·r'`, and
   `e₂(halfPeriod c, halfPeriod c') = (−1)^{f2Symp c c'}` — ties N07-HP to N07-F2.
3. (medium) Separating plumbing family (Jorgenson `Degeneration/PlumbingFamily` is non-separating)
   and the block limit `Ω_t → diag(Ω_Y, Ω_Z)`; then `θ[κ_Y ⊕ κ_Z](diag) = θ[κ_Y]θ[κ_Z]` (product
   formula for Riemann theta of a block-diagonal period matrix) — the "order = 0" input of N12.
4. (large) Intersection theory on an actual regular arithmetic surface (removes the N13-node premises).
5. (research) Stacks `P → M_g`, `Q → A_g`, `M̄_g`, GRR on `M̄_g`, `Δ₀ ≠ 0` — N07 covers/square, N12 global.
