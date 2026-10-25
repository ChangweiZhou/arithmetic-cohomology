# Discussion record, 25 October 2026: switch line, headroom, and blocks to translating Parshin/Tan

Paper-level record of a discussion. No Lean claim, no new admitted stress row.
Status tags: **[read]** read in a source this session; **[derived]** my own derivation, not
checked against a source; **[memory]** recalled, not re-read; **[search]** from a web-search
summary only.

Notation: T = W − 3(D + δ_F), S = T − 3d, H = h(k), d = normalized root discriminant of a
semistable field, D = D₀ + D₁ thickness-weighted nodes, ρ = lim 3d/T (T > 0).
Target form: W ≤ c₁(D + δ_F) + β d + C; with c₁ = 3 and genus 3, β ↔ H ≤ 2D₀ + (3β/4)d.

## 1. Corrections to earlier notes (from the repo audit, not yet recorded elsewhere)

- Degree-2 saturation family: every member is singular on Z = 0, F_s|_{Z=0} = (sαX² + βY²)², and a member with A4 + A2 exists. The "ruled out" claim in `STRESS_SATURATION_SEARCH_2026-10-11.md` was wrong (chart-wise elimination dropped zero eliminants).
- The archimedean bound |·| ≤ 13 in `STRESS_MW_TWIST_2026-10-11.md` was wrong (term set to 0 for |a| ≥ 10); true value at c = 23, n = 9 is −23.9.
- "33/8 universal untwisted floor" and "optimal over all twists" overreached; 125/36 is a planning envelope.
- A4 contributions were missing from the bookkeeping; S_exact rows omit the c-primes.
- An earlier framing of the switch line through abc/Granville was withdrawn: the target is genus-3 BMY with thickness terms allowed, and every term except d is thickness-weighted.

## 2. Switch-line formula and one-step quarter

On the twisted Mordell–Weil stream of the cusp pencil, for any C′ with J(C′) 2-power isogenous to J(C_k) (f = split fraction at cusps, V′H = new separating thickness at k = 0, σH = reconstruction different, E(w) = prime-excess of the cusp exponents, ℓ = archimedean proximity):

  S(C′) ≤ −(8/3)fH + (1 − (10/9)f)ℓ + 2E(w) − 4V′H − 3σH + O(1).

Checks: f = 1, V′ = 0 gives T_source = (4/3)H − (10/9)ℓ; f = 1/4, V′ = 7/12 gives T_target = H − (5/18)ℓ. Source ρ = 3; best one-step ρ ≥ 6/5 (ℓ = E = V′ = σ = 0, f = 1/4, 3d ≥ 4H); α = −1 target ρ ≈ 53/8. [derived; formalized in `SWITCH_LINE_THICKNESS_20261016`]

F₂ model of J[2] (script `sources/kernel_orbits_20261016/kernel_orbits_model.py`, commit 31a209e8): with g₁g₂g₃g₄ = s (bielliptic monodromy), every orbit of the 135 kernels has split fraction ≥ 1/4; with g₁g₂g₃g₄ = 1 (wrong relation) 54 kernels are never split. Formalized in-model by c8adbead.

## 3. Depth-two packet (repo commits 5bd7f8b5, f373c224) and what it gives

- 576 free mod-4 Lagrangians K (|K∩U| = 2, |K∩V| ≤ 2 for all 256 tail planes) give quotients indecomposable at all four cusps (inert-prime argument in Z[ζ₃]): f_cusp = 0 at paper level.
- At k = 0 (Fermat quartic): 464 indecomposable / 72 elliptic × surface / 40 triple-elliptic; K* good, nonhyperelliptic (36 even theta constants nonzero). The ten U-fixing maps generate orbits of size 192 each containing bad kernels; identification with true monodromy open.
- Local order-6 cusp action on the packet: 96 three-cycles and 48 six-cycles, so zero splitting is not zero extension cost.
- Resulting gate remains an upper bound: S ≤ ℓ + 2E − 4VH − 3σH + errors. Open: actual orbit of K* at k = 0 (V′), σ, upper field account, E(w) sublinearity, other fibres, exceptional primes. A lower field-cost bound gives only an upper bound on S (corrected in c8adbead).
- [derived] If V′ = σ = θ = 0 the depth-two target has T′ = 4H and 3d′ = 4H, i.e. saturation μ = 3/4 and 12λ = 3k: leading order critical at c₁ = 3, β = 1.

## 4. Why headroom is not a construction route

Along the cusp pencil's isogeny class, Hodge degree λ = 1/3 and orbifold cost k = 4/3 are isogeny-invariant (cusp inertia cannot be cancelled by the involution/order-3 lemmas), so 12λ = 3k and a perfect switch lands exactly on the boundary; only sublinear terms (ℓ ≥ log H, E(w), δ′, O(1)) decide, and no error ledger exists. A linear violation needs a family with λ/k > 1/4 (cusp pencil sits at 1/4), a kernel removing its separating thickness, control of V′ and θ, and T′ ≤ 4k. The function-field inequality H̄·B ≤ 2δ₀·B + (9/4)(2b−2) is arithmetic BMY over function fields (not a smaller problem). [derived]

## 5. Zhou's arithmetic-cohomology framework vs Parshin's proofs

Read: Parshin 1990 (all pages), `zhou_arithmetic_cohomology.tex` (dimension, Soulé, Frey chapters), `DRR_MUMFORD_ROUTE_AUDIT.md`, `DRR_CRITICAL_PATH_2026-10-10.md`, v95 arithmetic-KS audit (supplied), Tan "Height inequality of algebraic points on curves over functional fields" (supplied).

- Parshin's cohomological proofs (Szpiro/KS, Hodge + localization via Lemma 1 b²_c(U) ≤ 2g(2g(B)+s)+3, Hirzebruch signature, Frey/Hurwitz) are for g = 1. For g ≥ 2, (5)/(6) are deduced from c₁² ≤ 3c₂ (Bogomolov–Miyaoka–Yau); his Remark 4 gives only (c₁,c₂,c₃) = (5,9,18) and (6g,1,30) from Hirzebruch/Hodge. [read]
- Hinge: Hodge theory converts a topological dimension bound into a bound on χ(O_V). Arithmetically this is the comparison of the coherent (Hodge) lattice with the étale/Betti lattice, whose size is the Faltings height; D.18 (conditional) needs an unconstructed Hodge-localization extension and lifting estimate; D.01 shows no quotient-monotone height-sensitive invariant exists. For g = 1 the target is Parshin's Szpiro inequality (8). [read; identification is my inference]
- Necessary condition from the stream: W ≤ c₁(D + δ_F) + βd + C requires β ≥ (5 − c₁)/2 at leading order (W = 5D on the cusp source). Parshin/VBMY (3,4), Bogomolov (4,8), Hirzebruch (5,36), Hodge (18,4) all satisfy it. [derived]
- v95 Prop 3.2: s*Ω¹_{M̄_g}(log Δ) → Ω¹_{O_K/Z}(log S) vanishes generically (Ω_{K/Q} = 0); keeping the moduli cotangent gives a moduli height, circular via K + Δ = 13λ − δ₀ − 2δ₁ (v95's formula, unchecked here). Faltings's no-go; Deligne–Illusie/Buium/Ayoub classes are prime-by-prime.
- Thickness is not an obstruction in the framework (D.20 matches δ_v); D.02: additive length cannot give reduced support.

## 6. Tan's argument and blocks to translating it

Tan, Thm A: h_K(P) ≤ (2g−1)(d(P)+s) − K²_{S/C}; non-semistable: (2g−1)(d(P)+3s) − K². Core: Miyaoka's log inequality (Lemma 1.7) for the pair (S, E) with ADE curves of the stable model, then uniform base change index e → ∞ (Lemma 1.2), reductions for b = 0, algebraic points (pullback fibration + Hurwitz), non-semistable invariants c₁²(F), c₋₁(F) ≤ 4g−3 (Lemmas 1.4–1.6; proofs in his [Ta1],[Ta2], not read). It derives a height inequality from BMY, the Vojta direction; it is not a route to BMY.

Blocks (log-Miyaoka for the pair via the theta framework):
1. No rank-2 Hermitian Ω̂(log P): Ω_{X/Z} has generic rank 1.
2. No canonical extension class with radical-scale norm; Frey.07 branch classes have ‖e‖ ≍ √a; F.06 (imported) gives only W ≤ 8 log‖e‖_max + 2.
3. No positivity theorem (generic semipositivity via characteristic p / Yau); Moriwaki's arithmetic Bogomolov–Gieseker assumes semistability. [search]
4. Vanishing in the needed (negative-slope) range: S.04 covers positive-height ample twists only.
5. S.02's constant C_X is not uniform over surfaces; archimedean δ_F unbounded near the boundary (Parshin Remarks 3, 5).
6. DRR integral Mumford (CP1–CP3) and Quillen metric (CP6) open; geometric bridges remain inputs.
7. Base change at wild primes: Abhyankar's lemma is tame-only; invariants c₁²(F) etc. and the 4g−3 bound not recomputed in mixed characteristic.

Large constants do not remove block 1 (Parshin pp. 257–258: constants inessential for the consequences).

Transfers formally: Arakelov adjunction P² = −ω·P [memory], χ_top(P) ↔ −log|D_{K(P)}|, local node term 3(r+1) − 3/(r+1), tame base-change cost (1−1/e)Σlog Nv.

[derived, not in any source] Wild cost of choosing e_v = m_v t_v (t_v prime to p): by v_L(different) ≤ n − 1 + v_L(n), per-degree cost ≲ (1 + e_K v_p(m_v))·log Nv ≤ O(m_v log Nv), dominated by the thickness term when thickness is on the right with a large constant. Wild inertia in the semistability field needs p − 1 ≤ 2g (Serre–Tate), i.e. p ∈ {2,3,5,7} for g = 3; the repo's ledger so far treats 2, 3 only (Picard family). Check before relying.

## 7. Open items

- Orbit of K* at k = 0 under actual monodromy (V′); σ for the depth-two target; upper field account; E(w) sublinearity.
- Whether the thickness-weighted (non-truncated) form of v95's (AV3) is reachable without the truncated Vojta statement.
- Local test: Deligne–Illusie/Ayoub class at xy = π^m versus ContactParity (contact m/2, different (m mod 2)/2, odd m costs −5/8).
- Search-summary claim that Bost–Mestre–Moret-Bailly showed the naive arithmetic inequality fails in general: unconfirmed, not used.
