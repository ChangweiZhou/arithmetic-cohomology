# Credible stress on the cusp pencil: bielliptic twist + Mordell–Weil streams

11 October 2026, codex/parshin-branch. Follows the stress designs and reports on codex/parshin-ramification (CUSP_STRESS_2026-10-11.txt, STRESS_TEST_REFINEMENT/CONSTRUCTION_2026-10-11.md, 154e0c0a STRESS_REVERSE_OBSTRUCTION). Paper-level argument plus exact computation; no Lean claim. Sources and data: `sources/stress_mw_twist_20261011/`. Reproduce with Python + SymPy + cypari2 (PARI 2.17): `python3 ec_rank.py`; `python3 ec_stream2.py 26 1/2 16`, `... 11 1/4 12`, `... 23 131/275 9` (writes stream2_c*.json); `python3 check_identities.py`; `python3 twist_check.py`.

Scope: the rows are tame planning ratios with an unconditional upper bound on the cusp cost; the 2/3-adic models, the metric constants and the global constant C are the same pending producers as in CUSP_STRESS. Nothing here is an admitted near-critical row or a BMY counterexample.

## Setting
- Pencil: C_a : (XZ − Y²)² = a² f₀(X,Z), with f₀ = (X²+2Z²)(X²−8XZ−2Z²) and a = u/v.
- Cusp factor: P = 432u⁴ − v⁴.
- Score: ρ₃ = (2D₀ + (9/4)d_L)/J, where J = H − A_T and D₀ = 0 on this pencil.

## 1. Twist by the bielliptic involution σ: Y ↦ −Y
Every C_a carries σ. For a squarefree d, the σ-twist is the curve over Q

  C_a^{(d)} : (XZ − dY²)² = a² f₀.

It is geometrically isomorphic to C_a, so h_F, W, D and δ_F are unchanged.

**Choice of twist.** Take d to be the product of the primes p ≥ 5 with v_p(v) odd.

**Model at such a prime.** Write v_p(v) = 2m+1 and b = v/u = 1/a. Multiplying by b² gives (bXZ − bdY²)² = f₀. With Y = V/p^{m+1}, this becomes

  (bXZ − εV²)² = f₀,  ε = bd/p^{2m+2} a p-unit.

Modulo p this reduces to ε²V⁴ = f₀, which is smooth because disc f₀ = −2¹⁴3⁶. So C_a^{(d)} has good reduction over Z_p with no extension.

**Other primes.** Primes not dividing d (contact primes and cusp primes) see at most an unramified twist.

**At cusp primes the twist never helps.** It moves the elliptic-tail inertia character from k to k+3 mod 6. It also forces e = 2 on the Prym factor E′ of the genus-2 component. The resulting cost is never below w(k).

**Consequence.** The term I_∞ = ½ Σ_{v_p(v) odd} log p in `STRESS_TEST_REFINEMENT` is removable at every rational point, and

  d_L = S(P) + O(1),  S(P) = Σ_{p≥5} w(v_p P) log p.

## 2. Mordell–Weil streams on the cusp-branched genus-1 cover
E_c : c y² = 432a⁴ − 1 is the double cover of the a-line branched exactly at the four cusp points. On it P = c·w². Every p | w has v_p(P) even, so w ≤ 2/3 and

  S ≤ (2/3) log w + O(1) = (4/3) h(a) + O(1).

For c > 0 one has |a| ≥ 432^{−1/4}, hence J = log|u| + O(1) = h(a) + O(1).

**Ranks (PARI 2.17).** Ranks of the Jacobians v² = u³ + 1728c²u, with the rational points used:

| c | rank | rational point used |
|---|---|---|
| −1 | 0 | a = 0 only |
| 11 | 1 | a = 1/4 |
| 23 | 1 | a = 131/275 |
| 26 | 1 | a = 1/2 |

**Rows.** Points a(nQ) for n ≤ 16, up to 808 digits. S uses the unconditional upper bound, exact where w was fully factored. I_∞ is computed only for the untwisted column.

| c | n | digits of u | J | S | ρ₃ untwisted | ρ₃ twisted |
|---|---|---|---|---|---|---|
| 26 | 4 | 13 | 29.05 | 38.73 (exact) | 4.127 | 3.000 |
| 26 | 10 | 95 | 217.86 | 290.47 | 4.126 | 3.000 |
| 26 | 16 | 253 | 580.98 | 774.62 | 4.125 | 3.000 |
| 11 | 12 | 222 | 509.27 | 679.13 | 4.125 | 3.000 |
| 23 | 9 | 808 | 1858.89 | 2479.49 | 4.124 | 3.001 |

The archimedean proximity to the real cusps, −log|432a⁴−1|, stays within |·| ≤ 13 on all rows.

**Field.** L = K₀(c^{1/6}, w^{1/3}) has bounded degree and d_L ≤ (2/3) log rad w + O(1).

## 3. The ceiling is optimal on this pencil (abc)
For any rational a and any twist:
1. d_L ≥ S(P).
2. Since w(k) + k/6 ≥ 1, S(P) ≥ log rad P − (1/6) log|P|.
3. abc for 432u⁴ − v⁴ = P gives log rad P ≥ (2 − ε)h.
4. Hence S ≥ (4/3 − ε)h and ρ₃ ≥ 3 − o(1).

Untwisted, the same argument gives 33/8, which matches the repo's Lattès limit.

**Field-coefficient frontier.** On the twisted stream, G_β = J − (3β/4)d_L = (1−β)h + o(h). So T_β fails for every β < 1, modulo the same standard producers as `CUSP_STRESS`: models at 2 and 3, bounded metric terms, and Ind = H + 2D₁.

## 4. Ladder for one family
Let k_eff = −2 + Σ(1 − 1/e_x) over the genuine orbifold points, i.e. not removable by twisting by Aut of the generic member.

| points used | cost rate | ρ₃ on cusp pencil |
|---|---|---|
| integers | k_eff + 2 + ½ | 15/2 |
| integers under abc | k_eff + 1 + ½ | 21/4 |
| rationals, untwisted, Vojta-sharp | k_eff + ½ | 33/8 |
| rationals, twisted, Vojta-sharp (MW stream) | k_eff = 4/3 | **3** |

General form at Vojta-sharp points: ρ₃ = (2δ₀ + (9/4)k_eff)/H̄.

- Miyaoka–Yau on the twisted family gives (4/3)(H̄ − 2δ₀) ≤ 4k_eff.
- Near-critical stress (ρ₃ ≤ 1) needs the saturation (H̄ − 2δ₀)/(3k_eff) to be at least 3/4.
- The cusp pencil has saturation 1/4.

## 5. Where higher saturation is not available
Bielliptic, fixed E: the family is (Y² − Q_t)² = ω_t² f, with G_t = Q_t² − ω_t² f. Take the degree D map to P³* = |2L|.

**Discriminant count.** Disc G has degree 12D:
- each zero of ω contributes 4 (this is the hyperelliptic contact, D in total);
- each cusp of contact k contributes 2k.

**Saturation.** With transverse cusps only, the saturation is D/(10D − 6), largest at D = 1, which is the cusp pencil.

**Higher-contact cusps.** These are cheaper per unit of discriminant. But they impose roughly 3–4 conditions each against 4D parameters, so they are overdetermined by expected dimension.

Contact-2 or contact-3 tangencies on lines would give saturation ≥ 1, which violates Miyaoka–Yau. So such lines do not exist.

## 6. Checks of 154e0c0
- Disc_x(cQ − 2N) = 2¹⁶3⁶(c² − 432)⁵ and Res = −2²⁹3⁹ reproduce.
- The genus-15 Riemann–Hurwitz count is correct.
- Their abc bound log U/log s ≤ 1/5 matches mine and gives ρ₃ ≥ 20/9 with zero field cost.
- With the planned I(s) cost it gives ρ₃ ≥ 125/36 > 3. So the twisted MW stream already does better than anything the paired-sixth constructor can reach under abc.
