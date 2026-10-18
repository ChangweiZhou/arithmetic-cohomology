# Searching for genus-3 families with saturation above the cusp pencil

**Follow-up status (11 October 2026):** The exact [stress execution](SATURATION_STRESS_EXECUTION_2026-10-11.txt) supersedes the degree-two and cubic conclusions below. The degree-two ansatz is permanently singular. A reviewed general algebraic proof excludes the proposed cubic signature; its explicit coefficient and pencil certificates now have focused Lean checks. No new stress row was admitted. The remaining text preserves the original search report.

**11 October 2026, codex/parshin-branch.** This follows `STRESS_MW_TWIST_2026-10-11.md`. It is a paper-level calculation with exact and numerical checks. It makes no Lean claim and reports no new admitted stress row.

Scripts are in `sources/saturation_search_20261011/`. They need Python with SymPy, NumPy and SciPy. The pickles are produced by the scripts, in the order of the reproduction section below.

## Outcome
- The best credible stream is unchanged: the twisted Mordell–Weil stream on the cusp pencil, with ρ₃ = 3 and saturation μ = 1/4.
- No family with μ > 1/4 has been constructed.
- The bookkeeping does **not** cap genus 3 at μ = 1/4. That bound comes from the bielliptic σ-structure.
- Two candidates were tested explicitly. One is ruled out. The other remains unresolved: every numerical solution found so far is degenerate.

## 1. Bookkeeping for one-parameter plane-quartic families

Take a rational family of degree d in P¹⁴, with parameter s. The plane discriminant has degree 27d. Each special member uses up part of that budget, carries a local λ-correction, and has a genuine orbifold cost (inertia that no twist removes).

| Member type | Budget | λ-correction | Contribution | Cost |
|---|---|---|---|---|
| transverse double conic | 14 | 3/2 | H̄ = 1/2 | 1/2 (Torelli, e = 2) |
| double conic, second-order contact | 28 | 3 | H̄ = 1 | 0 |
| four concurrent lines, transverse | 9 | 1 | smooth V⁴ = f limit | 3/4 (e = 4) |
| same, second-order, constant term only | 18 | 2 | smooth limit | 1/2 |
| ordinary cusp | 2 | 1/6 | δ₁ = 1/6 | 5/6 |
| node | 1 | 0 | δ₀ = 1 | 0 |

**Consistency.** For each type, budget − 9·(λ-correction) = H̄ + δ₀ + 3δ₁. So 9λ = H̄ + δ₀ + 3δ₁ holds for every signature.

**Formulas.** Put k = −2 + Σ cost. Then

  μ = (H̄ − 2δ₀)/(3k),  Vojta-sharp ρ₃ = (2δ₀ + (9/4)k)/H̄.

Miyaoka–Yau on the twisted family requires μ ≤ 1. Credible near-critical stress for T₃ requires μ ≥ 3/4.

**Validation.** `disc_test2.py` runs the numeric discriminant (Poisson formula with a polynomial-eigenvalue common-zero solve) on the cusp pencil. It finds windings 14 at s = 0 and 2 at each cusp member, with total 18 = 27 − 9.

**Signatures that pass every test.** `lp.py` lists signatures that pass the budget, the parameter count modulo PGL₃, and Miyaoka–Yau. Examples:

| d | Signature | μ | ρ₃* |
|---|---|---|---|
| 2 | {double conic, 2 × four-lines second-order, A4} | 5/12 | 1.80 |
| 3 | {5 transverse double conics, four-lines transverse, cusp} | 2/5 | 15/8 |
| 4 | {3 transverse double conics, 1 second-order double conic, 2 × four-lines second-order, cusp} | 0.625 | 1.20 |
| 6 | {7 transverse double conics, 1 second-order double conic, 2 × four-lines second-order} | 0.60 | 1.25 |

**Caveat.** The parameter count is not a proof of existence. `lp_check.py` finds four signatures that pass the count but violate Miyaoka–Yau. One example is the pencil through a double conic and a four-lines member that has a single A4 member. So each candidate must be constructed explicitly.

## 2. Degree-2 candidate: ruled out

`fam2_setup.py` builds the family

  F(s) = s·q² + (1 − s)(g₁ − s·g₂).

Here q = αX² + βY² + γZ² + εXZ + ζYZ; the XY term is forced to vanish. The quartic g₁ is four lines through (1:0:0), and g₂ is four lines through (0:1:0).

**Special members.** s = 1 is a transverse double conic, and s = 0, ∞ are the four-lines members.

**Generic singular members.** `fam2_gb.py` uses exact elimination. Beyond s = 1 it finds six further singular members, given by a degree-6 factor. If those six are simple nodes, each four-lines member absorbs 17 units rather than 18. The likely reason is that B = q² − g₁ − g₂ has a nonzero quadratic part at the quadruple point, and that part enters the weighted limit.

**Higher singularities are impossible.** Absorbing the 6-unit remainder with one E6 or A6 member would give μ = 0.4 or 0.56, but no member can carry either.
- *A6 and higher.* Put the singular point at (0:0:1) with kernel direction (1, m) (`fam2_a6_setup.py`). The linear conditions leave d₃ free. The A3 equation factors as 2(m² + s₁)(εs₁ + mζ).
  - On the branch εs₁ + mζ = 0, the A3–A6 conditions vanish identically, so the singularity is not isolated.
  - On the branch s₁ = −m², the A4 condition is 4m⁵(εm − ζ)². Its roots give either the same non-isolated case or m = 0, which is the four-lines member.
- *E6.* The cubic jet at a point with vanishing 2-jet is always 2(εs₁x + ζy)(αs₁x² + βy²), which is never a perfect cube (`fam2_e6b.py`).
- *Conclusion.* The six remaining units can only form A1–A3 points, and μ < 1/12 in this family.

## 3. Cubic candidate: unresolved

The target signature is {5 transverse double conics, one four-lines member, one cusp}, with μ = 2/5 and ρ₃* = 15/8.

**Construction.**
1. **The four-lines quartic in the span of four squares.** Set
   - q₁ = r₁ + zλ + z², q₂ = r₂ + zλ + z², with r₁ − r₂ = −(κ₃l₃² + κ₄l₄²)/2;
   - q₃ = l₃(λ/2 + z) + κ₄l₄ρ and q₄ = l₄(λ/2 + z) − κ₃l₃ρ, where λ, l₃, l₄, ρ are linear forms in x, y.

   Then b = q₁² − q₂² + κ₃q₃² + κ₄q₄² has no z terms, so it is four lines through (0:0:1). This is verified symbolically. The family is extended by A = exp(K⁻¹W) in O(K), with K = diag(1, −1, κ₃, κ₄), which preserves b.
2. **The cubic family.** Suppose also q₅² = Σ x_i q_i². The twisted cubic through the six points is

   F(t) = Σ_i x_iβ_i q_i² ∏_{j≠i}(β_j t + x_j),  β = (1, −1, κ₃, κ₄).

   Its members are b at t = 0, q_i² at t = −x_i/β_i, and q₅² at t = ∞.

**Numerical status.**
- `red1.py` works in the unrotated slice. Its solutions with all x_i ≠ 0 satisfy x₃κ₄ = x₄κ₃, and then F has a common factor. The reason is the factorization κ₃q₃² + κ₄q₄² = (κ₃l₃² + κ₄l₄²)(h² + κ₃κ₄ρ²).
- `red1b.py` excludes that branch with a Rabinowitsch variable. `red1b_probe.py` then shows all starts stalling near residual 10⁻⁶, with x₃κ₄ − x₄κ₃ ≈ 10⁻⁴ and the auxiliary variable growing to 10²–10³.
- `red1c.py` adds the O(K) twist. Its converged solutions so far have b ≡ 0, so the four squares are dependent. With the discriminant of b and the parameter separations added to the non-degeneracy product, the starts stalled or hit the time limit.
- Existence of a non-degenerate solution is therefore open. Local least squares is not the right tool; this needs exact elimination or homotopy continuation, neither of which was available in the session.

## Next steps
1. Settle the cubic candidate by exact elimination (Singular or Macaulay2) or by homotopy continuation. If it exists, check its multiplicities 14⁵·9·2 with `red2d.py`, then find a positive-rank genus-1 orbifold cover over its field of definition.
2. Alternatively, look at Kodaira-type families with no nodes. There μ = c₁²/c₂ − 2 for the base-changed surface, and the target is 3/4.

## Reproduction
1. `python3 lp.py` and `python3 lp_check.py`.
2. `python3 fam2_setup.py`, then `fam2_gb.py`, `fam2_e6b.py`, `ak_conditions.py`, `fam2_a6_setup.py`.
3. `python3 disc_test2.py`.
4. `python3 red1.py <seed>`, `red1b.py <seed>`, `red1c.py <seed> <ntrials>`.
5. `python3 red2d.py <solution.npy>`.
