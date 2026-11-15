# Help note for `maximal_disk_uniqueness.md`: the uniqueness claim is true

Date: 2026-11-15. Companion to `docs/briefs/maximal_disk_uniqueness.md`
(branch `claude/pensive-knuth-1plvng`). No Lean was written or built for this note.

Labels: **[proved here]** = complete argument below; **[cite, unread]** = literature statement
recalled from memory, theorem numbers NOT checked against the books; **[numeric]** = checked by
`maximal_disk_strebel_check.py`.

## Verdict

The talk's claim holds: for `g ≥ 1` the maximal embedded disk at `x` is unique up to rotation.
The Strebel/Jenkins lead is right. The proof needs only ONE literature input, the *existence* of
the Strebel differential with a single double pole. Extremality and uniqueness then follow from
a short length–area argument given in full below, so the uniqueness part of the cited theorem
does not have to be trusted.

## The one input to check in the books

**(S) [cite, unread]** Let `X` be compact of genus `g ≥ 1`, `x ∈ X`. There is a meromorphic
quadratic differential `φ` on `X`, holomorphic on `X∖{x}`, with a double pole at `x`, such that:

1. there is a simply connected domain `D₀ ∋ x` and a conformal `ζ : D₀ → 𝔻`, `ζ(x) = 0`, with
   `φ|_{D₀} = −(dζ/ζ)²` (so the circles `|ζ| = r` are closed trajectories of `φ`-length `2π`);
2. `Γ := X∖D₀` is the critical graph: finitely many analytic arcs, in particular of measure zero.

Source to confirm: Strebel, *Quadratic Differentials* (1984), the existence theorem for
differentials with closed trajectories and prescribed double poles on a compact surface (I recall
it as Theorem 23.5, with the hypothesis "`n ≥ 1` punctures if `g ≥ 1`, `n ≥ 3` if `g = 0`").
Confirm that `n = 1`, `g ≥ 1` is covered and that the ring domains are exactly the punctured disks.

## Proof of extremality and uniqueness from (S) [proved here]

Write `ρ = |φ|^{1/2}`. This is a flat metric on `X∖{x}` with cone points of angle `(k+2)π ≥ 3π`
at the zeros of `φ`, and a half-infinite cylinder of circumference `2π` at `x`.

**Step 0 (lengths).** Every closed curve in `X∖{x}` freely homotopic there to a small loop about
`x` has `ρ`-length `≥ 2π`.
*Reason.* `(X∖{x}, ρ)` is complete and locally CAT(0) (flat, cone angles `≥ 2π`), so its universal
cover is CAT(0). A closed trajectory `|ζ| = r` is a local geodesic, so it lifts to a geodesic
line that is an axis of the corresponding deck transformation `T`, with translation length `2π`.
In a CAT(0) space an isometry with an axis moves every point by at least its translation length.
[cite, unread: Bridson–Haefliger, Part II, Ch. 6 (hyperbolic isometries, axes); alternatively
Strebel's theorem that closed trajectories are shortest in their free homotopy class.]

**Step 1 (inequality).** Let `D ∋ x` be simply connected, `g : 𝔻 → D` conformal, `g(0) = x`.
Write `g^*φ = Q(w) dw²`; then `Q = −w⁻²(1 + O(w))`. Put `h = |Q|^{1/2}|w|`, and let
`c = (ζ∘g)′(0)`, so `|c| = R(D,x)/R(D₀,x)` (ratio of conformal radii in any fixed coordinate).
- `g(|w| = r)` is homotopic in `D∖{x}` to a small loop about `x`. By Step 0,
  `∫₀^{2π} h(re^{iθ}) dθ ≥ 2π` for all `0 < r < 1`.
- Hence, with `A_ε = {ε < |w| < 1}`,
  `Area_φ(g(A_ε)) = ∬ h² dθ dr/r = ∬ (1 + 2(h−1) + (h−1)²) dθ dr/r
     ≥ 2π log(1/ε) + ∬_{A_ε} (h−1)² dθ dr/r`.
- On the other hand `Area_φ(g(A_ε)) = Area_φ(X∖g(𝔻_ε)) − Area_φ(X∖D)`. Because `Γ` is null,
  `Area_φ(X∖g(𝔻_ε))` is the `|dζ|²/|ζ|²`-area of `𝔻∖ζ(g(𝔻_ε))`, which is
  `2π log(1/(|c|ε)) + O(ε)` since `ζ∘g(w) = cw + O(w²)`.
- Let `ε → 0`:  `2π log(1/|c|) ≥ Area_φ(X∖D) + ∬_𝔻 (h−1)² dθ dr/r ≥ 0`.
So `|c| ≤ 1`, i.e. `R(D,x) ≤ R(D₀,x)`: `D₀` is maximal.

**Step 2 (equality).** If `|c| = 1` then `h ≡ 1`, so `|Q w²| ≡ 1`, so `Q = −w⁻²` (holomorphic of
constant modulus, leading coefficient `−1`). Thus `−(dw/w)² = −(dζ/ζ)²` on `D ∩ D₀`, which gives
`ζ∘g(w) = cw` near `0`, hence on the component `U` of `g⁻¹(D₀)` containing `0`. If `U ≠ 𝔻`, pick
`w₀ ∈ ∂U`, `|w₀| < 1`; then `g(w₀) ∈ Γ`, but for `w_n → w₀` in `U`,
`g(w_n) = ζ⁻¹(cw_n) → ζ⁻¹(cw₀) ∈ D₀`. Contradiction. So `U = 𝔻`, `g = ζ⁻¹(c·)`, and `D = D₀`.

Therefore any maximizer is `ζ⁻¹` composed with a rotation. ∎

Consequences that match the brief's checks: the maximal image is dense with null complement; it
is invariant under every automorphism fixing `x` (uniqueness); in genus 0 no `φ` with a single
double pole exists (`deg φ = −4`), matching the absence of a maximizer.

## Genus-one test cases [numeric]

On `ℂ/ℤ[i]` and `ℂ/ℤ[ρ]` at `x = 0`, symmetry forces `φ = −℘(z) dz²`. The script checks
`℘(z)·z′(w)²·w² = 1` for the Schwarz–Christoffel map `z(w)` of the Voronoi cell, to `~1e-5`
(the truncation error of the lattice sum), at four interior points each. So:

| torus | maximal disk | conformal radius at 0 | area bound `√(A/π)` |
|---|---|---|---|
| square `ℂ/ℤ[i]` | open Voronoi square | 0.539353 | 0.564190 |
| hexagonal `ℂ/ℤ[ρ]` | open Voronoi hexagon | 0.518774 | 0.525038 |

The critical graphs are a figure-eight (one double zero of `℘` at `(1+i)/2`) and a theta graph
(two simple zeros). For a general lattice `φ = −(℘ + c) dz²` for one specific `c`, and the cell is
bounded by trajectory arcs, not necessarily straight; I did not compute that case.

Run: `pip install mpmath && python3 docs/briefs/maximal_disk_strebel_check.py`.

## Deliverable 2: what this gives for the Arakelov bound

**[proved here, given (S)]** Extend `u = −log|ζ|` by `0` on `Γ`. Then `u = g_σ(x,·)`, the Green
function of the probability measure `σ = σ_x` on `Γ` (density `ρ/2π` from each side), already
normalized: `∫u dσ = 0`. So in the `σ`-residue metric `‖dζ‖_σ(x) = 1` exactly, and the change of
density formula (M1) gives, for `μ = μ_Ar` and `E_μ(σ) = ∬ g_μ dσ dσ ≥ 0`:

  `log‖dζ_max‖_Ar(x) = 2∫_Γ g_Ar(x,w) dσ_x(w) − E_Ar(σ_x) = E_Ar(σ_x) − 2∫_X log(1/|ζ|) dμ_Ar`.

This is the `r → 1` limit of the M4 identity `log‖dz‖ = log r − 2I_r + E_μ(ν_r)`, now exact.
What it does and does not give:
- It adds an upper bound, `log‖dζ_max‖_Ar(x) ≤ 2 sup_{w∈Γ_x} g_Ar(x,w)`, next to the M4 lower
  bound. So the Arakelov metric on `ω` is comparable to the reduced-module metric `1/R_max(x)`,
  up to `diskBoundConst g` below and a Green-function sup above.
- The M4 lower bound itself is not improved by knowing the extremal domain. It holds for every
  embedded disk, and neither existence nor uniqueness of the maximal one is used by it.
- Nothing here involves `E` or `deg φ`. It does not bear on the missing bridge of talk §5.

## Suggested repo action (optional, low priority)

Update the docstring of `MaximalEmbeddedDiskExists` in
`RequestProject/FaltingsTalk/EmbeddedDiskBound.lean`: uniqueness up to rotation is true, by (S)
plus the length–area argument above, once (S) has been read in Strebel. I would not formalize
it: it needs quadratic differentials, trajectory structure and CAT(0) geometry, none of which is
in Mathlib or the repo, and no bound in the talk depends on it.
