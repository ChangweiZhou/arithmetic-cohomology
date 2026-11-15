# Memo: the maximal embedded disk is unique up to rotation (Faltings talk §3)

Date: 2026-11-15. Mathematics only; no Lean was written for this memo.

**Provenance.** A companion session drafted the argument, as `docs/briefs/maximal_disk_uniqueness_help.md`
on `claude/laughing-turing-flvkse`. It answers the brief `docs/briefs/maximal_disk_uniqueness.md`
on `claude/pensive-knuth-1plvng`. This memo is the checked and revised version. I re-derived
every step and re-ran the numerics. Changes from the draft are listed at the end.

**Labels.**
- **[proved]**: complete argument given here.
- **[cite, unread]**: literature statement recalled from memory. Theorem numbers and hypotheses
  have NOT yet been checked against the books.
- **[numeric]**: checked by `MAXIMAL_EMBEDDED_DISK_UNIQUENESS_2026-11-15.check.py`.

## Statement

Let X be a compact connected Riemann surface of genus g ≥ 1 and x ∈ X. An embedded unit disk at
x is an injective holomorphic map f : 𝔻 → X with f(0) = x. Fix a coordinate z_x at x and set
|f′(0)| := |(z_x∘f)′(0)|, the conformal radius of f(𝔻) at x.

**Theorem.** Assume (S) below. Then a maximizer of |f′(0)| exists. Any two maximizers satisfy
f₂ = f₁∘R for a rotation R. In particular they have the same image, a dense open set with null
complement.

So the talk's "essentially unique (up to rotation)" claim holds, conditional only on (S). The
theorem also gives existence (`MaximalEmbeddedDiskExists`) without the Montel–Hurwitz route.

## The only literature input

**(S) [cite, unread].** There is a meromorphic quadratic differential φ on X with the following
properties:
- φ is holomorphic on X∖{x}, with a double pole at x;
- there is a simply connected domain D₀ ∋ x and a conformal map ζ : D₀ → 𝔻 with ζ(x) = 0 and
  φ|_{D₀} = −(dζ/ζ)²;
- Γ := X∖D₀ (the critical graph) is a finite union of analytic arcs, so it has measure zero.

The circles |ζ| = r are then closed horizontal trajectories, of φ-length 2π.

Source to confirm: K. Strebel, *Quadratic Differentials* (Springer, 1984). The existence theorem
for Jenkins–Strebel differentials with prescribed double poles on a compact surface is commonly
cited as Theorem 23.5. Its hypothesis is 2g − 2 + n > 0, so n = 1 is allowed when g ≥ 1.
To check in the text:
1. that the case n = 1, g ≥ 1 is covered;
2. that the circle domain is exactly a punctured disk whose closure is all of X;
3. that the critical graph is finite.

Only *existence* is used. The uniqueness half of Strebel's theorem is not needed.

## Proof [proved, given (S) and the CAT(0) facts in Step 0]

Let ρ = |φ|^{1/2}. This is a flat metric on X∖{x}, with these features:
- at a zero of φ of order k ≥ 1 it has a cone point of angle (k+2)π ≥ 3π;
- near x it is a half-infinite cylinder of circumference 2π;
- (X∖{x}, ρ) is complete: the only end is the cylinder, and the rest is compact.

**Step 0 (lengths).** Let γ be a closed curve in X∖{x} that is freely homotopic in X∖{x} to a
small loop about x. Then ℓ_ρ(γ) ≥ 2π.

*Proof.* We use four standard facts [cite, unread: Bridson–Haefliger, *Metric Spaces of
Non-positive Curvature*, Part II, Chapters 1, 4, 5 and 6]:
- (a) a flat cone surface with all cone angles ≥ 2π is locally CAT(0);
- (b) Cartan–Hadamard: the universal cover of a complete, locally CAT(0) length space is CAT(0);
- (c) in a CAT(0) space every local geodesic is a geodesic;
- (d) an isometry of a CAT(0) space that has an axis displaces every point by at least its
  translation length.

A circle |ζ| = r avoids the zeros of φ and is straight in the natural coordinate, so it is a local
geodesic. Its lift is a geodesic line by (c), and it is an axis of the deck transformation T of
that loop class, with translation length 2π. The loop class is nontrivial because g ≥ 1.

The curve γ represents a conjugate of T. Hence, for a lift p̃ of a point of γ,
ℓ(γ) ≥ d(p̃, T′p̃) ≥ 2π by (d). Alternative source: Strebel's theorem that closed trajectories
minimize ρ-length in their free homotopy class (also unread).

**Step 1 (extremality).** Let D ∋ x be simply connected and g : 𝔻 → D conformal with g(0) = x.
Write g*φ = Q(w)dw². Then Qw² is holomorphic on 𝔻 with value −1 at 0. Put h = |Qw²|^{1/2},
which is continuous and positive on 𝔻∖{0}, and c = (ζ∘g)′(0) ≠ 0. Then
|c| = R(D,x)/R(D₀,x) in any fixed coordinate.

- For 0 < r < 1, the curve g(|w| = r) lies in D∖{x} ≅ punctured disk. It is homotopic there to a
  small loop about x. By Step 0, ∫₀^{2π} h(re^{iθ}) dθ ≥ 2π.

- Let A_ε = {ε < |w| < 1}. Then
  Area_φ(g(A_ε)) = ∬_{A_ε} h² dθ dr/r = ∬ (1 + 2(h−1) + (h−1)²) dθ dr/r
                 ≥ 2π log(1/ε) + ∬_{A_ε} (h−1)² dθ dr/r.
  The middle term is ≥ 0 by the previous bullet, applied to each radius.

- Since D∖g(𝔻_ε) = g(A_ε), we have
  Area_φ(g(A_ε)) = Area_φ(X∖g(𝔻_ε)) − Area_φ(X∖D), and both terms are finite.
  For small ε, g(𝔻_ε) ⊂ D₀ and ζ∘g(w) = cw(1 + O(w)). Since Γ is null,
  Area_φ(X∖g(𝔻_ε)) = ∬_{𝔻∖ζg(𝔻_ε)} |dζ|²/|ζ|² = 2π log(1/(|c|ε)) + O(ε).
  This uses that ζg(𝔻_ε) is star-shaped with boundary radius |c|ε(1 + O(ε)).

- Comparing the two expressions and letting ε → 0:
  2π log(1/|c|) ≥ Area_φ(X∖D) + ∬_{𝔻} (h−1)² dθ dr/r ≥ 0.

So |c| ≤ 1, i.e. R(D,x) ≤ R(D₀,x). Thus ζ⁻¹ : 𝔻 → D₀ is a maximizer, which proves existence.

**Step 2 (equality case).** Suppose |c| = 1.
- Then ∬(h−1)² = 0, and h is continuous, so h ≡ 1.
- So Qw² is holomorphic of constant modulus 1, hence constant, equal to −1. That is,
  g*φ = −(dw/w)².
- Near 0 this gives (d log(ζ∘g))² = (d log w)². Comparing residues at 0 (both 1) gives
  d log(ζ∘g) = d log w, so ζ∘g = cw.
- By the identity theorem this holds on the component U of g⁻¹(D₀) that contains 0.
- Suppose U ≠ 𝔻, and take w₀ ∈ ∂U ∩ 𝔻.
  - Then g(w₀) ∉ D₀. Otherwise a neighbourhood of w₀ would lie in g⁻¹(D₀) and meet U, putting
    w₀ in U. So g(w₀) ∈ Γ.
  - But |cw₀| < 1, and for w_n → w₀ in U we have g(w_n) = ζ⁻¹(cw_n) → ζ⁻¹(cw₀) ∈ D₀.
  - This is a contradiction.
- Hence U = 𝔻, g = ζ⁻¹(c ·), and D = D₀.

Every maximizer is therefore ζ⁻¹ composed with a rotation. ∎

**Consistency checks.**
- *Genus 0.* A quadratic differential on ℙ¹ has degree −4. One holomorphic away from a single
  double pole has degree ≥ −2. So (S) fails there, matching the absence of a maximizer
  (z ↦ Rz).
- *Symmetry.* The maximal image is invariant under every automorphism of X fixing x.

## Genus-one test cases [numeric]

For ℂ/ℤ[i] and ℂ/ℤ[ρ] at x = 0 we take D₀ to be the open Voronoi cell and φ = −℘(z)dz². The value
c = 0 in φ = −(℘ + c)dz² is suggested by the rotational symmetry. The script checks the identity
℘(z(w))·z′(w)²·w² = 1 directly at four interior points of each cell. Here z(w) is the
Schwarz–Christoffel map of the cell, and ℘ is computed by a symmetric lattice sum with |m|, |n| ≤ 60.

The modulus of the error is ≤ 9·10⁻⁶ at the six points with |w| ≤ 0.78. At the two points with
|w| ≈ 0.9 it is 4.7·10⁻⁵ (square) and 1.3·10⁻⁵ (hexagon). This is consistent with the truncation of the lattice sum. By the identity theorem
the identity then holds on the whole cell. So (S) holds on these two tori, with Γ the cell
boundary. That is numerical evidence, not a proof.

| torus | maximal disk | conformal radius at 0 | area bound √(A/π) | critical graph |
|---|---|---|---|---|
| square ℂ/ℤ[i] | open Voronoi square | 0.539353 | 0.564190 | figure-eight; double zero of ℘ at (1+i)/2 |
| hexagonal ℂ/ℤ[ρ] | open Voronoi hexagon | 0.518774 | 0.525038 | theta graph; two simple zeros |

For a general lattice the Strebel differential is −(℘ + c)dz² for one specific c, and the cell is
bounded by trajectory arcs that need not be straight. That case is not computed here.

To run: `python3 docs/MAXIMAL_EMBEDDED_DISK_UNIQUENESS_2026-11-15.check.py` (needs mpmath).

## Consequence for the Arakelov bound [proved, given (S); classical energy facts used]

Extend u = −log|ζ| by 0 on Γ. Then u is the Green function g_σ(x,·) of the probability measure
σ = σ_x on Γ. Its density is ρ/2π from each side of each edge, and it has total mass 1 because
∂D₀ has ρ-length 2π. The normalization ∫u dσ = 0 holds trivially, so ‖dζ‖_σ(x) = 1.

Change of measure gives
g_σ(x,y) = g_μ(x,y) − ∫g_μ(x,w)dσ(w) − ∫g_μ(y,w)dσ(w) + E_μ(σ),  with E_μ(σ) = ∬g_μ dσ dσ.
From it, with μ = μ_Ar:

  log‖dζ_max‖_Ar(x) = 2∫_Γ g_Ar(x,w) dσ_x(w) − E_Ar(σ_x)
                    = E_Ar(σ_x) − 2∫_{D₀} log(1/|ζ|) dμ_Ar.

The second form comes from integrating the change-of-measure identity against μ. It is the r → 1
limit of the M4 identity log‖dz‖ = log r − 2I_r + E_μ(ν_r), now exact.

E_Ar(σ_x) is the energy of the mass-zero signed measure σ_x − μ_Ar, so it is ≥ 0. This is
classical for singular σ; the repo's M4b proof covers smooth test functions only. Hence
log‖dζ_max‖_Ar(x) ≤ 2 sup_{w∈Γ_x} g_Ar(x,w). The supremum is finite since x ∉ Γ_x.

What this does and does not give:
- an upper bound next to the proved lower bound `embeddedDisk_logNorm_ge'`;
- no improvement of that lower bound, which holds for every embedded disk;
- nothing about E or the modular degree in talk §5.

## Recommendation

Do not formalize uniqueness in Lean. It needs quadratic differentials, trajectory structure and
CAT(0) geometry, none of which Mathlib or the repo has, and no bound in the talk depends on it.

Once (S) and the Step 0 facts have been read in the sources, update the docstring of
`MaximalEmbeddedDiskExists` (`RequestProject/FaltingsTalk/EmbeddedDiskBound.lean`) to say:
- existence and uniqueness up to rotation hold for g ≥ 1, by (S) and this memo;
- the earlier "recorded as unverified" remark is resolved.

## Changes from the companion draft

1. **Existence stated explicitly.** It follows from Step 1, since D₀ itself is a maximizer, so the
   Montel–Hurwitz route is unnecessary.
2. **Step 0.** Completeness of (X∖{x}, ρ) and nontriviality of the loop class are now stated. The
   four CAT(0) facts are listed separately, all still [cite, unread].
3. **Step 1.** The O(ε) area estimate now records that it needs g(𝔻_ε) ⊂ D₀ and
   star-shapedness. The middle term is now explicitly bounded radius by radius.
4. **Step 2.** The argument that g(w₀) ∈ Γ is spelled out.
5. **Numeric accuracy corrected.** The draft said "~1e-5"; the observed worst case is 4.7·10⁻⁵
   in modulus, at |w| ≈ 0.9 on the square torus. The symmetry argument for c = 0 is now marked as a heuristic; the numerics check the
   identity directly.
6. **Energy positivity.** The bound E_Ar(σ_x) ≥ 0 for singular σ_x is flagged as classical but
   outside the repo's M4b proof.

No mathematical error was found in the draft.
