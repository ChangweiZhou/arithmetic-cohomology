# Brief: Is the maximal embedded disk unique up to rotation?

## The question
Let X be a compact Riemann surface of genus g ≥ 1 and x ∈ X. An *embedded unit disk at x* is an
injective holomorphic map f : 𝔻 → X with f(0) = x. Fix a local coordinate z_x at x and maximize
|f′(0)| := |d(z_x∘f)/dζ (0)| over all such f. Equivalently, maximize the conformal radius
(reduced module) at x of the simply connected domain f(𝔻) ⊂ X.

Faltings' abc talk, §3, asserts two things: a maximal disk exists, and it is "essentially unique
(up to rotation)", i.e. any two maximizers satisfy f₂ = f₁∘R for a rotation R, so they have the
same image. **Decide whether the uniqueness claim is true.** Give a complete proof, or a
counterexample with proof.

## What is already known (checked)
- **Existence holds for g ≥ 1.** For g ≥ 2, lift to the universal cover 𝔻: Schwarz–Pick bounds
  |f′(0)|. For g = 1, the area of a univalent image is ≥ π|f′(0)|² and ≤ the area of the torus.
  Then normal families plus Hurwitz show the limit of a maximizing sequence is still injective.
  Genus 0 has no maximizer (z ↦ Rz on ℙ¹).
- **The nested case.** If one maximizer's image contains the other's, Schwarz's lemma gives
  uniqueness up to rotation.
- **The universal-cover form.** For g ≥ 2 the problem is: among simply connected U ∋ 0 in 𝔻 with
  U ∩ γU = ∅ for every deck transformation γ ≠ 1, maximize the conformal radius of U at 0. For
  g = 1 it is the same in ℂ with lattice translates.
- **A constraint from symmetry.** Every automorphism of X fixing x permutes the maximizers. So
  uniqueness forces the maximal image to be invariant under all of them. Example: z ↦ 2x − z on
  any torus.

## Main lead (unverified; check it against the actual text)
This looks like a special case of the classical extremal problem for reduced moduli solved by
**Jenkins–Strebel quadratic differentials**. The idea: among simply connected domains D ∋ x,
maximize the reduced module M(D, x). The extremal domain should be the circle domain of the
Strebel differential with a single double pole at x. Its complement is the critical graph, of
measure zero. The extremal configuration should be unique.

If that is right, the talk's claim is true. Two consistency checks fit it:
- In genus 0 no such differential exists with one double pole, matching the absence of a
  maximizer.
- The extremal image is dense, which is compatible with the symmetry constraint above.

Sources to read *in the text* (do not cite from memory; record theorem numbers and pages):
- K. Strebel, *Quadratic Differentials* (Springer, 1984): the chapters on reduced moduli and
  extremal problems, and the existence and uniqueness theorem for Strebel differentials with
  prescribed double poles.
- J. A. Jenkins, *Univalent Functions and Conformal Mapping* (1958): the General Coefficient
  Theorem and the module and reduced-module extremal problems.

Check that the cited theorem's hypotheses really cover this exact problem. Things to confirm:
- **The class:** the problem is over simply connected subdomains of a *compact* surface.
- **The normalization:** the radius is measured in the fixed coordinate z_x.
- **Uniqueness:** the theorem asserts uniqueness of the *domain*, not just of the extremal value.

If the theorem covers the problem, uniqueness of the domain gives uniqueness of f up to rotation
by the Riemann mapping theorem.

## If the lead fails
Test the case g = 1 numerically before attempting a proof. Take the square torus ℂ/ℤ[i] and the
hexagonal torus at x = 0. Is the maximizer the symmetric square or hexagon-type domain, or is it
a less symmetric domain whose rotations give several maximizers? Report the method and its
accuracy.

## Deliverables
1. A verdict (true, false, or still open), with a complete argument or an exact citation that
   you have checked (theorem number, page, and why its hypotheses apply).
2. A short note on whether the extremal domain's description (circle domain, critical graph)
   gives anything usable for the Arakelov bound in the talk.
3. Optional, only if (1) is settled: a Lean statement in the repo; see below.

## Repo context (branch `codex/mumford-branch`)
- `RequestProject/FaltingsTalk/EmbeddedDisk.lean`: `EmbeddedUnitDisk`, `diskLogNorm`.
  We have diskLogNorm = log‖dz_x‖_A(x) + log|dz/dz_x|(x), so maximizing |f′(0)| is the same as
  minimizing `diskLogNorm`.
- `RequestProject/FaltingsTalk/EmbeddedDiskBound.lean`: `MaximalEmbeddedDiskExists` (a named
  Prop, not proved, with no users). Its docstring records the uniqueness claim as unverified.
- The disk lower bound log‖dz‖_Ar ≥ ½log(g/(g+2)) + (1/g)log(2/(g+2)) is proved unconditionally
  for *every* embedded disk (`embeddedDisk_logNorm_ge'`). Receipts:
  `verification/faltings-talk-M4-2026-11-15/`, `verification/faltings-talk-M4b-2026-11-15/`.

## Rules
- This is primarily a mathematics task. Do not assert attributions or theorem statements you have
  not read. Earlier work on this project was corrected for exactly that.
- Lean work, if any:
  - **Toolchain:** Lean 4.28.0 and Mathlib 8f9d9cff. Never `lake update` or
    `lake exe cache get`. Never raise maxHeartbeats. Run one lean process at a time.
  - **Modules:** ≤ ~200 lines each.
  - **Axioms:** final theorems may use only [propext, Classical.choice, Quot.sound]. No sorry,
    admit or axiom.
  - **Named Props:** state them on actual repo objects, never on free reals. Give each a
    docstring with the statement, the source, why it is not proved, and why it is not vacuous.
  - **Disk:** keep ≥ 2.5 GB free.
  - **Git:** push only with `git push origin HEAD:codex/mumford-branch`. Never force-push.
  - **Commit trailer:** use the attribution lines your own session specifies, and put no model
    identifier anywhere in commits.
