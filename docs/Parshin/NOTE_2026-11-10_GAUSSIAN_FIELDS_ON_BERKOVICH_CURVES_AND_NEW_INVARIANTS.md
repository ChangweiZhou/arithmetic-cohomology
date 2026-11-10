# Note (10 November 2026): Gaussian fields at all places as a source of new invariants

**Status:** discussion and research directions. This note has no new Lean theorem and changes no Lean source. Nothing here is a proved arithmetic result.

Each claim carries one of these labels:

- **[paper]** read in this session from one of the two supplied papers of D.-J. Smit.
- **[repo]** read from a named repository file.
- **[literature]** a known result quoted from memory and not re-read. Check it against the source before relying on it.
- **[derived]** a short deduction from the standard facts named.
- **[assessment]** an opinion or proposal.

**Question addressed.** The proposal is to set aside the one-dimensional lattice theta framework and define invariants of an arithmetic surface from Gaussian measures:

- at finite places, on Berkovich spaces;
- at infinite places, through limits of discrete triangulations;
- in the spirit of bosonization and the Polyakov measure;
- with arithmetic applications that need not go through Parshin's conjecture.

## 0. Summary

- The construction is sound at both kinds of place (§2).
- One real constraint applies: a centred Gaussian measure is determined by its covariance. New invariants must therefore come from nonlinear functionals of the Green functions, from non-Gaussian measures built on the field, or from coupling across places (§3).
- There is a precedent in which exactly this kind of invariant gave arithmetic results: the Kawazumi–Zhang invariant (§4).
- §5 lists three concrete candidates. §6 gives tests for whether a candidate is new and arithmetic.
- **Correction.** Earlier in this discussion I judged the idea by whether it reduces to a height or a determinant. That test was tied to Parshin's inequality. It is the wrong test for a proposal whose aim is a new invariant, and §6 replaces it. **[assessment]**

## 1. What the two Smit papers contain

**Smit 1988** (Comm. Math. Phys. 114, 645–685) **[paper]**:

- The Polyakov measure on M_g is the norm of the Mumford isomorphism (det π_*ω)^{13} ≅ K_M ⊗ O(2Δ), taken with Faltings metrics. This is the Belavin–Knizhnik theorem.
- At a K-rational point, its archimedean factor is the archimedean part of the Faltings height. This is explicit for genus 1 and 2: eqs. (4.3.1)–(4.3.3), with |Δ(τ)|(Im τ)⁶ and |χ₁₀(τ)|(det Im τ)⁵.
- The paper then *conjectures* Z = lim_K Σ_{x∈M(K)} exp(26h(x)) (eq. (4.3.7)). It notes that the density of rational points needed to make sense of this is not available.

**Smit 1992** (Comm. Math. Phys. 143, 253–285) **[paper]**:

- Equilateral triangulations correspond to Q̄-points of moduli (Belyi; Voevodsky–Shabat).
- The dynamical-triangulation sum is therefore rewritten as a sum over arithmetic surfaces, weighted by lattice volumes proportional to exp(13h(X)) (eqs. (2.41)–(2.42)).
- The paper says itself that it is "far from obvious" that this approximates the continuum measure in high genus, because algebraic points of bounded degree are badly distributed in M_g.

**Reading [assessment].** Both papers use heights as input to define a partition function. Neither proves an inequality about heights. Their mathematical core is the Mumford isometry, which is the same identity as Noether's formula.

**Earlier project work [repo].** `docs/research_archive/2026/foundations/arithmetic_cohomology_serre_parshin_v32.tex` has a "nuclear/GFF refinement" remark that uses Bochner–Minlos. Its conclusion is that the Gaussian law is "extra structure" and does not by itself give a positive polarization of a middle cohomology group. So existence of the measure was never the bottleneck.

## 2. The construction at each place

**Finite places.**

- The Berkovich curve X_v^an is an inverse limit of finite metric graphs under retraction. **[literature]**: Berkovich; Thuillier; Baker–Rumely.
- A Gaussian field on a finite metric graph is elementary: it is a Brownian-type process on each edge, with covariance the graph Green function for a chosen measure.
- Branches off a subgraph are trees and carry no current. So for a measure supported on the skeleton, the Green function of the larger graph restricts to that of the smaller one. **[literature]**
- Hence the field on the larger graph restricts to the field on the smaller one. This is the Kolmogorov consistency condition, and it defines the field on X_v^an. **[derived]**
- For a point x with retraction r(x) to the skeleton, the variance at x is the variance at r(x) plus the path length from r(x) to x. **[derived]**
- So along a branch towards a classical point the variance grows linearly without bound. The field is not defined pointwise at classical points. The 2D free field is distribution-valued in the same way. The Berkovich field is the exact branching model of the 2D field. **[assessment]**

**Infinite places.**

- Discrete Gaussian fields on finer and finer triangulations of a fixed Riemann surface converge to the continuum free field. **[literature]**
- If one sums over random triangulations, as in Smit 1992, the limiting object is Liouville quantum gravity. **[literature]**: Le Gall; Miermont; Miller–Sheffield.
- Polyakov's measure has been made rigorous on compact surfaces of genus ≥ 2 by Guillarmou–Rhodes–Vargas, *Polyakov's formulation of 2d bosonic string theory*. **[literature]**

**What bosonization gives at one archimedean place [literature]** (Alvarez-Gaumé–Moore–Vafa; Alvarez-Gaumé–Bost–Moore–Nelson–Vafa; Verlinde–Verlinde). The free boson with circle target has a partition function that factorizes into:

- **zero modes:** a Gaussian sum over H¹(X_σ, ℤ) with the Hodge metric, i.e. the period-lattice theta function;
- **oscillators:** (det′Δ/Area)^{−1/2}, i.e. analytic torsion.

The bosonization formula ties these to Faltings's δ. This is what `RequestProject/Archimedean/WentworthConstants*.lean` formalizes at the level of constants. **[repo]**

## 3. The one structural constraint

A centred Gaussian measure is determined by its covariance. Every invariant of the field itself is therefore a functional of the Green functions: Arakelov's at infinite places, Zhang's on the reduction graph at finite places. **[derived]**

This does not rule out new invariants. It says where they have to come from **[assessment]**:

1. **Nonlinear functionals of the Green function.** These are Feynman-graph integrals, called modular graph functions in the string literature.
2. **Non-Gaussian measures built on the field.** Gaussian multiplicative chaos and Liouville theory.
3. **Coupling across places** into one global number.

## 4. Precedent: the Kawazumi–Zhang invariant

All of the following is **[literature]**.

- Zhang introduced φ(X) as the archimedean local term in his formula for the height of the Gross–Schoen cycle (Invent. Math. 2010). Kawazumi found it independently.
- D'Hoker and Green identified the same function as the genus-two two-loop string integrand (*Zhang–Kawazumi invariants and superstring amplitudes*).
- Its finite-place counterpart, Zhang's graph invariant φ(Γ), is the same integral of Green functions on the metric graph.
- Amini–Bloch–Burgos Gil–Fresán, *Feynman amplitudes and limits of heights*, proved that archimedean height pairings on degenerating curves converge to Feynman amplitudes on graphs. This is the "discrete limit" picture as a theorem.
- Positivity and asymptotics of φ are inputs to uniform Bogomolov-type results (Wilms; de Jong–Shokrieh; Yuan).

**Conclusion [assessment].** An invariant of exactly the proposed type has already produced arithmetic results, and not through Parshin's inequality. The known consequences are lower bounds of Bogomolov type.

## 5. Three concrete candidates [assessment]

1. **Adelic modular graph functions.**
   - *Definition.* For a Feynman graph G, define I_G(X_v) at every place by the same integral of products of Green functions: over the reduction graph at finite places, over X_σ at infinite places. Form the global number Σ_v I_G(X_v)·log Nv + Σ_σ I_G(X_σ).
   - *Question.* Which combinations are heights of natural cycles? Zhang's theorem is the first case: the φ-diagram corresponds to the Gross–Schoen cycle. Modified diagonals on Xⁿ are the next test.
   - *Status.* A conjecture-generating programme, not a known result.
2. **Multiplicative-chaos and Liouville invariants.**
   - On the Berkovich curve, multiplicative chaos built on the field of §2 is a multiplicative cascade on a tree, giving a random measure on classical points.
   - Its critical parameter depends on the branching number, i.e. on the residue field size q_v. It therefore sees q_v in a way that (length)·log q_v does not.
   - The archimedean counterpart is the Liouville partition function.
   - This is the most genuinely new candidate and the most speculative.
3. **Extreme values.** The law of the maximum of the field over the skeleton. It is cheap to compute. No arithmetic meaning is known to me.

## 6. Tests for "new and arithmetic"

These replace the determinant test.

1. **Independence.** The invariant is not a function of h_F, ω², δ_v, δ_F, φ, ε, λ. This can be checked numerically in genus 2.
2. **Base change.** After normalizing by the degree of the field, it is invariant under base change.
3. **Degeneration.** The archimedean invariant degenerates to the graph invariant, in the sense of the Amini–Bloch–Burgos Gil–Fresán theorem.
4. **A global statement.** It enters an identity with the height of a cycle, or a positivity statement.

Test 4 is where expectations should stay modest. An invariant becomes an arithmetic result only when it appears in such a statement. **[assessment]**

## 7. Suggested first experiment

Compute the next modular graph function (beyond φ) on the genus-two reduction graphs at a finite place, and run test 1 against Zhang's invariants φ, ε, λ.

Reusable project infrastructure **[repo]**:

- the Green-function and Quillen/Wentworth material under `RequestProject/Archimedean/`;
- the graph-energy and tropical material under `docs/Parshin/` (for example `GENUS3_TROPICAL_THETA_2_BASIS.md`).

The lattice theta rows are not needed for this direction.
