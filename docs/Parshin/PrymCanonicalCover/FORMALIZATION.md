# Canonical ramified covers: verified algebra and remaining geometry

This iteration extracts mathematical content from the two chat feedback notes
of 2026-10-07 and the subsequent subjective project assessment. The notes are
source material, not proof certificates. The scope is understanding covering
and multiplication mechanisms; it does not establish an arithmetic BMY or a
conductor-only estimate on the whole genus-three moduli space.

## Mathematical assessment

The canonical double cover attached to a smooth curve and a reduced quadratic
differential is classical. For genus three its expected genus is nine. The
double-conic equation makes this cover particularly explicit:

\[
q=XZ-Y^2=sw,\quad w^2=F(X,Y,Z),\quad z^2=w
\quad\Longrightarrow\quad
q=sz^2,\quad z^4=F.
\]

The productive new link is multiplication, rather than another favorable
numerical slope. In the local adjunction coefficient convention, a section
pair \((a,b)\), with \(a\) linear and \(b\) quadratic on the base curve, is
represented by \(za+b\). Its product is

\[
(a,b)(c,d)=(wac+bd,\ ad+bc).
\]

The invariant block therefore factors as multiplication on the base curve
followed by multiplication by the branch section \(w\). The existing Petri
determinant \(s\) belongs to the intermediate six-dimensional multiplication
map. The ambient invariant product block is not a six-by-six map with that
determinant: geometrically its target has dimension fourteen. Branch section
frames and metrics have to be retained.

The negative deck action on local differential coefficients is essential.
The three odd coordinate quadratics \(Xz,Yz,Zz\) represent invariant
coefficients; the six even quadratics represent anti-invariant coefficients.
The global equivariant adjunction identification is still a realization gap.

## Lean construction

The implementation is under `RequestProject/Parshin/PrymCanonicalCover/`.

* **Quadratic:** constructs the coefficient algebra with \(z^2=w\), proves its
  equivalence with the actual polynomial quotient, and gives its basis
  \(1,z\), finite/free module structure, involutions, and invariant products.
  Quotient equivalence does not require a field, irreducibility, or unit \(w\).
  Eigenspace separation explicitly requires multiplication by two to be
  regular. Characteristic zero alone on an arbitrary ring is insufficient;
  unit two, or characteristic zero together with no zero divisors, suffices.
* **FrameChange:** constructs unit changes \(w'=u^2w,\ z'=uz\), including
  inverse and cocycle laws and involution compatibility. It derives the
  coefficient transition matrix and its determinant \(u\). This is a local
  coefficient frame calculation, not an identification of Hodge metrics.
* **Coordinates:** constructs both substitutions between the ordinary
  two-equation quotient and the monic quadratic extension of the existing
  weighted double-conic coordinate ring, and proves both inverse laws. Thus
  the \((2,4)\) presentation is derived rather than assumed.
* **Sections:** embeds the three linear and six quadratic base sections into
  the actual covering algebra, derives the full multiplication law, and
  identifies the invariant product with \(w\mu_C\). It retains the verified
  Petri determinant. Branch multiplication preserves the original kernel
  when the branch section is regular; that regularity is explicit.
* **DegreeTwo:** enumerates all ten ordinary quadratic monomials and proves
  that the nine section generators exhaust their image in the actual
  coordinate quotient. The remaining monomial is eliminated by
  \(XZ=Y^2+sz^2\). This constructs a basis of the complete coordinate-ring
  degree-two piece, without assuming the desired rank.
* **Infinity:** proves the actual substitutions \(r=u^2,\ z=u\zeta\), reversible
  only when \(u\ne0\), and proves that the central projective equations
  \(\zeta^2=q,\ F=0\) have Jacobian rank two at every nonzero homogeneous
  solution over a characteristic-zero field. This includes the charts at
  infinity and reuses the already verified branch derivative certificates.
* **Uniformity:** gives explicit logical and metric counterexamples, and the
  numerical invariance of slopes under common degree scaling. These are
  tests of inference rules, not counterexamples consisting of Prym curves.

The umbrella imports every implementation module. The kernel audit includes
private and generated declarations and traverses their transitive axiom
dependencies. Exact counts and source fingerprints are in `verification.json`.

## What the feedback gets right

Family-dependent constants cannot simply exchange quantifiers to become a
uniform constant. The Lean counterexample partitions all points into
infinitely many infinite families, each bounded, while the whole function
is unbounded. Finitely many covering families do give a uniform bound.
On a finite parameter set every real-valued excess has a bound, so such a
familywise conclusion alone can have little quantitative content.

Surjectivity is also insufficient for a quantitative determinant estimate.
The formal counterexample constructs actual bijective continuous linear
maps on the fixed real normed line whose determinant and operator norms are
arbitrarily small. Extra integral and Hermitian geometry may provide further
constraints, but they are not consequences of surjectivity alone.

If stable Hodge and boundary degrees both multiply by the degree of a base
cover, their geometric slope and linear slope-budget sign are unchanged.
The Lean statement proves this calculation from supplied degrees; it does
not prove geometric pullback of stable bundles or disregard node thickness.

The quoted corrected packet identity is already present as
`PrymCorrelatedPacket.correctedLine_RR_degree`: it derives
\(441W-315D\) from the individual, explicitly supplied RR identities, rather
than assuming the final packet identity. It provides an identity, not an
upper bound. The existing Horikawa package likewise distinguishes its
coefficient-three balance equivalence from a proof of either global target;
its compact-locus equivalence retains a bound on the archimedean correction.
This iteration does not count those rewritings as new single-sided savings.

The existence of smooth genus-three Kodaira fibrations also prevents the
proposed universal geometric test-curve inequality with vanishing boundary
and positive Hodge degree. This literature fact is reviewed below; it is not
an additional Lean existence theorem in this package.

## What remains unproved

The cover is attached to **a pair \((C,w)\)**, not to \(C\) alone. Qualitative
Bertini supplies a suitable section in characteristic zero; it supplies no
uniform arithmetic bound on the section or its branching discriminant.
The new ramified Prym has dimension six, distinct from the unramified Prym
surfaces of dimension two in the existing 63-root packet.

The package has not constructed the smooth projective curve, proved flatness
or properness of the rescaled family, identified a stable/normalized model,
or identified the degree-two coordinate piece with geometric
\(H^0(\omega_Y)\). Its nine-dimensional polynomial module and rank-two
Jacobian certificates are concrete inputs to those further constructions.
The geometric genus-nine conclusion is not inferred in Lean from the
dimension of this unrecognized module.

There is no construction of the corresponding arithmetic models, no
uniform branching-discriminant budget, no comparison of actual integral
Hodge lattices or intrinsic Arakelov/Quillen metrics, and no global saving
after subtracting these costs. General degree-\(e\) cyclic-cover formulas
are mathematically valid under tame reduced branching, but the new Lean
construction here is the explicit degree-two case. Without roots of unity
over the field of definition, distinguish a \(\mu_e\)-cover from a constant
cyclic Galois action.

The project's subjective percentage scores are not mathematical assertions.
The assessment's `bacd8e77` checkpoint also predates the existing verified
Roth and sharp fixed-pencil slope package at `2c28837`. That newer package
retains explicit Roth and actual model/metric comparison assumptions.

## Primary literature checked

These references assess the paper-level claims; they are not used as new
axioms or substitutes for the Lean proofs above.

* [Bainbridge--Chen--Gendron--Grushevsky--Möller, *Strata of k-differentials*](https://arxiv.org/pdf/1610.09238),
  section 2.1 and Proposition 2.4: canonical cyclic covers of differentials.
* [Ambro, *Cyclic covers and toroidal embeddings*](https://arxiv.org/pdf/1310.3951),
  introduction: differential eigensheaves of cyclic covers. The stated
  pluricanonical decomposition follows for reduced branching.
* [Flapan, *Monodromy of Kodaira Fibrations of Genus 3*](https://arxiv.org/pdf/1709.03164),
  Proposition 2.1 and Remark 2.3: smooth genus-three Kodaira fibrations exist.

The decisive open estimate is unchanged: local structure and identities do
not yet provide uniform arithmetic control after all lattice, branch, field,
and metric costs are included.

## Verification

The focused kernel audit passed all **354 declarations in seven implementation
modules**, including private and generated declarations. Their transitive
axiom dependencies are exactly `propext`, `Quot.sound`, and `Classical.choice`.
This count includes definitions and auxiliary declarations, not just theorems.
The focused Lake build completed **3445 jobs**.

The joint ordinary default-target Lake build completed **9503 jobs**,
including both the canonical-cover and independently owned FermatVojta audit
markers. All snapshotted project Lean sources and build configurations stayed
unchanged during that build. The static source scan passed on
**1477 Lean files**. Valid Lake cache entries
were reused; this was not a build from an empty cache. The static scan is a
separate token check, not an axiom audit of the entire repository.

`verification.json` records the nine owned Lean source hashes, configuration
hashes, official compiler hash, joint source fingerprint, audit counts, and log
hashes. `kernel-and-types.log` preserves the new audit output and the precise
types of the main results, including their remaining hypotheses.
