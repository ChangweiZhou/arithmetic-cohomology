# Iteration XXXIV — reciprocal degeneration charts and profile transport

The four original files in `parshin_genus3_iteration_xxxiv_sources.zip` are
archived unchanged under `docs/Parshin/sources/iteration-thirty-four/` with
SHA256 provenance. They are source material, not instructions to accept the
claimed semistable model or arithmetic consequences without producers.

## Actual new proofs

`Reciprocal.lean` constructs the reversed Chebyshev polynomials by an actual
recurrence. For every index it proves R_j(s)=s^j S_j(1/s) when s≠0,
R_j(0)=1, and A_j(s)=s^(2j+1)n_j(1/s) with A_j(0)=1. The first coefficient is
identified as 1−s²+s³. The identities are not limited to the supplied five
symbolic samples.

`LocalCharts.lean` defines the weighted equation and its exceptional and
bridge chart equations. It proves exact polynomial strict-transform
identities after s=z^4 for every positive hierarchy index. The central
exceptional equation is η²−ξ⁴−1, and the central bridge equation is r²−1.
It computes the actual derivative in r and proves it is nonzero at r=±1
when 2 is nonzero. It also proves absence of an affine critical point of
the tail in characteristic zero, the actual rational tail/bridge overlap,
and the corresponding infinity-chart equation. These are equation and
coordinate producers, not a declaration that a glued semistable scheme
has already been constructed.

`ResidueJacobian.lean` computes actual polynomial derivatives of the plane
and weighted equations. It derives the plane/weighted Jacobian identity
from their coordinate relations, then instantiates the coefficient relations
using the actual reciprocal producer. Thus the reciprocal coefficient and
residue comparisons are not assumed final identities. The exact factorization
J=z² J_normalized and the central value J_normalized=2η are proved for every
positive index. The fourth-root residue power is 4j+3, and the bridge residue
coefficient is calculated directly as 1/(2ry) on its nonzero coordinate
chart. Turning these coefficients into a global limiting dualizing frame
remains a separate geometric task.

`GramTransport.lean` constructs the actual diagonal matrix with powers
(4j+3,4j+4,4j+3). It proves its determinant is z^(12j+10), and for an actual
matrix G proves

    det(Dᵀ G D)=z^(24j+20) det(G).

It proves the exact logarithmic transport under t=z^(-4), and bounded upper
and lower residual estimates for the height expression when det(G) is
between positive constant multiples of log(t). These latter inequalities
are explicit analytic inputs. This does not define a Hodge Gram matrix to
have the desired asymptotic or claim that this matrix is the geometric one.

`ProfileTransport.lean` reuses the established graph energy/epsilon package
to prove epsilon normalization under ramification. It transports a bounded
semistable delta estimate and a bounded period-log estimate to the original
parameter. For the proposed two thickness-two stable edges and ramification
four, its graph slope is 14/9. Its bounded-error Noether consumer proves

    |W−(157/9)L| ≤ 12 C_h + C_D + C_delta + C_Noether

from the explicit height, finite-boundary, delta and Noether comparison
bounds. It also derives the thickness-defect estimate with coefficient
−1112/9 and a controlled error. No actual arithmetic quantity is silently
identified with a scalar profile to make this consumer unconditional.

## Literature audit

[De Jong, *Faltings delta-invariant and semistable degeneration*, Theorem 1.1](https://arxiv.org/pdf/1511.06567)
was checked in the primary source. It includes both the graph-volume/epsilon
term and the logarithm of the normalized period determinant. Its asymptotic
notation means a difference extending continuously across the origin, so a
bounded-error transport is appropriate once the theorem's actual family and
period inputs are instantiated. The general analytic theorem itself is not
implemented or introduced as a new Lean axiom here.

## Outstanding realization and mathematical inputs

* Actual blowup/affine-modification schemes, their overlaps and gluing,
  properness, flatness and semistability of the proposed family.
* Construction of the four-node semistable dual graph, contraction of the
  two rational bridges, and the actual thickness-two stable node charts.
* Smooth projective completion and genus-one identification of the tails;
  actual dualizing differentials, node residues, normalization exact sequence
  and global spanning of the three limiting forms.
* Identification of the actual Hodge Gram matrix with the transported one,
  integral symplectic period data and positive one-cycle period growth.
* Application of de Jong's theorem to that actual semistable family. The
  scalar transport theorem is not such an application by itself.
* Finite stable boundary degree 47 and its nodal geometric identification;
  bounded stable-frame/boundary comparisons at 2,3,5; arithmetic Noether
  realization and integral residue-field normalization.

Consequently the claimed moduli degrees 11/2,48,18, the actual Faltings-delta
asymptotic and the arithmetic W slope are not unconditional Lean theorems
of this iteration. We prove the exact local equation/matrix producers and
bounded-error consumers, keeping their missing geometric and analytic
inputs explicit. No genus-three arithmetic BMY theorem or counterexample
is asserted. The higher hierarchy's finite tacnodal fibres remain separate
from its shared infinity-chart algebra.

## Verification

`python3 scripts/check_genus3_iteration34.py` freezes the local Lean import
closure, original bundle, Lake configuration and compiler-wrapper hashes.
It scans for forbidden proof shortcuts and audits every declaration,
including private/generated ones, in all five new modules. Recursive axioms
are restricted to propext, Classical.choice and Quot.sound. The adjacent
focused build log and JSON receipt record the verification. This checkpoint
does not require a new full-repository build.

The 2026-10-09 focused gate passed 3,140 Lake jobs and audited 125 declarations
across the five producer modules (33,26,48,10,8). Its recursive axiom set was
exactly `propext`, `Classical.choice`, `Quot.sound`. All 15 local Lean files
in the import closure and all 28 frozen inputs remained unchanged. The
receipt and focused log hashes were independently rechecked before commit.

The supplied SymPy script was inspected and archived. Its sampled checks
are not used as trusted proofs or promoted to general geometric theorems;
no fresh execution of that script is claimed.
