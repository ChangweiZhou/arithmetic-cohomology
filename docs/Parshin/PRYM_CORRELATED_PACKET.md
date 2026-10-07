# The complete corrected Prym packet

The next target is the packet minus its complete RR remainder. An independent
constant lower wall for analytic torsion is not needed to rewrite that combined
quantity, and the separating calculation in the other chat shows why such a wall
can be the wrong intermediate goal. The combined arithmetic upper bound itself
remains open. This iteration constructs its actual line and rational sections,
checks the vertical correction, and gives a more precise Petri section consumer.

The package is `RequestProject.Parshin.PrymCorrelatedPacket`, namespace
`ArithCoh.Parshin.PrymCorrelatedPacket`. It extends the preceding
[PrymAdelicPacket iteration](PRYM_ADELIC_PACKET.md) without changing its sources.
The geometric and analytic producers remain explicit standard inputs, as
requested for this stage of the project.

## Complete remainder cancellation

Write `N` for the positive number of root blocks, `q_2,q_eta` for Quillen
determinant degrees, `V_eta` for the root DRR pairing degrees
`deg <omega tensor eta,eta>`, and `U` for the
common genus constant line with degree `kappa*d`. Retain each individual RR
error `epsilon_2,epsilon_eta`. The corrected scalar is

    Cbar = q_2 - (6/N) sum q_eta + (3/N) sum V_eta
           + (5/12) deg U - (epsilon_2 - (6/N) sum epsilon_eta)/12.

`CorrelatedLedger.lean` proves that this is exactly `B-Rtot/12`. Here `Rtot`
includes all analytic metric changes, symmetric-square log2 normalization,
finite H1 torsion, source/target integral discrepancies, and individual RR
errors. The cancellation would fail if the corresponding remainder terms were
omitted. It does not require independent bounds on any canceled term.

From every individual RR identity

    12 q_2   = 13 W + D + deg U + epsilon_2,
    12 q_eta =    W + D + 6 V_eta + deg U + epsilon_eta,

Lean derives `12 Cbar = 7 W - 5 D`. The combined identity and desired inequality
are not supplied as hypotheses of this derivation. The actual geometric RR
identities are still inputs; this is their checked tensor arithmetic consumer.
`ActualBridge.lean` derives the same cancellation for actual metric shifts of
metrized fractional ideals and for the complete direct-image comparison.

Thus the old strategy of bounding `B` above and `Rtot` below separately is
optional. Bounding `B-Rtot/12` directly is sufficient. This corrects the strategic
reading of the previous report; its earlier conditional implication remains
valid, but an independent torsion lower wall is not an intrinsic additional
requirement of the correlated route.

## Actual corrected arithmetic line and sections

For 63 roots set

    HQ = lambda_2^63 tensor product_eta lambda_eta^(-6),
    C  = HQ^12 tensor (product_eta V_eta)^36 tensor U^315
         tensor epsilon_2^(-63) tensor (product_eta epsilon_eta)^6.

`CorrectedLine.lean` constructs this as an actual metrized nonzero fractional
ideal over a number field. Its lattice and every log metric are obtained from
the input lines by the indicated products, inverses and powers. No arbitrary
metric is chosen to force the desired degree. Tensor-degree compatibility gives
`deg C = 756 Cbar`; the individual RR equalities then give

    deg C = 441 W - 315 D,
    W <= 3 D + H  iff  deg C <= 1008 D + 441 H.

`SectionTensor.lean` proves finite and archimedean section compatibility for
actual tensor products, duals, powers and finite tensor products.
`CorrectedSection.lean` constructs the literal nonzero number-field section

    sHQ = s_2^63 product_eta (s_eta^(-1))^6,
    sC  = sHQ^12 (product_eta v_eta)^36 u^315
          (e_2^(-1))^63 (product_eta e_eta)^6.

Its signed finite-section and archimedean norm contributions have the same
coefficients as the line construction. The proved number-field product formula
therefore applies to one common rational section. Independently favorable local
frames still require their transition costs, as in the preceding iteration.
These are actual sections of the supplied line models, not constructed sections
of a geometric Prym family.

`IntegralComparison.lean` also constructs the error-free corrected object from
genuine invertible modules. Each individual supplied integral DRR linear
isomorphism is transported by an explicit tensor map. Its resulting Picard
class is the class of

    A^441 tensor Delta^(-315),
    A = <omega,omega>,  Delta = O(discriminant).

A final linear equivalence is selected from that proved class equality. This
last selection is noncanonical and supplies no isometry. It is not a natural
DRR transformation or a geometric determinant producer. The metric DRR theorem
for regular semistable arithmetic surfaces includes a universal genus constant;
we retain it as `U`, rather than assigning its degree zero. The standard source
is [Weng, Omega-admissible theory II, section 1.6](https://www2.math.kyushu-u.ac.jp/~weng/mathann.pdf).
The author's numerical metric convention has not been identified with every
metric convention used here. Stable-to-regular model comparisons also remain
part of the geometric adapter.

## The vertical correction removes the label dependence

`VerticalCorrection.lean` works in actual additive class groups, separately from
arithmetic degrees. Starting with individual class inputs (with the mixed pairing vanishing in
the stated algebraic boundary model)

    4 q_eta = 4 lambda - r_eta,   2 V_eta = -r_eta,
    target = 13 lambda - delta,

it derives for any finite number `N` of roots

    12 HQ + 36 sum V_eta = 84 N lambda - 12 N delta
                         = 7 N W - 5 N delta

when the algebraic Noether relation `W=12 lambda-delta` is supplied. The pairing
relation also follows from supplied exceptional-divisor identities and an actual
bi-additive map, after explicit torsion-free cancellation.

In the tame irreducible one-node case the existing 32-moved-label census and
individual geometric pullbacks yield

    12 HQ = 5292 lambda - 468 delta_0,
    36 sum V_eta = -288 delta_0,
    corrected class = 5292 lambda - 756 delta_0.

For ordinary separating inputs the same corrected coefficient is `-756 delta_1`.
These are checked class calculations, not metric identifications. The general
arithmetic DRR pairing includes the mixed term `<omega,eta>`; its algebraic
vanishing here does not prove that an arithmetic metric degree vanishes. The published
quarter and half ramification inputs come from
[Farkas and Ludwig, Propositions 1.6 and 1.7](https://ems.press/content/serial-article-files/31723?nt=1),
on their characteristic-zero partial compactification. No full-boundary or
dyadic extension of those root inputs is inferred here.

## The remaining Petri section estimate

Let `P=det f_*omega^2 tensor (det f_*omega)^(-4)` be the genus-three Petri line,
with a nonzero common section `s` on a nonhyperelliptic generic fiber. For actual
arithmetic line models construct

    model = P^588 tensor Delta^(-168),
    E = C tensor model^(-1).

`PetriTarget.lean` retains the entire arithmetic degree of `E`, including every
integral and metric discrepancy. Suppose the geometric finite divisor adapter
provides

    finiteSectionDegree(P,s) = I_hyp + 2 D_1,
    deg Delta = D_0 + D_1.

The product formula proves the exact equivalence

    deg C <= 1008(D_0+D_1) + 441 H
      iff
    I_hyp - infiniteSectionLogNorm(P,s) + deg E/588
      <= 2 D_0 + 3 H/4.

The separating contribution cancels against its budget share because its Petri
order is twice `D_1`. The interior hyperelliptic contribution remains visible.
This equality does not justify dropping it from an upper estimate.
For compatible Quillen determinant metrics the formal DRR model instead is

    model_Q = P^588 tensor Delta^(-168) tensor U^147.

Using `E_U=C tensor (P^588 Delta^(-168) U^147)^(-1)` replaces `deg E/588`
by `deg E_U/588 + deg U/4`. A bare algebraic Picard equality cannot erase this
metric constant. The code constructs both actual comparison lines and proves
this adjustment. The global bound on the resulting combined interior and norm
cost is an explicit unresolved premise of the height consumer.

The finite Petri order input has a useful arithmetic scope:
[de Jong, Proposition 9.6](https://arxiv.org/pdf/1711.02990) applies to stable
genus-three curves over arbitrary DVRs with smooth nonhyperelliptic generic
fiber. It does not require excluding residue characteristic two or requiring a
regular total space. Its primitive normalization of the modular section avoids
introducing a spurious dyadic term into that identity. This scope statement does
not extend the separate tame Prym-root class formulas to residue characteristic
two, and the actual Petri/RR/model comparison producers are still needed.

## What generalizes and what does not

`RankNormalization.lean` proves actual unordered monomial counts on `g-1`
symbols. Given the standard geometric ranks and individual block determinant
formula as inputs, the target/source rank ratio is

    3(g-1) / (N g(g-1)/2) = 6/(N g).

The block exponent `g` therefore always leaves the average `6/N`. After all
measured source, target and symmetric-quotient metric corrections are retained,
the same individual RR consumer gives `7 W - 5 D` for every genus at least two.
The conditional standard mixed-monomial metric input gives normalized correction
`3(g-1)(g-2)/(2g) d log 2`, specializing to `d log 2` in genus three. Neither the
root-count expression `2^(2g)-1` nor these dimension calculations construct a
Jacobian torsion scheme or a geometric metric producer.

`PetriRank.lean` separately checks the limitation: the ordinary canonical Petri
source has `g(g+1)/2` monomials, equal to bicanonical rank `3(g-1)` only for
`g=2` or `g=3`. For `g>=4` it has strictly larger rank. The genus-three square
Petri determinant and its section cannot simply be reused in higher genus.

After full RR correction, the class/degree of the corrected line is independent
of the auxiliary roots. This is a consistency result and a precise interface,
not new global positivity. Any gain from redundancy must enter through a
nontrivial common-section norm or discrepancy estimate, rather than through the
now-canceled formal class alone.

## Coordination and the outstanding theorem

The other chat finalized the separate [PrymSeparatingRR package](PRYM_SEPARATING_RR.md).
Under its individual trace, norm and extending RR comparisons it derives

    rho = -(7/9) L + (15/7) log L + O(1),
    log Q = -(8/3) L + (30/7) log L + O(1),
    B_L2 - rho = -(5/9) L + O(1).

For `L` tending to infinity, a constant positive lower bound on `Q` fails under
those supplied asymptotic inputs, while the correlated budget has favorable
upper behavior. These are conditional local conclusions; neither package
identifies the parameter `L` with global boundary mass. The shared full build
includes both packages and preserves the other chat's frozen source/report
hashes.

The remaining mathematical target is a global bound for the combined Petri
section cost displayed above, with actual geometric identifications. The
unmerged Sparkie S6 producer still needs root extensions, Deligne/DRR and metric
adapters before it instantiates this arithmetic-line consumer. This iteration
does not prove a new unconditional arithmetic BMY inequality.

## Verification

Lean 4.28.0 full `lake build` passed with **9043 jobs**, including the frozen
PrymSeparatingRR package. The focused CorrelatedPacket/audit build passed with
**3504 jobs**. Ten proof modules contain **86 public theorems, 22 definitions,
6 named instances and 3 abbreviations**, plus one private helper theorem.
A separate fresh Lean run returned all **117** requested public axiom receipts,
with only `propext`, `Classical.choice` and `Quot.sound` as needed. The package
has no compiler or linter warnings. Older dependency warnings remain in the logs.
The whole-project source gate passed across **1017 Lean files**.

The other chat's 15 frozen source/report/log hashes still match its manifest;
its existing fresh 50-receipt audit log was also rechecked successfully. Its
report and validation files were not edited. No new commit or push was made
in this iteration.

[The validation manifest](PRYM_CORRELATED_PACKET.validation.json) binds the
sources, report, build logs and fresh audit receipts to their SHA-256 hashes.
The gates check this supplied-input consumer, not the missing geometric
producers or the unresolved arithmetic upper inequality.
