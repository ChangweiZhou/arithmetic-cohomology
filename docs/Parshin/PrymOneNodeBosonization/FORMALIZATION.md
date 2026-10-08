# One-node retry using bosonization and Faltings

This iteration makes a more precise attempt than the generic comparison
residual of PrymOneNodeComparison. It produces coefficients from individual
Faltings/Hodge and RR comparisons, constructs an evaluation determinant
producer, and identifies a normalization issue. It does NOT construct the
underlying spectral theory or all the geometric DRR isometries in Lean.
All analytic foundations are hypotheses, not new project axioms.

## 1. An actual evaluation determinant producer

Faltings, *Arakelov geometry on degenerating curves*, section 6, printed
page 81, expresses determinant-cohomology norms through periods, Green
terms and an evaluation determinant. In the convention inspected there,
write G for the entire indicated Green/fiber sum. The norm has the form

    N = c sqrt(det Y) exp(G) / |det E|.

EvaluationMetric starts from this unsquared norm equality and a bounded
positive comparison factor c. It constructs an exponential diagonal
normalizer D from individual frame rates a_i,b_i and proves

    E(x) D(x) -> E0, det E0 != 0
    => log |det E(x)| = (sum a_i)L + (sum b_i)log L + O(1).

It derives eventual invertibility and the determinant expansion from the
matrix limit; the desired logdet profile is NOT an input. Period and Green
profiles then give

    log N = (aY/2+aG-sum a_i)L
            +(bY/2+bG-sum b_i)log L+O(1).

The actual curve norm equality, Green/period profiles, and normalized
matrix limit still need geometric realization. This is a matrix/metric
producer with explicit foundations, not an actual curve construction.

## 2. Faltings/de Jong in a fixed regular-frame convention

Use L=-log|t| for the BASE one-node plumbing parameter, and unsquared norm
logs. The Hodge and delta profiles are

    h1 = (1/2)log L+O(1),
    delta_F = (11/9)L-6log L+O(1).

The individual comparison 12a1=12h1+delta_F+c gives

    a1=(11/108)L+O(1).

NodeRR proves the cancellation of the loglog term from these primitive
inputs. It does not assume the final base Quillen coefficient. Source:
[de Jong, equations (1.4)-(1.7)](https://arxiv.org/pdf/1511.06567).
Faltings's supplied 2021 PDF, printed page 83, was also visually checked:
the term is MINUS six log(det Y). PDF text extraction loses that sign.

The individual extending twelfth-power comparisons used here are

    12a_eta = 12a1+6v_eta+e_eta,
    12a2 = 156a1-12L+e2.

These must be actual metrized comparisons in compatible stable frames.
Algebraic Picard relations alone do not imply them. The discriminant
frame and base plumbing length must use the same convention; replacing
t by s^2 doubles every linear-in-L coefficient.

## 3. Raw negativity is removed by the retained vertical correction

For the raw packet calculation ONLY, supply 32 ramified labels and the
individual metric profiles v_eta=-L/4+O(1) on them, bounded profiles on
the other labels, and bounded individual e_eta,e2. Then the producer gives

    sum v_eta = -8L+O(1),
    sum a_eta = (29/12)L+O(1),
    a2 = (35/108)L+O(1),
    rawCost = -a2+(2/21)sum a_eta = -(71/756)L+O(1).

The source census is 30 toric, one Wirtinger and 32 ramified roots; thirty
rank-one Hodge degenerations give root Hodge norm sum15 log L and full
symmetric source45 log L. Ramified/ordinary roots may not be assigned a
common Quillen slope. The algebraic ramified-class comparison is discussed
in [Farkas-Ludwig, propositions 1.6-1.7](https://arxiv.org/pdf/0804.4616).
Its metrized realization remains a hypothesis here.

With ALL vertical and RR errors retained, the exact equality is

    correctedCost = -a2+(2/21)sum a_eta-(1/21)sum v_eta
                    +(e2-(2/21)sum e_eta)/12
                  = L-7a1.

This cancellation needs NO boundedness assumption on the retained errors
and NO root/vertical asymptotic: it follows from the individual equations.
The full profile is therefore

    correctedCost = (31/108)L+O(1).

It has no loglog term, and it diverges positively. This rejects an inference
of a favorable negative local contribution from the raw packet. It does
not disprove a global arithmetic inequality or give a global upper bound.

ActualCost connects this scalar expression to the repository's genuine
correctedLine tensor object over a number field:

    -logMetric(correctedLine)/756
      = correctedCost-(5/12)logMetric(constantLine).

The constant line is retained; a bounded constant-line norm leaves31/108
unchanged. All finite fractional ideals stay in the actual tensor line.
This theorem DOES NOT prove that the supplied lines are geometric Quillen
lines, nor bound the finite lattice/index contribution.

KernelBridge further composes the individual-comparison producer with the
previously constructed induced-kernel comparison. If the supplied kernel
line is realized with log norm44 log L+O(1), the old measured residual has
the DERIVED profile

    residualCost = (31/108)L-(88/63)log L+O(1).

No final residual coefficient is assumed. Its logarithmic term cancels
the kernel's +(88/63)log L contribution in the complete cost. Identifying
the supplied kernel-line metric with the actual upstream plumbing Gram
metric remains an explicit realization task.

## 4. Bosonization retains the actual partition ratio

BosonizedCost constructs the Quillen packet from supplied L2 fractional
lines via the individual spectral norm changes

    log norm Q = log norm L2 - (1/2)log T.

For the actual positive normalized ratio

    Qpart = exp((5/2)P) (product Z_eta)^(2/21) / Z2,

the individual integrated bosonization equations and scalar delta
converter yield

    rho = C3+(5/24)delta_F+(1/2)log Qpart,
    packetCost_Q = packetCost_L2-rho.

The scalar contribution is consequently

    rho = (55/216)L-(5/4)log L+(1/2)log Qpart+O(1).

This does NOT bound Qpart from below. The partition is not defined by the
desired expansion. Sources: [Wentworth, higher-spin bosonization (1.3)](https://math.umd.edu/~raw/papers/bose2.pdf) and the supplied spin-one PDF
*bose (1).pdf*, equation (1.1). The integrated geometric formula, positive
partition construction, nonspeciality and integration theorem remain
foundations; no Dolbeault operator was constructed in this package.

If actual target L2 norm has profile alpha L+beta log L+O(1), the root Hodge
norm sum has profile15 log L+O(1), and the raw Quillen profile above is
realized, the positive partition ratio has the DERIVED profile

    log Qpart = (-9/28-2alpha)L+(75/14-2beta)log L+O(1).

Thus a useful partition estimate is an estimate for the actual target
metric and associated theta/Green data; positivity alone supplies none.
The raw Quillen profile hypothesis in this theorem is separately produced
by NodeRR from individual RR and vertical inputs, not independently proved
for geometric curves. That realization must be supplied to compose them.

## 5. Normalization and double counting

FaltingsShift retains the literal printed Jorgenson squared-norm equation
as a CONDITIONAL algebraic API, with separate genus and scalar constants:

    gamma = ordinary log norm F - ordinary log norm Q
          = -c_Delta/2-log(2pi)
          = (delta_F-a(g))/12-log(2pi)/3.

On the supplied corrected tensor object this shift changes its normalized
negative-log cost by -5gamma. This deduction does not certify the printed
equation as a geometric metric comparison. The addendum modules now check
the fixed constant conversions and independently calibrate the norm sign.

Crucially, this Jorgenson-normalized Faltings determinant cannot simply
be identified with the Hodge/Faltings frame used in section2. Combining
the two explicit comparisons would REQUIRE

    f-h = delta_F/6+(cN-a(g))/12-log(2pi)/3.

That is a variable renormalization in a degeneration, not a fixed constant.
This remains a conditional incompatibility diagnostic, not a proposed
geometric repair. The addendum calibration below gives the opposite delta
coefficient from primitive positive Gram and inverse-torsion norms. Both
literal equations therefore cannot describe those same norms along a
varying-delta family. Source: the supplied Jorgenson PDF,
Theorems7.3-7.4, equations(0.7) and(7.6).

When actual place metrics in the two routes match, BosonizedCost proves

    rho = packetCost_L2-packetCost_F+5gamma.

Thus the Faltings shift and bosonization are TWO DESCRIPTIONS OF ONE
analytic comparison. Adding them as two independent savings double-counts
torsion. The earlier source/kernel t^24 reframe cancellation also persists.

## 6. Addendum: zero modes and calibrated norm signs

Source: [Wentworth's addendum](https://math.umd.edu/~raw/papers/CAG-Addendum.pdf),
also supplied as *CAG-Addendum (1).pdf*. The author corrects a prior claim
of unequal Deligne constants: they agree after sign and normalization
conventions. This agreement does not validate every literal metric equation.

ZeroModeInsertion proves the H1 insertion step from off-origin insertion,
simultaneous cubic spectral/evaluation estimates, and Gram convergence:

    T(K(q))/Gram_q = (2pi/Area) T(K)/Gram_K.

The common nonzero residue square cancels after dividing by the same
quadratic parameter. Real/radial parameters avoid asserting a complex s^2
norm expansion. Matrix convergence and a common basis change produce the
normalized-period version. Character families, spectral estimates and
spectral Serre duality remain foundational inputs.

InsertionCalibration combines this producer with explicit positive norms
F=sqrt(detY), Q=sqrt(Gram_q/T(K(q))), and the scalar delta converter:

    log F-log Q = -delta_F/12+c_g/12+(1/2)log(2pi),
    12 log Q = 12 log F+delta_F-c_g-6log(2pi).

This derives the sign compatible with NodeRR. The cubic-input composition
takes NO final insertion ratio or final norm-shift conclusion as premise.
It proves a K(q) calibration; identifying the actual base determinant and
every Prym/target frame still requires the appropriate geometric isometries.

AddendumScaling differentiates the local continued-zeta scaling identity
and derives Det'(c Box)=c^(zeta(0)) Det'(Box). The heat coefficient is an
explicit input. It proves that fixed operator/genus conventions preserve
both degeneration coefficients. AddendumConstants derives the closed
insertion formula from its base and individual successor relations, and
the Deligne constant relations from individual Fay/spin equations.

Visual inspection confirms three printed errors. Equation (9) requires
lambda^(-1/2), as follows from its immediately preceding squared identity.
Proposition 3.3 requires 4(g+1)log(2pi), as in its proof and Remark 3.4;
the statement prints an extra pi. The first term in the page6 zeta derivative
line should contain the zeta function, not its derivative. Lean derives
the corrected identities directly.

This repairs a local calibration gap and makes the residual geometric
inputs more precise. It supplies no new global upper bound. Fixed constants
do not turn the conditional corrected profile31/108 into a negative term.

## 7. What this iteration does and does not resolve

New checked deductions include an evaluation producer, exact actual-line
metric conversions, a conditional full one-node coefficient, a raw-versus-
corrected sign diagnostic, and a derived positive-partition profile. No
final upper bound is an input to the full cost producer.

Still required for an unconditional actual-family theorem: the curve and
stable root extensions, Faltings/period/Green foundations, extending
metrized DRR isometries, spectral and partition construction, exact
normalization/H1 geometric realizations, and finite lattice realization. Those
inputs have NOT been proved from scratch in Lean in this iteration.

The point is not that invoking a paper completes the project: the package
proves the deductions and makes the remaining foundational inputs visible.
No global genus-three arithmetic BMY, conductor bound, ABC or FLT follows.

See verification.json for source hashes and exhaustive kernel audit.

Final verification: all 147 declarations in the ten implementation modules
(including private/generated declarations) passed kernel/dependency audit.
Only propext, Classical.choice and Quot.sound occur as transitive axioms.
The full default Lake build passed 9,559 jobs; the static scan passed 1,533
project Lean files. Owned and whole-project source hashes stayed unchanged
through the final audit/build. These checks verify the conditional Lean
statements, not the unconstructed geometric/spectral foundations.
