# Genus-three number-field Parshin program — recalibration and iteration XXVI

Date: 2026-10-08, New York. Read-only research audit; no GitHub source changed.

## 0. Governing target; no shortcut via W<3D

For a geometrically connected genus-three curve C/K with a semistable arithmetic model, fix d=[K:Q], W=\hat\omega^2, D=\sum_{v<\infty}\delta_v\log Nv, and \delta_\infty=\sum_{\sigma:K\hookrightarrow\mathbb C}\delta_F(C_\sigma). In Faltings's standard normalization, Noether gives

    12 degbar(lambda) = W + D + delta_infinity - 12 d log(2pi),

where lambda=det f_* omega with Hodge L2 metric. Parshin's 1990 proposed inequality (10), specialized to g=3, has the shape

    W <= c1 (D+delta_infinity) + 4 c2 log|D_K| + c3 d.

Therefore its exact Hodge-degree version is

    12 degbar(lambda) <= (c1+1)(D+delta_infinity)
        + 4 c2 log|D_K| + (c3-12 log(2pi)) d.

This is an algebraic equivalence, not a proved inequality. The original coefficients, precise semistable/rational-node hypotheses, normalization and the counterexamples to naive stronger analogues need to be kept distinct. Kausz explicitly warns that a naive BMY analogue fails and refers to Bost–Mestre–Moret-Bailly; Moret-Bailly proposes a revised hypothesis. Genus-three fate is NOT settled by genus-two examples.

## 1. Read-only repository status

* `main` HEAD `3807aeba7e9d28f0cd3806fabc9da872fd3053df`: genuine compact Dolbeault Laplacian resolvent, finite analytic H0, but no GAGA or spectral zeta/Quillen theorem. The focused scope explicitly records this.
* `codex/parshin-ramification` HEAD `3d78c0a6952d508b837d5bf191e97945e228d04f`: powered integral Mumford/Noether numerical *consumers*, 40 kernel-audited declarations and 8057 focused jobs. Actual powered geometric comparison and Quillen anomaly remain unproved producers.
* XX–XXI and XVI–XIX packages: genuine local algebra/graph/Gram certificates; all relevant global metric and actual stable-curve comparison gates are explicit.
* `docs/Parshin/PRYM_KERNEL_BLOCKERS.md`: kernel **lower** degree bound missing; no generic slope comparison replaces it.
* Historical v81, v104 and v105: arithmetic compact-support Hodge *ordered* comparison missing; Soulé already gave the small-extension implication in 1994; exact local residue coset order does not force a small archimedean representative.

## 2. New genus-three no-go theorem: scalar certificates with boundary-only zeroes

**Proposition.** There cannot exist m>0 and a global section of lambda^m (or of lambda^m twisted by boundary components) that is nonvanishing on *every* smooth genus-three curve and has all zeroes on the nodal boundary.

**Proof.** Genus-three Kodaira fibrations exist: a non-isotrivial smooth family f:S->B over a smooth projective complex curve B. Its Hodge line lambda_B=det f_*omega has deg(lambda_B)>0 (nonconstant period map and positivity of the Hodge bundle). If a proposed scalar modular section were nowhere zero on the smooth locus, its pullback to B would trivialize lambda_B^m, since boundary divisors pull back to zero. This forces m deg(lambda_B)=0, contradiction. QED.

**Sharper genus-three count.** For a Kodaira fibration whose generic fibre is nonhyperelliptic, de Jong, Proposition 8.1, constructs chi'18 as a section of lambda^18 with divisor 2 H_3 on the smooth locus. Pullback to B gives

    2 deg(f^* H_3) = 18 deg(lambda_B),
    deg(f^* H_3) = 9 deg(lambda_B) > 0.

Consequently *every such complete smooth genus-three family encounters smooth hyperelliptic fibres*, even though no nodal degeneration occurs. This is an application of existing modular/divisor facts, not a new theorem of de Jong or an arithmetic BMY proof. It explains why any single-scalar genus-three discriminant acquires an interior zero locus. It does NOT justify specializing the entire BMY strategy to the hyperelliptic locus.

## 3. Second no-go theorem: multiple nonvanishing sections do not control height

**Countermodel.** Take P^1_Z, L=O(1) with Fubini–Study metric, and the basepoint-free integral sections s0=X, s1=Y. At x_N=[N:1] in P^1(Q), both are never simultaneously zero modulo any prime, and at infinity max(||s0(x_N)||,||s1(x_N)||) >=1/sqrt 2. Yet

    h_L(x_N)=1/2 log(N^2+1) -> infinity.

Indeed ||s0(x_N)||=N/sqrt(N^2+1) and ||s1(x_N)||=1/sqrt(N^2+1); the finite orders of these two sections are, respectively, v_p(N) and 0. The section that is large at infinity need not have a small finite divisor, while the one with no finite divisor may have a tiny archimedean norm. This invalidates any formal inference from `globally generated + zero common base locus + bounded maximum local norm` to bounded arithmetic Hodge height. A genus-three application must prove an additional **adelic correlation estimate**, not just construct more modular sections.

## 4. Exact chi18 ledger for nonhyperelliptic generic fibres

Under de Jong's standard metric/normalization inputs, put I=sum finite Horikawa lengths * log Nv, and S_infty=sum_sigma log ||chi'18(C_sigma)||_Hdg. Then

    18 degbar(lambda) = 2I+2D - S_infty.

Combining with Noether gives

    W = D/3 + 4 I/3 - 2 S_infty/3 - delta_infinity + 12 d log(2pi).

So the original Parshin target is *equivalent*, on the nonhyperelliptic locus and with matching normalization, to the one-sided global condition

    (4/3) I - (2/3) S_infty
        <= (c1-1/3) D + (c1+1) delta_infinity
           + 4c2 log|D_K| + (c3-12log(2pi))d.

This is a transparent obstruction ledger, **not** a proof method: replacing the global height target by this modular inequality does not create a positive estimate. Moreover chi'18 vanishes on the smooth hyperelliptic locus, so another intrinsic all-fibre construction is needed for the full genus-three moduli stack.

## 5. A genuinely ordered geometric prototype (NOT an arithmetic theorem)

The Arakelov inequality for the weight-one VHS of a semistable nonisotrivial family of genus g curves over a smooth projective complex curve B (bad set S) gives

    deg f_*omega <= (g/2) deg Omega_B^1(log S).

For genus three, with n=deg Omega_B^1(log S)=2g(B)-2+|S|,

    12 deg lambda = kappa+delta <= 18n,
    kappa <= 18n - delta.

This is a genuine one-sided inequality, unlike DRR and graph formulas. It is weaker than Tan's sharp log-Miyaoka bound and is valid only over a *geometric base curve*. Replacing the base by Spec O_K is exactly the deep missing arithmetic step: there is no ordinary positive-degree log-cotangent bundle of a number-field base with the same curvature theory. Formulating an arithmetic Higgs/Kodaira–Spencer bound is a target, not something already proved by 2D adelic cohomology.

## 6. Roadmap, with stopping gates

**A. Main: Tan/Parshin order-sensitive arithmetic comparison.** Build or identify an actual inequality from the 2D adelic–Dolbeault harmonic/Quillen data or arithmetic characteristic classes. It must produce a *one-sided sign/curvature bound* on a real object, retain all finite conductor and different factors, and avoid assuming the intended BMY bound in the hypotheses. First acceptance gate: an independently proved quantitative estimate for one nontrivial actual geometric family, with correct base-change and metric behavior. If no sign exists, do not expand the machinery.

**B. Backup: direct multipoint/Frey witness.** The 2026-10-04 paper gives a clean strict numerical budget: witness cost E <= beta W + (finite+arch+field budgets), with beta<1/12. Beta=1/12 is critical and gives no absorption. This route is distinct from rank-two Soulé. Do not claim it solves BMY until an actual all-curve witness and base-field discriminant control are built.

**C. Supporting tools only:** stable graph/Hodge and epsilon, Neron P_Gamma, local Gram, GAGA, Mumford powers, numerical Noether. Use them as fixed verified producers with their exposed geometric gates, not standalone height proofs. No routine new 41-graph or special quartic campaigns.

**D. Explicitly retired as main routes:** W<3D, uncorrected plane discriminant, numerical graph-sign extrapolations, epsilon superadditivity, Soulé small rank-two extensions/ordinary minima without strict norm saving, unrestricted Prym kernel lower-bound inference, scalar modular form without zeros.

## 7. One falsifiable next subproblem

Test whether the actual **Hodge/Kodaira–Spencer positive curvature term** in a genus-three family can be expressed as an all-places, model-invariant arithmetic defect whose upper bound depends only on localized conductor/ramification data and the base-field different. On the complex geometric side, independently recover the strict genus-three Arakelov slope inequality, with all metrics and coefficient 3/2, using the real L2/Hodge objects; on the arithmetic side, first build and audit the analogue in a case with nonzero KS and real bad reduction. If the finite conductor does not bound the unramified Hodge/regulator contribution, record STOP. This is a concrete inquiry, not a claimed theorem.

## Sources

- Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math USSR Sb 66 (1990), p.252 formula (10), p.258 conditional theorem.
- Bost–Mestre–Moret-Bailly, Astérisque 183 (1990), 69–105; Kausz, Compositio 115 (1999), introduction.
- de Jong, *On the height of Gross–Schoen cycles in genus three*, Proposition 8.1, Sections 8–9: https://arxiv.org/pdf/1711.02990.
- Flapan, *Monodromy of Kodaira fibrations of genus 3*, https://arxiv.org/abs/1709.03164.
- Viehweg–Zuo, weight-one VHS/Arakelov slope: https://arxiv.org/abs/math/0204261.
- Project reports v81, v104, v105, multipoint 2026-10-04, and GitHub audit `docs/DRR_MUMFORD_NOETHER_BRIDGE_2026-10-08.txt`.
