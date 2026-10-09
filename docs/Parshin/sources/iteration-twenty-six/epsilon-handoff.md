# Genus-three Parshin research — Iteration XXVI
**Date:** 2026-10-08, America/New_York  
**Status:** Mathematical derivation from published geometric theorems, a new conditional family-level epsilon calculation, and a research roadmap. **Not** an unconditional arithmetic BMY theorem and **not** a new Lean proof.

## I. Main correction to Iteration XXV: epsilon superadditivity is a classical consequence

Let \((\Gamma,q)\) be a connected stable polarized graph of genus \(g\ge2\) and let \(\epsilon_\Gamma(\ell)\) be Zhang's epsilon invariant for positive edge lengths.

**Theorem (derived from published geometry).** For all \(a,b\in\mathbb R_{>0}^{E(\Gamma)}\),
\[
\epsilon_\Gamma(a+b)\ge \epsilon_\Gamma(a)+\epsilon_\Gamma(b).
\]

**Proof.** Realize the underlying stable curve as the central fibre of a versal nodal smoothing with independent parameters \(t_e\). Pull it back to a bidisk using \(t_e=u_e s^{a_e}t^{b_e}\), initially for positive integer exponent vectors \(a,b\). This remains a nodal family, smooth over the punctured bidisk. The Arakelov Deligne pairing \(\mathcal L=\langle\omega_{\rm Ar},\omega_{\rm Ar}\rangle\) is semipositive and Lear-extendable over such a nodal family (Burgos Gil–Holmes–de Jong, Corollary 4.6, Theorem 4.7). Its Lear coefficient along the generic \(s\)-axis boundary is \(-\epsilon_\Gamma(a)\); similarly the \(t\)-axis has coefficient \(-\epsilon_\Gamma(b)\) (de Jong, Theorem 1.4(a)). On the diagonal \(s=t=z\), the pulled-back nodal smoothing has thickness vector \(a+b\), hence Lear coefficient \(-\epsilon_\Gamma(a+b)\). The resulting height-jump coefficient is
\[
J_{\rm diag}=\epsilon_\Gamma(a+b)-\epsilon_\Gamma(a)-\epsilon_\Gamma(b).
\]
Height-jump effectivity (Burgos Gil–Holmes–de Jong, Theorem 4.8) yields \(J_{\rm diag}\ge0\). Extend to rational vectors by homogeneity, then to real positive vectors by continuity. The versal nodal realization and metric-normalization hypotheses are the standard ones of the cited theorems. \(\square\)

This gives a geometric proof of the conjecture (H_eps) in XXV; a five-cone symbolic search is unnecessary as a proof strategy. This consequence is not claimed to be novel relative to the published height-jump theory.

Sources:
- https://arxiv.org/pdf/1701.00370 (Theorems 4.7, 4.8 and Proposition 4.9).
- https://arxiv.org/pdf/1511.06567 (Theorems 1.3, 1.4(a); Lear pairing is \(\kappa_1-\epsilon_\Gamma[0]\)).

## II. Uniform explicit genus-three graph bound

Contract every edge except a chosen edge \(e\). For genus three, a surviving nonseparating edge gives a one-loop graph of genus-two normalization and \(\epsilon(\mathbf 1_e)=2/9\). A bridge necessarily separates genus 1 and genus 2 and gives \(\epsilon(\mathbf 1_e)=5/3\). Using superadditivity, edge-length homogeneity, and continuity under edge contraction:
\[
\boxed{\epsilon_\Gamma(\ell)\ge \frac{2}{9}\sum_{e\ {\rm nonbridge}}\ell_e+\frac{5}{3}\sum_{e\ {\rm bridge}}\ell_e.}
\]
This is sharp on single-edge graphs and bridge trees; more connected graphs may have strict surplus. For equal \(K_4\) lengths 1, \(\epsilon=11/6\), while the baseline is \(4/3\), surplus \(1/2\). Along proportional rays, the two-vector jump is **exactly zero**; the inequality does not imply a uniform strict saving proportional to total edge length.

A rational-arithmetic regression over 41 singular genus-three graph types and 123 selected length assignments yielded 66 positive, 57 zero and no negative margins. This is supplementary evidence; the geometric proof is separate.

## III. New conditional arithmetic calculation for the double-conic family

Consider \(C_N:N^2(XZ-Y^2)^2-(X^4+Y^4+Z^4)=0\) with \(N\equiv3\bmod 24\) and \(n=N^2\). Assume the odd-prime geometric stable reduction classifications in Iteration XXI have been realized scheme-theoretically, with their stated common node thicknesses. The four fibre types and epsilon values (all lengths equal to local thickness \(m\)) are:

| factor | graph | node boundary | epsilon |
| --- | --- | ---: | ---: |
| \(n-2\) | four lines, \(K_4\), six nodes | \(6m\) | \(11m/6\) |
| \(n-1\) | irreducible one-node quartic | \(m\) | \(2m/9\) |
| \(3n-2\) | two smooth conics meeting in four nodes; four parallel edges | \(4m\) | \(m\) |
| \(n+2\) | irreducible two-node quartic; two loops | \(2m\) | \(4m/9\) |

Because odd-prime factors are disjoint along this progression and \(\operatorname{ord}_2(n-1)=3\), the weighted odd-prime epsilon term is
\[
\boxed{
E_{\rm odd}(N)=\frac{11}{6}\log(n-2)
+\frac29\log\frac{n-1}{8}
+\log(3n-2)
+\frac49\log(n+2).
}
\]
Therefore
\[
\boxed{E_{\rm odd}(N)=7\log N+\log3-\frac23\log2+o(1)}
\]
while the stable node boundary in the same proposed family is
\[
D_{\rm odd}(N)=26\log N+O(1).
\]
This is a **linear-in-log-\(N\)** canonical graph correction, unlike the Néron component-group term \(\log P_\Gamma\), which grows logarithmically in each node thickness. It may materially affect the signed arithmetic budget.

At \(N=3\), the graph formula gives
\(E_{\rm odd}(3)=\frac{11}{6}\log7+2\log5+\frac49\log11\).
The 2-adic contribution is **not** included; it must be bounded independently before claiming a global asymptotic.

All calculations of graph epsilon are exact algebra from resistance, \(\tau\), and \(\theta\). The identification with genuine local arithmetic contributions is conditional on the still-open stable-model/metric comparison, not automatically supplied by the polynomial equation.

## IV. Current GitHub intersection and next producer

Latest inspected canonical main: `b09ae0bbf410`, integrating Mumford and Parshin checkpoints. The separate Parshin branch contains Iteration XXIV's checked finite graph packet at `1b556ae9a9d8`. The Mumford powered-comparison checkpoint `3d78c0a6952d` proves that **one genuine powered integral line comparison, with its actual norm defect, suffices for numerical Noether** without extracting a Mumford 12th root. It does not construct that geometric comparison.

Recommended order:

1. **Close the graph result by classical transport, not brute-force SOS:** record the precise height-jump derivation, orientation of the Lear sign, edge-contraction continuity, and the explicit genus-three bound; use the existing 41-graph diagnostics only as regression checks.
2. **Realize the double-conic odd-prime stable fibres as actual schemes:** prove completed local-node charts and component intersection graphs at every relevant odd prime. Then the four graph epsilon contributions above become theorems about that arithmetic family.
3. **Resolve the prime-two uniformity gate:** prove its stable boundary, Hodge-frame and epsilon corrections are \(O(1)\) uniformly for \(N\equiv3\bmod24\), or exhibit the actual failure. Raw ternary discriminant valuation 31 alone is not yet sufficient as an identification.
4. **Construct a genuine one-power Mumford/Noether metric comparison:** leverage GitHub's new powered Noether machinery, retaining integral indices, cotangent \(c_2\), global Hodge normalization, base different, and Quillen anomaly. This is the arithmetic bridge needed to use epsilon with the correct sign.
5. **Revisit the end-to-end family asymptotic:** prior XX–XXI predicts \(W-3D=-68\log N+O(1)\) under genuine Hodge and Noether inputs. The new \(E_{\rm odd}=7\log N+O(1)\) provides an independent canonical correction which must be reconciled with the admissible vs ordinary Arakelov pairing, not added arbitrarily to the same formula.
6. **Parshin remains global:** neither epsilon superadditivity nor the double-conic family establishes Parshin's formula (10) for all genus-three arithmetic curves over number fields. Klein good-reduction and the Fermat coordinate-gauge regression remain mandatory falsification checks.

**Do not report:** completion of full arithmetic DRR, GAGA, a full actual genus-three BMY theorem, an adelic cancellation between \(-6\log P_\Gamma\) and component groups, or a globally uniform strict height improvement from epsilon superadditivity.
