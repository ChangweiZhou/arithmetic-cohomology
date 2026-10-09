# Genus-three arithmetic BMY: iteration XX — energy slack and the adelic Horikawa wall

**Research checkpoint:** 2026-10-08, 20:53 EDT onward.  
**Source:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, last checked head `ed8feaeb67146b90b51a96e972f158010e9df389`.  
**Companion manuscript:** user-supplied `ricci_flow_arakelov_torsion.tex` (19 August 2026).  
**Status:** algebraically verified reformulation and a classical local obstruction; NOT an unconditional arithmetic BMY result or a Lean-certified end-to-end theorem.

## 1. New actual GitHub advancement

- `8aa5e3544d1a2e5ffd5d319356ca63f8dcc11272`: Iteration XVII implements actual holomorphic branches of a symmetric genus-three quartic via Banach contraction and the complex implicit-function theorem; constructs graph-supported finite area measures and proves a lower bound on their Gram determinant, uniform for integer-real parameter `t >= 10000`. 203 kernel-audited declarations in 11 proof modules; focused build: 3,249 jobs.
- `68bc6a8691e539235ec357f711a135b4cacf782a`: actual global line dbar localized Gårding estimates, 54 audited declarations.
- `ed8feaeb67146b90b51a96e972f158010e9df389`: actual surface chart Jacobian, positive smooth area density and genuine L2 change of variables, 50 audited declarations in a focused 8,163-job build.

Distinguish local patch Gram from compact global Hodge Gram; the metric identification and full arithmetic-curve geometry remain open. Neither the general six-dimensional moduli nor arithmetic BMY is solved.

## 2. Correct the Ricci manuscript's normalization before using it

The manuscript defines `R=2K`, `K_hyp=-1` and `V_g=4 pi (g-1)`. Its normalized flow is defined with the mean scalar curvature

\[r=\frac{\int_X R\,dA}{A}.\]

By Gauss–Bonnet, `int_X K dA = 2 pi chi(X)` and hence `int_X R dA = 4 pi chi(X)`. Therefore **r = 4 pi chi(X)/A**, not `8 pi chi(X)/A` as currently printed at the normalized-Ricci-flow display. For genus 3 at hyperbolic area `A=8 pi`, this gives `r=-2`, matching `R_hyp=-2`. The printed `8 pi` gives `r=-4` and fails the advertised area-preservation. With corrected r, the subsequent identities can be derived directly from Polyakov and Jensen.

A suitable one-line change to the supplied TeX is:

```diff
- r=\frac{\int_X R\,dA}{\int_X dA}=\frac{8\pi\chi(X)}{A},
+ r=\frac{\int_X R\,dA}{\int_X dA}=\frac{4\pi\chi(X)}{A},
```

This is a normalization correction, not a repudiation of the manuscript's useful Arakelov torsion results. Do not divert future BMY iterations into optimizing the Wilms branch.

## 3. Exact combined identity for generic nonhyperelliptic genus three

Use **one consistent convention** for Faltings' delta, normalized Laplacian and Hodge metric; first take the ground field Q (one complex place). Write

- `W = \bar\omega^2` for the desired Arakelov dualizing self-intersection;
- `D = D_0 + D_1` for stable boundary height, with `D_0` nonseparating and `D_1` separating;
- `H` for the finite arithmetic intersection with the hyperelliptic divisor (or the Horikawa residual in the established normalization);
- `M = log ||chi'_{18}(X)||_Hdg`, with the **actual** Petersson/Hodge norm;
- `D_hyp(X) = log(det' Delta_hyp / V_3)`, `V_3=8 pi`;
- `a(X) = A_Ar(X)/V_3`, `phi` Arakelov-to-hyperbolic conformal factor;
- `E(X)=int |grad_hyp phi|^2 dA_hyp` and `J(X)= log a - int phi d mu_hyp^0 >= 0`;
- `c_3` the bosonization genus-three constant *for exactly these conventions*.

Input A (reported and conditionally formalized under geometric hypotheses in the repository's Horikawa modules):

\[
W=\tfrac13D_0+3D_1+\tfrac43H+12\log(2\pi)-\delta_F-\tfrac23M.
\]

Input B (Polyakov/bosonization and corrected normalized Ricci flow from the supplied manuscript):

\[
\delta_F=c_3-6D_{\rm Ar}, \quad
D_{\rm Ar}=D_{\rm hyp}+\tfrac23\log a-\mathcal K,\quad
\mathcal K=\tfrac{E}{48\pi}+\tfrac23J.
\]

Substitution proves the **exact energy-slack identity**

\[
\boxed{
W-3D = \tfrac43(H-2D_0)+6D_{\rm hyp}+4\log a-\tfrac23M
 +12\log(2\pi)-c_3 -\tfrac{E}{8\pi}-4J.
}
\]

The two nonnegative analytic energies enter with **favorable negative signs**. The explicit coefficient of the separating boundary `D_1` cancels. This is a corrected algebraic reorganization; it is NOT a new analytic or arithmetic upper bound. The `genus3_mechanism_xx/check_identities.py` script checks all coefficients exactly with rational symbolic algebra.

The existing Lean `Horikawa/Results.lean` proves a related formal identity under actual modular-order/Noether input fields; it has not identified the real Ricci energy for the universal curve or the actual arithmetic norm of chi18. Use those as separate proof obligations.

## 4. A concrete impossibility theorem for any archimedean-only mechanism

**Proposition (generic transverse hyperelliptic disk).** Let `f : X -> Delta` be a smooth analytic family of genus-three curves whose central curve is a generic smooth hyperelliptic curve, and whose classifying map is transverse to the hyperelliptic divisor at `s=0`. Fix a local nowhere-zero frame of the Hodge determinant. Then the holomorphic section `chi'_{18}` vanishes to order 2, by the known divisor identity `div(chi'_{18}) = 2 \bar H + 2 Delta_0 + 6 Delta_1`. Thus

\[\log\|\chi'_{18}(X_s)\|_{\rm Hdg} = 2\log|s|+O(1).\]

Since the family is smooth also at s=0, the Arakelov metric, scalar Laplacian determinant, Faltings delta and the integrated Ricci energy stay bounded/continuous in s. Therefore

\[\boxed{\Phi_\infty(X_s) = \tfrac43\log|s|^{-1}+O(1)\to+\infty.}\]

**Consequences:** no uniform upper bound on `Phi_infinity` can follow from (i) graph-defect inequalities, (ii) nonnegativity of the Ricci energy, or (iii) a genus-only scalar bound, even along smooth families with no nodes. This is not a counterexample to arithmetic BMY: over Q, the necessary approximation to the hyperelliptic divisor forces arithmetic denominator/height data at finite places, so an adelic inequality can still hold. The missing statement must couple complex proximity to the hyperelliptic divisor with genuine integral local defects and stable boundary.

This is the conceptual reason a finite taxonomy of 41 stable genus-three graphs cannot be the full divide-and-conquer proof. It misses the smooth interior divisor, and even within a fixed graph the mixed-node corrected cost can change sign.

## 5. A portable geometric producer from Iteration XVII

**Three-patch Gram lemma.** Let C be a compact smooth genus-three curve, choose a canonical basis `omega_i`, and choose three pairwise disjoint charts `U_j`, with local coordinates `z_j` and measurable Euclidean discs `P_j` of area `m_j>0`. Write `omega_i=f_{i,j}(z_j) dz_j` on `U_j`. If for every triple `p_j in P_j`,

\[\left|\det(f_{i,j}(p_j))_{1\le i,j\le3}\right|\ge b>0,\]

then, for the Hodge Gram `G_ij=(i/2)int_C omega_i wedge overline{omega_j}`,

\[\boxed{\det G\ge b^2m_1m_2m_3.}\]

Proof: restrict the Hodge pairing to the three disjoint discs, gaining a positive-semidefinite lower matrix. Apply the integral Andreief determinant identity to this restricted integral Gram; the six permuted products each give `b^2m_1m_2m_3`, canceling the factor 1/6. The genus-three quartic patch proof is now an actual Lean producer for a specific family; its **portable version** needs actual compact-curve Hodge identification and globally compatible area-form chart changes. New GitHub coordinate-change producers move in that direction.

Crucial limitation: three independent points exist on every curve but their evaluation separation constant can collapse with moduli. Quantitative lower bounds must retain moduli-distance/height information.

## 6. Precise general research program — not a Wilms re-run

1. **Unified proof object:** put the actual metrized modular section `chi'_{18}`, its finite divisor `2H+2D_0+6D_1`, actual Horikawa index and actual compact Hodge/Quillen determinant in the same arithmetic determinant-line object. Existing Lean source/target model coherence and analytic `dbar` work are raw producers, not yet a bridge.
2. **Measure-level generalized patch lemma:** upgrade the 3-patch Gram construction to a compact genus-three canonical linear series, first on compact smooth nonhyperelliptic moduli charts and then with local semistable parameter powers. Retain all changes of frame, especially integral indices.
3. **Adelic cusp experiment:** use the existing double-conic/hyperelliptic transverse family and an integral rational path `s=a/b`. Compute exact finite prime costs for `a` and `b`, including any vertical correction. Test whether their sum offsets the `+(4/3)log(1/|s|)` archimedean singularity. The product formula alone proves no inequality between `D` and this proximity — do not assume it.
4. **Mixed graph test:** use the proved `T(a,b)<0` but signed corrected packet `(31a−60b)/108`, and realize both sign regimes in actual stable families. Only accept a proposed common bound if it survives actual Hodge and integral-model comparison.
5. **Exit gate:** prove a genuinely new bound linking an *adelic* modular-distance function to the actual boundary/Horikawa height with error control. A mere re-expression of `W<3D` as a scalar identity is not a solution. Explicitly check possible counterexamples and keep the generic hyperelliptic locus separate: `chi'_{18}` is identically zero on a generically hyperelliptic family, so it needs a different binary-octic discriminant frame.

**Prioritization:** do not optimize genus-only scalar/torsion constants; the user's August 2026 note already addresses that topic and shows why intrinsic Ricci flow by itself is not a boundary-transfer mechanism.

## 7. Sources

- GitHub XVII: https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/GENUS3_ITERATION17_2026-10-08.md
- Horikawa package: https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/HORIKAWA_DEFECT.md
- de Jong, *On the height of Gross–Schoen cycles in genus three* (2018), Propositions 9.2, 9.3, 9.6: https://link.springer.com/article/10.1007/s40993-018-0131-0
- User's August 2026 Ricci/analytic torsion companion manuscript, supplied in this conversation; see `ricci_flow_arakelov_torsion.tex`.
- Burgos Gil–Holmes–de Jong, positivity of the height jump divisor: https://arxiv.org/abs/1701.00370. Positivity is **not** directly a theorem for this BMY defect and cannot be imported as such.
