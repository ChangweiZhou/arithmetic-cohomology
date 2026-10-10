# Genus-three / Parshin iteration XL — Picard saturation audit
Baseline: \`codex/parshin-ramification\` @ \`622136934b4958b354b8ccb7f50076fe0d05f24b\`.
Status: exact algebraic diagnostics and finite-field tests **passed**; geometric stable-model and arithmetic heights **not certified**. No changes to prior results or to \`main\`.

## Correct general mechanism
Use the stable genus-three divisor-class identities
\[
12\lambda=\kappa_1+\delta_0+\delta_1,\qquad [\overline H_3]=9\lambda-\delta_0-3\delta_1,
\]
so \(\kappa_1-3(\delta_0+\delta_1)=\tfrac43([\overline H_3]-2\delta_0)\).
This is **not an equality of metrized arithmetic classes**. A nonhyperelliptic family with only separating generic boundary can saturate coefficient three geometrically.

## Exact polynomial output
For \(C_{a,b,c}:y^3=x^4+ax^2+bx+c\), with weighted parameter weights \((2,3,4)\),
\[
\Delta=256c^3-128a^2c^2+144ab^2c+16a^4c-4a^3b^2-27b^4
\]
has weight 12. The pencil \(a=0,b=1,c=t\) has \(\Delta(t)=256t^3-27\).
The three formal holomorphic differential weights are \(-5/3,-2/3,-1/3\).
The naive Hodge weight is \(8/3\), and a generic double-root collision \(y^3=x^2-u\), after \(u=s^6\), suggests a correction of \(\Delta/6=2L\):
\(\lambda_{\rm st}=2L/3,\delta_1=2L,\kappa_1=6L\), hence \(\kappa_1=3\delta\).
This **candidate** formula depends on a real stable-model/Hodge-lattice comparison; SymPy proves the weight arithmetic but not that comparison.
As rational weighted-stack classes, \(K=-9L\), \((5/6)\Delta=10L\), hence \(K+(5/6)\Delta=L=3(L/3)\). This numerical proportionality does not by itself establish a ball quotient.

## Codimension-two audit: two distinct loci
**Triple root:** \(f=(x-r)^3(x+3r)\) gives \((a,b,c)=(-6r^2,8r^3,-3r^4)\). In transverse coordinates \(z=x-r\), the deformation \(z^4+4rz^3+s^2Uz+s^3V\) satisfies
\[
\operatorname{Disc}=-256r^3(U^3+27rV^2)s^6+O(s^7).
\]
The exceptional *quartic discriminant* multiplicity is **6**. A prospective stable fiber has a genus-one component and a rational component joined in three nodes; prospective classes \(\delta_0=3E,\delta_1=2L-E\) produce \(\kappa_1-3\delta=-8E\). Node assignments and stack multiplicities remain unproved.

**Two double roots (omitted in the proposal):** \(f=(x^2-r^2)^2\) gives \((a,b,c)=(-2r^2,0,r^4)\). For \(f=((x-r)^2-h)((x+r)^2-k)\),
\[
\operatorname{Disc}=16hk(h^2-2hk-8hr^2+k^2-8kr^2+16r^4)^2.
\]
There are two transverse collision divisors, with expected stable fiber a chain of **three elliptic components joined by two separating nodes**. An A2 global claim cannot ignore this point.

## A1 tame algebra
Fix integers \(t\) with \(3\nmid t\). At \(p=2\), the plane quartic is smooth modulo \(2\) (\(\Delta\) odd). For \(p\ge5\), \(\Delta\) a unit gives good reduction. If \(p\mid\Delta\), \(f=x^4+x+t\) has exactly **one ordinary double root** mod \(p\): \(f'=4x^3+1\), \(f''=12x^2\), hence nonzero at its multiple root; two double roots contradict \(b=1\) in a monic quartic with no cubic term. This includes \(p^2\mid\Delta\) cases, e.g. \(t=23\) with \(v_5(\Delta)=2\).
**Unproved geometric target:** a separating bridge of normalized length \((v_p\Delta)/6\), i.e.
\[
D_p^{\rm st}=\frac{v_p\Delta}{6}\log p.
\]
Prove via actual tame cyclic-cover semistable model, not the polynomial discriminant alone.

## Residue characteristic three: genuine bottleneck
At \(3\nmid t\), quartic \(\Delta\) is a 3-adic unit but the cover exponent is 3; smooth branch separation does **not** imply good reduction. Bouw–Koutsianas–Sijsling–Wewers, *Conductor and discriminant of Picard curves* (JLMS 2020), Lemma 2.1.4, gives the ternary plane-quartic discriminant \(\Delta_{\rm plane}=-3^9\Delta^2\) for this normalized family; therefore \(v_3(\Delta_{\rm plane})=9\) for all such \(t\). A fixed plane discriminant exponent is only an input for bounding the *actual stable boundary* and the Hodge determinant correction. Neither follows automatically.
Prior XXXIX \`CompactBoundary.lean\` formalizes a topological **consumer** but NOT the required mixed-characteristic moduli tropicalization and edge-length realization. Do not cite its compactness theorem as a completed 3-adic application.

## Correct metric-graph diagnostic
The generic Picard boundary is **not** \`IterationTwentyFive/Banana.lean\`'s two-edge cycle. It is a single separating bridge between genus-one and genus-two vertices. At length \(\ell\),
\[
\tau=\ell/4,\quad\theta=6\ell,\quad
\varepsilon=\tfrac83\tau+\tfrac16\theta=\tfrac53\ell.
\]
The prospective complex Faltings delta singular coefficient is \(\ell+\varepsilon=(8/3)\ell\), without the nonseparating \(\log\log\) term. At \(|t|\to\infty\), the scaling \(x=t^{1/4}X,\ y=t^{1/3}Y\) gives \(Y^3=X^4+t^{-3/4}X+1\), tending to a smooth complex curve; consequently \(\delta_F(C_t)=O(1)\).

## Arithmetic conclusion (CONDITIONAL)
If (i) the tame thickness and Hodge lattice correction above are proved uniformly, (ii) the 3-adic stable thickness and Hodge correction are uniformly bounded, and (iii) the global metrized Hodge and arithmetic Noether identifications are instantiated, then
\[
h_F=\tfrac23\log|t|-\tfrac16\log|\Delta(t)|+O(1)=\tfrac16\log|t|+O(1),
\]
\[
D_{\rm fin}^{\rm st}=\tfrac16\log|\Delta(t)|+O(1)=\tfrac12\log|t|+O(1),
\quad W=\tfrac32\log|t|+O(1),
\]
and \(W-3(D+\delta_F)=O(1)\). This would saturate only a **stronger no-field-discriminant diagnostic**, not Parshin's original inequality: primes with simple discriminant vanishing generally require tame ramification index 6 for semistable reduction, producing normalized field-discriminant costs.

## B: Kodaira controls
For smooth Kodaira fibrations \(S\to B\) of genus-three fibers,
\(r=K_{S/B}^2/[4\deg K_B]=K_S^2/c_2(S)-2\), and \(0<r<1\).
Zaal supplies genus-three existence examples; no actual numerical \(r\) for those examples has been verified here. Do not import the Catanese–Rollenske high Chern slope examples into a genus-three table without checking the genus.

## Verification and next certified step
The standalone \`scripts/check_genus3_iteration40_picard.py\` exactly reproduces both discriminant identities, the weighted-degree check, and the two boundary local discriminants, tests the bridge epsilon, and enumerates prime-field cases. It is a SymPy/finite-field audit, **not a Lean kernel proof or stable reduction**.

Priority: (1) scheme-level tame model and Hodge index at \(p\ge5\), (2) effective 3-adic reduction and Hodge comparison using \(v_3(\Delta_{\rm plane})=9\), (3) globalization through metrized Hodge and Noether; only then promote conditional \(O(1)\) to a theorem.

References: Bouw et al., https://doi.org/10.1112/jlms.12323 ; Liu–Lu, https://doi.org/10.4171/PRIMS/60-4-3 ; ACP, https://doi.org/10.24033/asens.2258 ; Zaal, https://doi.org/10.1007/BF01267642 ; de Jong, https://arxiv.org/abs/1511.06567 .
