# Theta-Hodge research findings: integral de Rham comparison, arithmetic extension size, and an elliptic theta test

Date: 29 October 2026  
Project: ChangweiZhou/arithmetic-cohomology, Parshin programme  
Starting note: `docs/Parshin/THETA_HODGE_LOCALIZATION_RESEARCH_NOTE_2026-10-29.md`, commit `dd70a70df66a6b22d0c822cf7378be3da52bd264`.

## Status and scope

This is research, not a Lean formalization receipt. The starting note and the current Gaussian quotient implementation were read through the GitHub connector. Primary mathematical sources were inspected, including the theorem statements specified below. The new deductions are given with proofs. Numerical checks are high-precision computations with analytic truncation estimates, not interval certificates or kernel-checked proofs. No repository files or branches were changed during this research.

The substantive advance is a more specific candidate than the original note: compare the ordinary truncated de Rham lattice with the dualizing de Rham lattice, retain their actual Hodge extensions, and evaluate theta invariants on these objects. The finite comparison already has a conductor bound in the literature. The unresolved height inequality is quantitative non-smallness of a particular arithmetic Hodge extension, or an independent bound on a genuinely supported ambient object. An upper bound for the theta defect of an unrelated period-lattice extension is not that theorem.

## 1. The geometric objects need not be invented

Let f:X -> Spec O_K be a proper regular semistable arithmetic curve, with smooth geometrically connected generic fibre. Define complexes of O_K-linear sheaves, in degrees 0,1,

$$
C_\Omega=[O_X\xrightarrow{d}\Omega^1_{X/O_K}],\qquad
C_\omega=[O_X\xrightarrow{c\circ d}\omega_{X/O_K}],
$$

where c:Omega^1 -> omega is the canonical differentials-to-dualizing map. Its differential is O_K-linear, **not O_X-linear**. In particular, these are not ordinary complexes of O_X-modules with O_X-linear differentials. A formalization should work in the appropriate category of relative-linear sheaves, retaining the coherent terms and their O_K-linear differential.

Write H_Omega = H^1(RGamma C_Omega), H_omega = H^1(RGamma C_omega), Lambda=H^0(X,omega), and F=H^1(X,O_X).

### Established inputs

Cais [C1], Proposition 5.7, gives the exact sequence

$$
0\longrightarrow\Lambda\longrightarrow H_\omega\longrightarrow F\longrightarrow0.
$$

Proposition 5.8 and Theorem 5.11 give duality and model/functorial compatibility under their hypotheses. Cais [C2], Corollary 5.6, compares this realization with the Lie algebra of the canonical extension of the Neron model of the Jacobian under the stated reduced-fibre hypotheses. These are original geometric comparisons, not mere equality of dimensions.

For the natural map C_Omega -> C_omega, [C1], Lemmas 6.4-6.5, Theorem 6.7 and Remark 6.9 establish in the regular semistable case:

- H_Omega injects into H_omega;
- its Hodge sequence has right term F (the relevant truncated Hodge spectral sequence degenerates);
- at every finite place v,

$$
\operatorname{length}_{O_{K,v}}(H_\omega/H_\Omega)_v
=a_v(H^1_{\mathrm{et}}(X_{\overline K},\mathbf Q_\ell)),
$$

where a_v is the **arithmetic/representation Artin conductor**, not the geometric total-space Artin conductor;
- the same local length is the index of H^0(Omega^1) in H^0(omega). This last index is the efficient conductor studied by Liu-Saito [LS].

These local statements globalize for the fixed regular semistable model by localization of the finite coherent/hypercohomological modules. They do not assert arbitrary ramified base-change invariance, and outside the semistable case the two conductors need not be equal.

At an archimedean embedding both complexes become the ordinary smooth curve de Rham complex, so the comparison is the identity on that realization. Equip the two lattices with the **same** Hodge metric transported through this actual map. The resulting finite-index comparison has no archimedean distortion.

### Consequence for the implementation

Do not duplicate a general p-adic Hodge library. The useful donor is the integral two-term differential/dualizing complex and its maps. Reuse original relative dualizing sheaves, residue maps, coherent cohomology and trace normalization from the current project. Arithmetic Hodge extension classes can be represented using the arithmetic-extension category of Bost-Kunnemann [BK], rather than new unstructured real parameters.

This does not yet construct the absolute compact-support object in Parshin's surface proof. It does construct a genuine relative Hodge object and a canonical finite-support comparison on which theta invariants can be evaluated.

## 2. A uniform conductor-sized theta comparison

**Deduction from the preceding geometric theorem and finite-index theta comparison.** Let

$$
\mathfrak f=\prod_v\mathfrak p_v^{a_v},\qquad M=\#(H_\omega/H_\Omega)=N\mathfrak f.
$$

Restrict scalars to Z and use the common Euclidean Hodge metric. For every t>0,

$$
\boxed{0\le h_\theta(H_\omega;t)-h_\theta(H_\Omega;t)\le\log N\mathfrak f.}
$$

Proof: H_Omega is a sublattice, so its Gaussian sum is smaller. Decompose H_omega into M cosets of H_Omega. The Gaussian sum of each shifted coset is at most that of the zero coset, by Poisson summation and positivity of the Gaussian Fourier coefficients. Hence Theta(H_omega)<=M Theta(H_Omega). Take logarithms.

The associated comparison profile

$$
C_X(t)=h_\theta(H_\omega;t)-h_\theta(H_\Omega;t)
$$

satisfies

$$
\lim_{t\downarrow0}C_X(t)=\log N\mathfrak f,
\qquad
\lim_{t\to\infty}C_X(t)=0.
$$

Proof: the two lattices have the same rank and metric space, and their covolumes differ by M. Poisson gives the first limit, and convergence of each theta sum to 1 gives the second. **No monotonicity in t is claimed.**

There is a matching statement for G=H^0(Omega^1) subset Lambda=H^0(omega). If beta_Omega and beta_omega denote the defects of their Hodge extensions, with the same quotient F and induced metrics, then

$$
|\beta_\Omega(t)-\beta_\omega(t)|\le\log N\mathfrak f.
$$

Indeed the difference is the difference of the two nonnegative index-comparison profiles, each between 0 and log M.

This is an actual uniform theta comparison associated with finite bad reduction. It bounds a **difference**, not the absolute theta size of the Hodge or ambient lattices, and therefore is not a height-conductor inequality.

## 3. Where the missing multiplicity went: an explicit I_m calculation

Take a minimal proper regular elliptic model over a DVR R with a split multiplicative I_m fibre. Work with its invariant dualizing differential, so f_*omega=R eta. At each regular node xy=pi,

$$
\Omega^1\longrightarrow\omega,\qquad dx\mapsto x\theta,\quad dy\mapsto-y\theta,
$$

is injective and has quotient k. For the m nodes this gives

$$
0\to\Omega^1\to\omega\to\bigoplus_{j=1}^m k_j\to0.
$$

In the split case k_j=k. The invariant differential eta is a generator of the dualizing line at each node. After choosing node generators, the map on global sections is

$$
R\eta\longrightarrow k^m,\qquad a\eta\mapsto(\bar a u_1,\ldots,\bar a u_m),\quad u_j\ne0.
$$

Its image has length one, and its kernel is pi R eta. Consequently

$$
\boxed{H^0(X,\Omega^1)=\pi H^0(X,\omega),}
$$

while the same cohomology sequence gives

$$
0\to k^{m-1}\to H^1(X,\Omega^1)\to H^1(X,\omega)\simeq R\to0.
$$

Thus

$$
\operatorname{length}(\omega/\Omega^1)=m,\quad
\operatorname{length}(H^0\omega/H^0\Omega^1)=1,\quad
\operatorname{length}H^1(\Omega^1)_{\mathrm{tors}}=m-1.
$$

This computation assumes the actual regular minimal I_m geometry and its invariant dualizing generator. It does not apply unchanged to the singular stable chart xy=pi^m. Resolution changes the geometric node/component accounting.

Cais's semistable theorem identifies the hypercohomology lattice index with the same representation conductor one. The omitted m-1 is retained in the torsion of the truncated de Rham degree-two term. More generally, in the split semistable graph, node count is |E|, representation conductor is b_1(Gamma)=|E|-|V|+1, and the remaining component term is |V|-1.

**Interpretation:** the earlier additive-length obstruction remains valid. The full local defect is still thickness-sized. A different cohomological quotient is conductor-sized because another degree retains the remaining contribution. Keep the entire triangle and its torsion when computing determinant/Euler quantities. In particular, a separating tree of components may have zero H^1 representation conductor and nonzero node contribution.

## 4. The arithmetic Hodge extension and the sign of the missing estimate

Bost-Kunnemann [BK], introduction (0.4), equips a Hodge exact sequence with its archimedean Hodge splitting and regards it as an arithmetic extension. The 2005 Oberwolfach report [K05], p.56, explicitly considers the truncated de Rham Hodge extension of a regular semistable elliptic curve and relates its size to Faltings height and conductor. That report is an announcement/summary, not a complete printed proof of a particular numerical normalization. The following formula is instead obtained by applying the precise size theorem in [BK] to specified norms and lattices.

Let d=[K:Q]. For an admissible arithmetic extension E of F by G, use the [BK] size

$$
s(E)=\log\min_{\text{integral splittings }s_0}
\left(d^{-1/2}\|s_0-s^\perp\|_{\mathrm{HS}}\right),
$$

with s=-infinity for the zero extension. Theorem 3.7.3 gives

$$
s(E)\le\widehat\mu_{\max}(F)-\widehat\mu_{\min}(G)
+\frac{\log|D_K|}{d}+\log\frac{\operatorname{rk}F\operatorname{rk}G}{2}.
$$

For a semistable elliptic curve, the actual Hodge terms are rank one. Let lambda=f_*omega and let S be the reduced bad-place divisor. The preceding local calculation identifies G=f_*Omega^1 with lambda(-S), while Serre duality identifies F with lambda^vee. Fix the metric on F to be the Serre-dual metric and the middle metric using the Hodge splitting. Set

$$
h_\lambda=\widehat\deg(\bar\lambda)/d,
\quad B=\log N\mathfrak f/d,
\quad \delta_K=\log|D_K|/d.
$$

Then mu(F)=-h_lambda and mu(G)=h_lambda-B, so

$$
\boxed{2h_\lambda+s(E_{\mathrm{Hdg},\Omega})\le B+\delta_K-\log2.}
$$

Equivalently,

$$
h_\lambda\le\tfrac12(B+\delta_K-\log2-s(E_{\mathrm{Hdg},\Omega})).
$$

The identification of h_lambda with a selected Faltings-height convention, and of these norms with the repository's analytic Serre normalization, must include the exact trace and 2pi factors. No arbitrary metric rescaling is used to improve the estimate. The above formula is exact for the explicitly Serre-isometric metric convention; another convention requires its known correction.

**The decisive sign:** an upper height estimate requires a **lower** bound on s of this particular arithmetic Hodge extension, i.e. quantitative non-smallness of its integral/archimedean splitting class. Proving that its theta defect is small gives no such lower bound. Qualitative nonzero is also insufficient: nonzero points of a torus can approach zero arbitrarily closely.

This does not invalidate the earlier note's upper-defect strategy for a different compact-support quotient containing the Hodge contribution as quotient. It shows that the two exact sequences have different orientations and cannot be interchanged without checking which term the desired height belongs to.

## 5. Connecting arithmetic extension size to the existing theta defect

Here is a useful direct deduction, not claimed to be new in the literature or checked in Lean.

Let 0->N->E->W->0 be an admissible Euclidean lattice extension. In an integral splitting, write

$$
\|(n,w)\|_E^2=\|n-Tw\|_N^2+\|w\|_W^2.
$$

For any t>0,

$$
\boxed{\beta_E(t)\le\tfrac12\log\det_\mathbf R(1+T^*T).}
$$

Proof. Pair the n and -n terms to obtain

$$
\frac{\sum_n e^{-\pi t\|n-Tw\|^2}}{\Theta_N(t)}
\ge e^{-\pi t\|Tw\|^2}.
$$

Averaging over the Gaussian on W gives

$$
e^{-\beta_E(t)}\ge
\frac{\sum_w e^{-\pi t\langle(1+T^*T)w,w\rangle}}{\Theta_W(t)}.
$$

Poisson summation converts this ratio into det(1+T*T)^(-1/2) times a ratio of dual theta sums. Since (1+T*T)^(-1)<=1, that last ratio is at least one. Taking negative logarithms proves the bound.

For an extension over O_K, minimize over integral O_K-linear splittings and put r=min(rk G,rk F). The real rank of T is at most dr and its squared Hilbert-Schmidt norm at the minimum is d exp(2s). The arithmetic-geometric mean bound on singular values gives

$$
\boxed{\frac{\beta_E(t)}d\le
\frac r2\log\left(1+\frac{e^{2s(E)}}r\right).}
$$

This provides an explicit adapter between the arithmetic extension torus and the project's existing Gaussian defect. It is consistent with the related near-splitting estimates in [BK], Proposition 3.5.7.

For rank-one terms, **if** an independent theorem proves beta_E(1)/d >= b > 0 for the actual arithmetic Hodge extension, then

$$
s(E)\ge\tfrac12\log(e^{2b}-1),
$$

and the preceding height inequality becomes

$$
2h_\lambda\le B+\delta_K-\log2-\tfrac12\log(e^{2b}-1).
$$

This is a conditional reduction, not an established uniform lower bound b. It identifies precisely what a theta-based non-smallness result would have to produce. There is no assertion that a positive lower bound independent of the curve exists.

## 6. A two-sided Fourier-tail estimate

From Poisson summation in the kernel (compare Bost [B], Proposition 2.8.3),

$$
e^{-\beta_E(t)}=
\mathbb E_{\xi\sim\nu_{N^\#,1/t},\,w\sim\nu_{W,t}}
\cos(2\pi\langle\xi,Tw\rangle).
$$

The two variables are independent. Define

$$
p_N=1-\Theta_{N^\#}(1/t)^{-1},\qquad
p_W=1-\Theta_W(t)^{-1}.
$$

The phase is one whenever either variable is zero, and 0<=1-cos<=2. Therefore

$$
0\le1-e^{-\beta_E(t)}\le2p_Np_W.
$$

Whenever 2p_Np_W<1,

$$
\boxed{\beta_E(t)\le-\log(1-2p_Np_W).}
$$

This bound uses small Gaussian tails on both sides. It can be sharper than the branch's one-sided kernel smoothing criterion. It does not presuppose a bound on the norm of T.

## 7. An actual elliptic period-lattice calculation

Let tau=x+iy with y>0. For E_tau=C/(Z+tau Z), use the polarization-normalized homology metric

$$
\|(m,n)\|_\tau^2=|m+n\tau|^2/y=(m+xn)^2/y+yn^2.
$$

It is dual to the standard Hodge norm ||dz||^2=y, cf. Hain [H], section 5.5. The cusp marking selects the primitive cycle (1,0), giving

$$
0\to N_\tau=\mathbf Z(1,0)\to H_1(E_\tau,\mathbf Z)\to W_\tau=\mathbf Z\to0.
$$

The kernel generator has norm 1/sqrt(y), the quotient generator has norm sqrt(y), and N_tau^# and W_tau are both sqrt(y) Z. The shear parameter x is well-defined modulo integers; tau->tau+1 preserves the marked extension up to integral isometry.

Write vartheta(a)=sum_{n in Z} exp(-pi a n^2). Poisson in the first coordinate gives

$$
e^{-\beta_\tau(t)}=
\frac{\sum_{k,n\in\mathbf Z}
 e^{-\pi y(k^2/t+tn^2)}\cos(2\pi knx)}
{\vartheta(y/t)\vartheta(ty)}.
$$

At t=1, the two-tail estimate becomes

$$
\boxed{0\le\beta(x,y)\le
-\log\left(1-2\left(1-\vartheta(y)^{-1}\right)^2\right).}
$$

For y>=sqrt(3)/2 this is <0.028. This decimal can also be bounded without a numerical theta evaluator, using

$$
\vartheta(y)-1\le\frac{2e^{-\pi y}}{1-e^{-3\pi y}}.
$$

For a rational certificate, use pi>3.14 and sqrt(3)/2>0.866, bound exp(3.14*0.866) below by its degree-20 Taylor polynomial, and use -log(1-u)<=u/(1-u). Exact fraction arithmetic gives an upper bound approximately 0.0279117034984, strictly below 0.028. The script records the rational numerator/denominator and verifies the final inequality exactly; pi>3.14 is the standard external constant bound. The sharper theta-valued bound remains the primary formula.

As y tends to infinity, put a=e^{-pi y}. The k,n=+/-1 terms yield

$$
\boxed{\beta(x,y)=4(1-\cos2\pi x)e^{-2\pi y}+O(e^{-3\pi y})
=8\sin^2(\pi x)|q|+O(|q|^{3/2}),}
$$

uniformly in x, where q=e^{2pi i tau}. At x integral the extension splits and beta is exactly zero.

### Numerical checks (x=1/2, t=1)

| y | beta | Two-tail upper bound |
|---|---:|---:|
| sqrt(3)/2 | 0.0274414616094 | 0.0274573368874 |
| 1 | 0.0127377572119 | 0.0127398263085 |
| 2 | 0.0000276918867992 | 0.0000276918871599 |
| 4 | 9.72910965258e-11 | 9.72910965258e-11 |
| 8 | 1.18322769271e-21 | 1.18322769271e-21 |

The attached script checked 60 (x,y,t) points, the Fourier-tail and log-determinant bounds, x->x+1 and t->1/t symmetries, and 5 independently summed primal/Fourier formulas. Analytic Fourier truncation error is below 1e-170 on that grid; floating-point operations used 90 decimal digits and were not interval-certified. The 12 displayed significant digits are ample for the comparison; they are not substitutes for the symbolic proof.

### What this result does not prove

This is the **marked integral Betti/vanishing-cycle extension**, not the integral arithmetic Hodge extension of sections 1 and 4. The Hodge subspace of de Rham cohomology is not the same subspace as the marked real homology cycle. An arbitrary symplectic basis of periods is not an O_K-basis of arithmetic de Rham cohomology.

Also, as y->infinity,

$$
h_\theta(H_1(E_\tau,\mathbf Z);1)=\tfrac12\log y+o(1),
$$

while beta tends to zero. Therefore small lifting defect does **not** make the ambient theta size bounded. The pure period calculation settles an analytic regression test and supplies a usable local estimate, but not the missing global height inequality.

## 8. Literature assessment and change to the research priority

The closest sources to the desired programme are now **Cais + Liu-Saito + Bost-Kunnemann**, not merely general theta cohomology. They provide a real geometric object, its integral comparison at bad reduction, and an arithmetic extension-size framework. This is stronger than an interface with assumed exactness or duality.

Bost-Charles [BC] remains relevant to independent ambient bounds. Its Theorem 8.2.2 requires a pseudoconcave formal-analytic surface, including positive arithmetic degree of the capacitary normal line; its bound has that degree in the denominator. The theta Hilbert-Samuel assertion in Theorem 8.2.5 assumes a big nef Hermitian line and invokes Zhang's theorem. These hypotheses must be proved for the proposed application; they are not free consequences of the theta formalism. Fixed-model/tensor-power asymptotics also do not automatically control the fixed-object lifting defect.

Osipov's 2019 arithmetic-surface theta/duality paper remains a relevant bibliographic lead. Its primary abstract was found, but a complete theorem-level proof was not obtained in this session. No claimed consequence here depends on that paper.

### Next mathematically meaningful task

Construct the **same integral arithmetic Hodge extension** for a concrete semistable elliptic model, using original H^0(Omega), H^0(omega), truncated hypercohomology, and the canonical archimedean Hodge splitting. Compute its splitting class modulo the actual Hom lattice, including all finite-prime denominator corrections. This will show whether a useful family-uniform lower estimate for size, or a corresponding lower theta-defect estimate, is plausible.

In parallel, the finite conductor theta profile in section 2 and the size-to-theta comparison in section 5 are concrete formalization targets using existing project donors. They are not reasons to rebuild a full analytic stack. None of these steps authorizes a claim that Parshin's absolute Hodge localization, a supported ambient bound, or genus-three BMY is complete.

## References and exact places checked

[C1] Bryden Cais, *Canonical integral structures on the de Rham cohomology of curves*, Ann. Inst. Fourier 59 (2009), 2255-2300. ArXiv:0806.2688v3. Propositions 5.7-5.8, Theorem 5.11, Lemmas 6.4-6.5, Theorem 6.7, Remark 6.9. https://arxiv.org/abs/0806.2688 ; https://aif.centre-mersenne.org/articles/10.5802/aif.2490/

[C2] Bryden Cais, *Canonical extensions of Neron models of Jacobians*. Theorem 1.2, Proposition 5.1 and Corollary 5.6; relation of the dualizing-complex lattice to canonical Neron extensions. https://arxiv.org/abs/0909.1849

[LS] Qing Liu and Takeshi Saito, *Inequality for conductor and differentials of a curve over a local field*, J. Algebraic Geometry 9 (2000), 409-424. Main statement checked from the author's source and its precise reproduction as Cais Theorem 6.3. https://www.math.u-bordeaux.fr/~qliu/articles/conduct-ineg.pdf

[BK] Jean-Benoit Bost and Klaus Kunnemann, *Hermitian vector bundles and extension groups on arithmetic schemes. I. Geometry of numbers*, Adv. Math. 223 (2010), 987-1106. Introduction (0.4), section 3.5 definition of size, Proposition 3.5.7, Theorem 3.7.3. https://arxiv.org/abs/math/0701343

[K05] Klaus Kunnemann (joint work with J.-B. Bost), *Hermitian vector bundles and extension groups on arithmetic varieties*, Oberwolfach Report 1/2005, printed p.56. A report of the elliptic Hodge-extension application, not a full proof of its height normalization. https://ems.press/content/serial-article-files/45975?nt=1

[B] Jean-Benoit Bost, *Theta invariants of Euclidean lattices and infinite-dimensional Hermitian vector bundles over arithmetic curves*. Propositions 2.8.1 and 2.8.3 and the preceding Gaussian Poisson discussion. https://arxiv.org/abs/1512.08946

[H] Richard Hain, *Lectures on moduli spaces of elliptic curves*, section 5.5, Hodge metric and cusp extension. https://arxiv.org/abs/0812.1803

[BC] Jean-Benoit Bost and Francois Charles, *Quasi-projective and formal-analytic arithmetic surfaces*, arXiv:2206.14242v2. Theorems 8.2.2, 8.2.5 and Proposition 8.2.6. https://arxiv.org/abs/2206.14242

[O] D. V. Osipov, *Grothendieck-Serre Duality and Theta-Invariants on Arithmetic Surfaces*, Doklady Mathematics 100 (2019), 385-388. DOI:10.1134/S1064562419040197. Abstract-level inspection only. https://journals.rcsi.science/1064-5624/article/view/225702