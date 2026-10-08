# Genus-three double-conic pencil: removing the compact-parameter restriction

Date: 7 October 2026. Repository: ChangweiZhou/arithmetic-cohomology.
Pinned branch: codex/parshin-ramification.
Pinned head: 43d0d15ae4145f807fbe2b13319980753cc7835e.

## 0. Status and new output

This is a new paper-level deduction. It is not a Lean receipt and it does not change the repository. The accompanying Python script checks exact polynomial and scalar identities, not geometric models, period integrals, arithmetic Noether, or the final arithmetic theorem.

The latest repository package formalizes fixed-model deductions and rational-parameter comparisons on compact smooth parameter subsets. It retains the actual stable-family, adjunction/direct-image, global Cartier-pair, Hodge-metric and numerical-Noether realizations. These remain explicit here. We add the standard nonseparating one-node degeneration theorem and derive its required genus-three coefficients.

Under those stated geometric and analytic realizations, the SAME frozen pencil satisfies

    W(C_s) <= (7/3) D(C_s) + C

for every rational parameter s in P^1(Q) with smooth generic fibre. The constant is uniform in s, including sequences approaching nodal parameters. D is the full stable nodal discriminant, normalized by a stable-reduction field degree; W is the normalized Arakelov self-intersection appearing in numerical Noether, not Zhang's admissible self-intersection. This is not a result for every genus-three curve, for arbitrary algebraic parameter points, or for radical/conductor discriminants.

The sharper asymptotic W/D -> 5/13 on a fixed compact smooth locus is preserved. The new uniform coefficient 7/3 is not claimed sharp. The previous Pell prediction is recovered with W/D -> 43/108.

No common-cover anomaly or universal Prym positivity theorem is proved here. The new GitHub work is fixed-model realization, so this iteration uses that newly strengthened interface before trying to transfer intrinsic-cover metrics.

## 1. Frozen data and current source scope

The family is

    XZ-Y^2 = s w,
    w^2 = X^4+Y^4+Z^4+X^3Y+2XYZ^2+3YZ^3+Y^3Z.

At infinity r=1/s its plane equation is f-r^2q^2=0. The finite central fibre s=0 is smooth hyperelliptic; infinity is smooth and nonhyperelliptic. The certified polynomial facts give 26 distinct critical parameters, each with one transverse nonseparating node under the stated geometric interpretation. There is no boundary at 0 or infinity.

The actual Hodge line, under the adjunction/direct-image comparison, is O(3). The full boundary Cartier pair is (O(26),P_h), where P(s)=p(s^2) and P_h(u,v)=v^26 p(u^2/v^2).

The newest FORMALIZATION.md does NOT claim a fully constructed stable weighted-Proj family, the local regularity of q,w on the double-plane surface at its eight basepoints, all cohomology/base-change comparisons, or the final actual metric realization. It also keeps distinct the regular pair (q-sw,w^2-f), now proved, from that basepoint regularity assertion. We do not upgrade any of those statements here.

The source CHECKS.json reports an ordinary default-target Lake build passing 9426 jobs, a source scan of 1400 files, and 44/44 named axiom receipts. These are repository receipts, not a build rerun in this iteration.

## 2. The fixed-model arithmetic inputs, before imposing compactness

For a primitive integer pair (u,v), let R0=sqrt(u^2+v^2) and H=log R0. Thus R0>=1. Write s=[u:v] and assume P_h(u,v)!=0.

The realized fixed-model comparison gives a uniform constant C_Dfin with

    |D(C_s)-log|P_h(u,v)|| <= C_Dfin.                       (2.1)

This follows from actual section/divisor comparisons and fixed vertical coefficients, normalized by sum e_w f_w=[L:Q]. In particular the constant does not depend on the chosen stable-reduction extension L. Exceptional primes, including 2, stay in this constant.

Transport the actual Hodge metric through lambda_H=O(3). Let phi(s) be the log ratio of this metric to the third power of the Fubini-Study metric. This ratio is a genuine scalar on the smooth complex parameter locus and is independent of the local nonzero line vector used to compute it. The corresponding Hodge height satisfies

    h_lambda(C_s)=3H-phi(s)+e_fin(s),   |e_fin(s)|<=C_Hfin. (2.2)

This is the same arithmetic line at all places. It is not a new optimization of local frames. Near a node phi is allowed to diverge.

For rational parameters all complex embeddings of any stable-reduction extension see the same C_s, so degree normalization does not introduce a new archimedean parameter distribution.

The two-sided comparisons (2.1)-(2.2) remain geometric realization inputs at the formalization level. The current code proves their normalized arithmetic consequences from its exact Cartier/section interfaces.

## 3. Exact factorization: a residual degree-two lower bound

The pinned critical polynomial p satisfies p(1/2)=0. Exact integer division gives

    p(T)=(2T-1) R(T),

where

    R(T) = 1414373655276224 T^12
         - 9297541006669248 T^11
         + 27098725485932096 T^10
         - 47099349563859224 T^9
         + 54333206733113363 T^8
         - 40991338314266050 T^7
         + 15059423629864939 T^6
         + 4877980727524056 T^5
         - 8506432438040848 T^4
         + 3305458839391360 T^3
         + 162182439883264 T^2
         - 487988093673472 T
         + 131769647919104.

In particular

    R(1/2)=5085276642893043/256 != 0.

Define homogeneous integer forms

    A(u,v)=2u^2-v^2,
    B(u,v)=v^24 R(u^2/v^2),
    P_h=A B.

Their degrees are 2,24,26. They have no common projective zero: at A=0 the ratio u^2/v^2=1/2 and B is nonzero; at infinity A and B are nonzero.

### General elementary factor lemma

If homogeneous integer forms A,B of degrees a,b>0 have no common zero on the real projective line, then there is c>0 such that for integer (u,v) with A(u,v)B(u,v)!=0,

    |A(u,v)B(u,v)| >= c (u^2+v^2)^(min(a,b)/2).          (3.1)

Proof. On the real unit circle, max(|A|,|B|) is continuous and never zero, so has a positive minimum c. After normalizing (u,v), either |A(u,v)|>=c R0^a or |B(u,v)|>=c R0^b. The other factor is a nonzero integer and has absolute value at least one. Since R0>=1, (3.1) follows. Primitivity is needed for the arithmetic height convention, but not for this elementary inequality.

This use of compactness is valid EVEN AT boundary roots: it concerns the maximum of the two coprime factors, not a positive lower bound for their vanishing product.

### An explicit rational constant for this pencil

The verifier produces the integer identity

    B = A J + k u^24,
    k = 81364426286288688,

where J is homogeneous of degree 22 and the sum of the absolute values of its coefficients is

    C_J=124746157522772368.

On u^2+v^2=1, if |u|<=1/2 then |A|=|3u^2-1|>=1/4. Otherwise

    k 2^-24 <= k|u|^24 <= |B|+C_J |A|.

Thus one valid constant in (3.1) is

    c=min(1/4,k/(2^24(1+C_J)))
      =5085276642893043/130805826870598559596544 >0.

No assertion about a sharp constant is made. Combining (3.1) for (a,b)=(2,24) with (2.1) proves

    D(C_s) >= 2H-C_low,                                   (3.2)
    C_low=C_Dfin-log c.

This is the nontrivial arithmetic coercive estimate used below. It does not use Roth, an irrationality exponent, the radical of P_h, or a bound on the degree of a stable extension.

## 4. One global boundary-proximity variable

Put

    Xi(s)=|P_h(u,v)|/(u^2+v^2)^13.

This is independent of scaling (u,v). It is the absolute normalized value of the boundary section on P^1(R). Choose A0>=e*max_{u^2+v^2=1}|P_h(u,v)| and define on the smooth locus

    L(s)=log(A0/Xi(s)) >= 1.                               (4.1)

At a simple real boundary root alpha, the actual smoothing parameter t_alpha differs from a local parameter by a holomorphic unit, because the node smoothing is transverse. Thus

    L(s)=-log|t_alpha(s)|+O(1).                            (4.2)

The constant log A0 is retained in the bounded error. From (2.1),

    D(C_s)=26H-L(s)+e_D(s),   |e_D(s)|<=C_D.              (4.3)

On compact smooth parameter sets L stays bounded. Near any node L tends to infinity. There are finitely many nodes and no simultaneous-node degeneration in this fixed pencil.

## 5. Actual nonseparating Hodge and delta asymptotics

Analytic input: the usual one-node nonseparating degeneration theorem in the specified Arakelov/Hodge normalization. Robin de Jong, arXiv:1511.06567, equation (1.4) gives

    delta_F(C_t)=((4g-1)/(3g))*(-log|t|)
                   -6log(-log|t|)+O(1).

For g=3 this is

    delta_F(C_t)=(11/9)*L_t-6log L_t+O(1).                (5.1)

The paper defines its asymptotic equivalence by a continuously extending remainder; in particular it implies the bounded remainder used here. It is a supplied standard analytic theorem, not newly reproved in this note.

The genus-three loop graph has one vertex of weight 2. Its graph volume is 1 and its epsilon invariant is (g-1)/(3g)=2/9, also giving 1+epsilon=11/9. This checks the coefficient independently of source notation.

For clarity about the determinant metric, the Hodge norm of a nonvanishing stable local frame satisfies

    log||sigma_lambda||_Hodge=(1/2)log L_t+O(1).          (5.2)

Here is the needed period/frame explanation. On the normalization, two limiting forms are holomorphic and the third has opposite simple residues at the two preimages of the node. Normalize the third residue so that its vanishing-cycle period is 1. Choose the two surviving A-cycles so the normalization's 2x2 A-period matrix is invertible. The 3x3 A-period matrix of the chosen regular family frame has a triangular invertible limit. Its determinant therefore contributes only a bounded log term. In a symplectically normalized basis, the imaginary period matrix has a positive genus-two block, bounded cross terms, and one entry L_t/(2pi)+O(1). Its determinant is a positive constant times L_t(1+o(1)). Riemann's bilinear relation and the invertible A-period change then give (5.2), including the factor 1/2 for UNSQUARED determinant norms. The analytic plumbing/period realization is still required, rather than inferred from a supplied arbitrary Gram matrix. This is consistent with de Jong's equation (1.6).

Because the reference Fubini-Study metric is regular and nonzero in a local stable frame, (5.2) gives

    phi(s)=(1/2)log L(s)+O(1).                            (5.3)

The two remainders in (5.1),(5.3) are uniformly bounded near every real node. On the complement of finitely many small node neighborhoods, the parameter locus is compact and smooth; both remainders are continuous and bounded there. Taking finitely many maxima yields GLOBAL constants such that, for all smooth rational s,

    h_lambda(C_s)=3H-(1/2)log L(s)+e_h(s), |e_h|<=C_h,
    delta_F(C_s)=(11/9)L(s)-6log L(s)+e_F(s), |e_F|<=C_F. (5.4)

This also covers s=0 and infinity, which are smooth. No lower bound on a nonzero Petri norm is imposed at the smooth hyperelliptic parameter 0.

## 6. The correlated global identity

Retain numerical Noether in exactly the convention

    12 h_lambda = W + D + delta_F + c_3,                 (6.1)

where c_3 is the fixed genus normalization. The source de Jong, arXiv:1711.02990, equation (4.3), uses delta_F-4glog(2pi); this is absorbed in c_3 and not set to zero.

Substitute (4.3) and (5.4). The logarithmic terms cancel:

    W = 10H-(2/9)L + 12e_h-e_D-e_F-c_3.

Equivalently,

    9W-2D = 38H + E(s),                                (6.2)
    E=108e_h-11e_D-9e_F-9c_3.

Hence

    |9W-2D-38H| <= C_corr,
    C_corr=108C_h+11C_D+9C_F+9|c_3|.                    (6.3)

This is uniform on the whole smooth rational parameter locus. It is not obtained by declaring L to be finite nodal mass; L is a real proximity and (4.3) is an exact all-place comparison up to its fixed error.

## 7. Uniform 7/3 bound

The elementary factor estimate (3.2) implies 38H<=19D+19C_low. Combining with (6.3),

    9W <= 21D+19C_low+C_corr.

Therefore

    W(C_s) <= (7/3)D(C_s)+C_*,                          (7.1)
    C_*=(19C_low+C_corr)/9,

for every s in P^1(Q) with P_h(s)!=0, under the stated geometric and analytic realizations. D is nonnegative for the actual stable discriminant. Thus this is stronger than a coefficient-three bound on this fixed rational family. It is not a sharp-slope claim.

Under the separate actual individual-RR realization for the corrected Prym line,

    Cbar=(7W-5D)/12 <= (17/18)D+(7/12)C_*.

For a raw corrected determinant degree over L,

    degree(C)/[L:Q] <= 714D+441C_*.

The original coefficient-three consumer permits 1008D on the right. No raw partition lower wall or uncontrolled spectral remainder is used. Prym redundancy is not the source of (7.1); the packet faithfully records the result after its RR comparisons are supplied.

## 8. Pell sequence: a consistency test, not an extra assumption

Let v_m+u_m sqrt(2)=(3+2sqrt(2))^m. Then v_m^2-2u_m^2=1, the pair is primitive, and s_m=u_m/v_m tends to 1/sqrt(2). At these points A(u_m,v_m)=-1, so

    P_h(u_m,v_m)=-v_m^24 R(u_m^2/v_m^2).

Since R(1/2)!=0, the boundary comparison gives D=24log v_m+O(1). Since H=log v_m+O(1), (6.2) gives

    W=(86/9)log v_m+O(1),
    W/D -> 43/108.

Equivalently L=2log v_m+O(1). This recovers the earlier one-node prediction with the Hodge/delta loglog cancellation checked. On a compact smooth sequence L=O(1), (4.3),(6.2) instead recover D=26H+O(1), W=10H+O(1), and W/D->5/13. There is no contradiction: the two arithmetic parameter regimes are different.

## 9. A reusable genus-three fixed-pencil criterion

The mechanism is not particular to the numerical manipulation 26,3. Consider a fixed stable genus-three family over P^1_Q, with the same kind of realized integral comparison, Hodge degree a, and a reduced boundary section F of degree N. Assume every geometric boundary fibre has exactly one nonseparating node and transverse smoothing. If an arithmetic lower bound

    D >= rH-O(1), r>0,

is proved independently, the preceding local-to-global argument gives

    W=(12a-11N/9)H+(2/9)D+O(1).

When 12a-11N/9>=0,

    W <= [2/9+(12a-11N/9)/r]D+O(1).                     (9.1)

A concrete sufficient source for r is a factorization of F into pairwise coprime positive-degree homogeneous integer forms F_i: one may use r=N-max_i deg F_i. Near a real root of one factor, all the other normalized factors are bounded away from zero; the remaining integral nonzero factor has absolute value at least one. Away from all real roots, the normalized whole product is bounded below. The two-factor lemma above is the simplest case. Full irreducibility of any factor is not required.

For a coefficient-three bound it suffices that r>=(108a-11N)/25 (in the positive-coefficient case). Here a=3, N=26, r=2 and 38/25<2. The common curve parameter, fixed coefficient arithmetic, full node multiplicities, and actual analytic boundary coefficients are all essential. This is not a pure positivity theorem on M_3.

## 10. Formalization target

Do not re-prove or change the frozen double-conic coordinate, fixed-model, and all-place packages.

A. Exact polynomial extension:
  - Construct R in Z[T] and prove p=(2T-1)R.
  - Prove the exact value of R(1/2) after clearing denominators.
  - Homogenize to A,B and prove the optional explicit identity B=AJ+k u^24.
  - Prove the global nonvanishing-max factor lemma, integer nonzero lower bound, and |P_h|>=cR0^2.
  - Feed the existing all-prime boundary consumer to obtain D>=2H-C.

B. Actual analytic boundary adapter:
  - Use the already specified stable nodal model, not an arbitrary positive matrix.
  - Construct/identify the nonvanishing Hodge determinant frame and period comparison.
  - Take the standard delta degeneration theorem with its precise 11/9 and -6 coefficients as a named input until independently formalized.
  - Show L=-log|t|+O(1) from the actual simple boundary section.
  - Glue finitely many one-node estimates with the smooth complement to derive global bounded remainders. Do not supply their uniformity as a final target field.

C. Coupled conclusion:
  - Derive 9W-2D=38H+O(1) using Noether with its constant retained.
  - Combine with the polynomial lower bound to prove the uniform 7/3 result.
  - Recover both the compact 5/13 and Pell 43/108 limits.

The source-level geometric obligations documented by the current repo remain: actual weighted-Proj stable family, basepoint regularity of q,w on the surface, relative adjunction/base change, actual global Cartier pairs and trait gluing, prescribed Hodge metric and numerical Noether. No claim is made that a clean axiom audit discharges those assumptions. The new full-rational-parameter result is paper-level until these analytic and polynomial deductions are compiled and the geometric instances are supplied.

## 11. Sources and checks

Pinned source files:
- https://github.com/ChangweiZhou/arithmetic-cohomology/blob/43d0d15ae4145f807fbe2b13319980753cc7835e/docs/Parshin/PrymFixedModelRealization/FORMALIZATION.md
- https://github.com/ChangweiZhou/arithmetic-cohomology/blob/43d0d15ae4145f807fbe2b13319980753cc7835e/docs/Parshin/PrymFixedModelRealization/CHECKS.json
- https://github.com/ChangweiZhou/arithmetic-cohomology/blob/43d0d15ae4145f807fbe2b13319980753cc7835e/RequestProject/Parshin/PrymFixedModelRealization/CompactRationalNumberField.lean
- https://github.com/ChangweiZhou/arithmetic-cohomology/blob/43d0d15ae4145f807fbe2b13319980753cc7835e/RequestProject/Parshin/PrymDoubleConic/PolynomialGrowth.lean

Primary analytic/geometric references (explicit inputs, not newly reconstructed in full):
- Robin de Jong, Faltings delta-invariant and semistable degeneration, arXiv:1511.06567, equations (1.4), (1.6), and Theorem 1.1. PDF pages 3 and 4 were visually inspected for the coefficients and norm convention.
- Robin de Jong, On the height of Gross-Schoen cycles in genus three, arXiv:1711.02990, equation (4.3), for the Arakelov Noether normalization. Do not substitute equation (4.4)'s admissible self-intersection without its extra finite epsilon correction.

The script verify_all_rational_extension.py performs 30 named exact algebraic checks and 16 finite Pell arithmetic regressions. It checks no periods, Hodge metrics, stable arithmetic models, infinite families by sampling, or Lean proofs. The nonvanishing-max inequality and uniform analytic gluing are proved in this note rather than certified by the finite regressions. The numerical values of C_Dfin, C_h, C_F and hence the final arithmetic constant are not evaluated.
