# Parshin / Petri iteration: a non-collapsing complex Plücker packet

**Snapshot:** 9 October 2026; research head `a009fce`. **Target:** the original hyperelliptic height bound using **reduced** node support, plus the four-factor weighted radical. **Status:** a complex evaluation theorem for one family and exact radical/excess identities. No universal Arakelov inequality.

## Executive result

The last `UnitCentre` iteration proved, in Lean, that one projection from the Eisenstein point gives finite-free 12-dimensional quotient-fibre algebras and primitive canonical/quadratic evaluation matrices over the entire parameter ring. The unresolved question was whether auxiliary fibre discriminants of size `a^6` necessarily impose a logarithmically growing **archimedean evaluation loss**. They do **not** for the natural *pointwise Fubini--Study evaluation metric* on this pencil.

Let `rho` satisfy `rho^2-rho+1=0` and choose its embedding `rho=e^{i*pi/3}`. For positive real `a`, define

\[
F_a=(a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4),\qquad
\pi=[Y:X-\rho Z].
\]

On the chart `T=X-rho Z=1`, the three chosen fibres have base values `b in {0,1,rho}` and points `[1+rho z:b:z]`. Write `Z_{a,b}` for the four roots in `z` of `F_a(1+rho z,b,z)=0`, with multiplicities. For sufficiently large `a`, all twelve are distinct.

**Theorem (compact-core Plücker non-collapse).** Let `E_1(a)` be the `12 x 3` matrix with rows

\[
\frac{(1,b,z)}{(1+|b|^2+|z|^2)^{1/2}},
\]

and let `E_2(a)` be the `12 x 6` matrix with rows

\[
\frac{(1,b,b^2,z,bz,z^2)}{1+|b|^2+|z|^2},
\qquad (b,z)\in\bigcup_b\{b\}\times Z_{a,b}.
\]

For `r=3,6`, define the **complete** Plücker norm

\[
\mathsf P_r(E)=\left(\sum_{|I|=r}|\det E_I|^2\right)^{1/2}
=\sqrt{\det(E^*E)}.
\]

Then `mathsf P_3(E_1(a))` and `mathsf P_6(E_2(a))` have **strictly positive finite limits** as `a -> +infinity`. In particular there are positive constants `c_i,C_i` and `a_0` such that

\[
0<c_i\le\mathsf P(E_i(a))\le C_i\quad (a\ge a_0),
\]

and the correlated complex ratio

\[
\boxed{\mathcal A(a)=\log\mathsf P_6(E_2(a))-4\log\mathsf P_3(E_1(a))=O(1)}
\]

converges. This is a genuine **one-sided norm bound** on an explicitly defined geometric evaluation packet, not an Arakelov height bound for the stable Hodge line.

### Proof (exact minors and separated limiting roots)

The normalized quartic `F_a/a` tends to the *smooth* limiting plane quartic `F_infty=(XZ-Y^2)^2+(X^4+Y^4+Z^4)`. Its restriction to the chosen fibre is the cubic

\[
\begin{aligned}
H_b(z)={}&(2\rho-4)z^3+(6\rho-5-2\rho b^2)z^2\\
&+(4\rho-2b^2)z+(1+2b^4).
\end{aligned}
\]

Direct exact computation in `Q[rho]` gives

\[
\operatorname{disc}(H_0)=12\rho,\quad
\operatorname{disc}(H_1)=36(71\rho-29),\quad
\operatorname{disc}(H_\rho)=-720\rho.
\]

All are nonzero. For each `b`, three roots of the quartic remain bounded and converge, individually after labelling, to the three distinct roots of `H_b`. A fourth root escapes linearly with `a`, with the same leading coefficient in all three fibres (this also follows from the already formalized `UnitCentre.Infinity` scaling). The normalized rows therefore have limits, even for the three escaping points (which tend projectively to the common smooth centre).

Take all three bounded limiting roots `z_0,z_1,z_2` above `b=0`, any two distinct bounded roots `w_0,w_1` above `b=1`, and one bounded root `v_0` above `b=rho`. For the six quadratic evaluation rows the determinant is the exact polynomial identity

\[
\boxed{
\det\begin{pmatrix}
1&0&0&z_0&0&z_0^2\\
1&0&0&z_1&0&z_1^2\\
1&0&0&z_2&0&z_2^2\\
1&1&1&w_0&w_0&w_0^2\\
1&1&1&w_1&w_1&w_1^2\\
1&\rho&\rho^2&v_0&\rho v_0&v_0^2
\end{pmatrix}
=\rho(\rho-1)(w_0-w_1)\prod_{i<j}(z_i-z_j).}
\]

Since `rho(rho-1)=-1` and the limiting cubic roots are distinct, this minor is nonzero. Its Fubini--Study row denominators remain bounded above and below, hence the **normalized** minor converges to a nonzero limit. For degree one, two distinct `b=0` bounded roots and one `b=1` bounded root yield determinant `z_0-z_1`, again nonzero. The complete Plücker norms dominate these minors. Conversely every normalized degree-one or degree-two row has Euclidean norm at most one, so Cauchy--Binet/Hadamard gives `P_r <= sqrt(binomial(12,r))`. As the whole row multiset admits a projective limit, both complete norms converge. QED.

The nonzero-minor computation is independent of the specific value of the selected `b=rho` root; it **does not choose different global rational sections** at individual primes. It merely bounds the one globally specified Plücker vector at the complex embeddings.

## The coordinate artifact, and its precise limitation

The three **unnormalized** auxiliary fibre discriminants have logarithmic size `6 log a + O(1)` each, or `18 log a + O(1)` in total. An affine splitting-point evaluation uses rows `(1,b,z)` and `(1,b,b^2,z,bz,z^2)` *without* projective denominators. For these matrices, a direct escaped-root/row-wedge argument yields

\[
\log\mathsf P_3(E_1^{\rm aff})=\log a+O(1),\qquad
\log\mathsf P_6(E_2^{\rm aff})=3\log a+O(1),
\]

hence `log P_6 - 4 log P_3 = -log a + O(1)` in the **affine** frame. The same ratio has a finite limit in the projectively normalized frame. Thus a growing fibre discriminant alone is *not* an intrinsic lower-bound obstruction for an evaluation determinant.

The independent numerical check (full Cauchy--Binet norm, all twelve roots) illustrates the distinction:

| `a` | `log P_3(E_1^FS)` | `log P_6(E_2^FS)` | `log P_6 - 4 log P_3` (FS) | Same ratio (affine) |
|---:|---:|---:|---:|---:|
| 25 | 1.636373 | -1.052073 | -7.597565 | -10.653540 |
| 125 | 1.637184 | -1.047437 | -7.596175 | -12.275901 |
| 625 | 1.637343 | -1.046547 | -7.595919 | -13.887987 |
| 3125 | 1.637374 | -1.046371 | -7.595869 | -15.497957 |
| 15625 | 1.637381 | -1.046336 | -7.595859 | -17.107501 |

These decimals are a regression check only. The non-collapse theorem is proved by the explicit nonzero limiting minor.

This is **not** proof that the original cover-coordinate Cauchy estimate has `O(1)` slack: near the escaping point the map `pi` degenerates in the limiting presentation, and its coordinate discs and `d pi` can have parameter-dependent factors. The pointwise projective metric and the Hodge/Arakelov metrics are uniformly comparable along this particular smooth compact **complex** family after normalizing its defining equation, but transporting that comparison to the original *integral* stable Hodge lattice is still a separate theorem. The `UnitCentre` packet is algebraically primitive on the singular plane model; it is not the stable Hodge lattice at five. Moreover, a complete Plücker norm is a global vector norm, not a globally chosen scalar minor.

**Mechanism distilled from earlier work:** combine `UnitCentre`'s globally primitive unsplit finite algebra, `Envelope`'s full-minor norm, and the compact smooth limit. This supplies one new **analytic one-sided non-collapse estimate**. It helps eliminate an incorrectly diagnosed archimedean obstruction *for this family*, but supplies no bound on the reduced radical.

## The arithmetic obstruction isolated exactly

For `x=5^N`, set

\[
L_1=x-1,\quad L_2=3x+1,\quad L_3=2x+1,\quad L_4=5x+3,
\quad (w_1,w_2,w_3,w_4)=(2,6,1,4).
\]

Let `S={2,3,5}`, and define the weighted radical `R_N = sum_i w_i log rad_S(L_i)`. Define the **repeated-prime excess**

\[
E_N=\sum_{i=1}^4 w_i\sum_{q\notin S}\bigl(v_q(L_i)-1\bigr)_+\log q
\]

and the exceptional contribution `E_{S,N} = sum_i w_i sum_{p in S} v_p(L_i) log p`. Integer factorization then gives the *exact* equality

\[
\boxed{R_N=\sum_{i=1}^4w_i\log L_i-E_N-E_{S,N}
=13N\log5+O(1)-E_N-E_{S,N}.}
\]

The six determinants `u_i v_j - u_j v_i` for the linear forms `u_i x+v_i` are `4,3,8,1,4,1` up to signs, so distinct `L_i` have no common prime outside `{2,3}`. That disjointness is useful bookkeeping but **does not bound** the repeated-prime excess `E_N`.

For exactly the seven values in the user's original table (`N=3,6,9,12,15,18,20`), exact integer factorization shows **`E_N=0`**. All of their discrepancy from the maximal `13N log5+O(1)` arises at 2 and 3, not from any nonexceptional squared prime factor. This was not recognized in our earlier interpretations of the numerical table. It also does not persist for every N: `7^2 | (5*5^7+3)` and `19^2 | (2*5^14+1)`.

This gives an unambiguous number-theoretic milestone: for the original requested `R_N >= cN` it is enough (and, up to the explicit exceptional term, equivalent) to prove that `E_N + E_{S,N}` consumes **less than the full** `13 N log 5` by a fixed positive linear proportion. Our existing determinant/Noether constructions compute **multiplicities**; they do not yet give this bound on excess multiplicities.

## Assessment of Claude's feedback

1. **Agreed:** Parshin's original formula (10) uses contracted/reduced node count. The `3(D-R)` correction is mandatory. The new analytic lemma does not weaken this obstruction.
2. **Agreed:** `chi'_18`/Noether are global degree identities, not conductor estimates. The rigorous primitive ledger uses de Jong 9.3 and the actual Petri index; 9.6 is explicitly sketched in the published source. Retain `PicardXLH`'s Petri calculation for the Picard calibration.
3. **Refinement:** a claim that the **particular normalized Plücker norm** must shrink as `q^{-c k}` is not invariant under changing the evaluation targets' metric/trivialization. The present theorem gives a counterdiagnostic: it stays bounded below as `a` tends to infinity, including `a=(q^k-1)/3` along appropriate integral sequences when the complex family is smooth. Arithmetic compensation must be sought in the **whole** adelic line, including point heights, different/codifferent, and plane-to-stable lattice transitions. This does not contradict the product formula.
4. **Agreed, with qualification:** the Picard discriminant/fixed-field compensation table is a minimal-ramification local diagnostic, not a numerical bound uniform over all global semistable fields. The new Picard Hensel towers are a useful stress test, but not the missing bound for the original four sequences.
5. **Process:** keep the Picard thickness paper as calibration and pause new detector families. Only make a new Lean branch when the mathematical step changes an *input producer*, not merely a consumer of the desired inequality.

## Single next acceptance gate

**Construct one geometrically identified, metrized determinant comparison** between the universal *plane* `UnitCentre` packet and the *stable* Hodge/Petri evaluation modules. Use the compact-core theorem to bound its true intrinsic complex exterior norm. Then calculate its remaining finite divisor, particularly the stable double-conic transition at five and the nodal strata, and check the **signed** inequality

\[
12\mathcal E\stackrel{?}{\le}D_{\rm thick}+3R_{\rm contracted}+4\delta_\infty+
C_0d(K)+C_1.
\]

At no stage infer this inequality from a unit minor or from an assumed `hGlobal`. Stop if a positive conductor-excess term remains. In parallel, keep `E_N` as the explicit purely arithmetic bottleneck: no new Picard calculation should be counted as progress on it.

## Verification and boundary

`verify_compact_plucker.py` checks exact polynomial identities in `Q[rho]`, cubic discriminants, the two selected determinants, complex normalized/affine full Plücker masses for `a=25,125,625,3125,15625`, and exact radical/excess decomposition for the seven original sample exponents. A JSON receipt records the computations. The proof of non-collapse is the argument above, not the numerical tests. **No fresh Lean kernel proof, stable-model metric adapter, general height inequality, or radical theorem is claimed.** GitHub was inspected read-only and remains unchanged by this iteration.

### Repository sources

- [`UnitCentre` checkpoint](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/UNIT_CENTRE_2026-10-09.txt): actual finite-free quotient packet and primitive minors.
- [`ThicknessErratum` checkpoint](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/THICKNESS_ERRATUM_2026-10-09.md): correct reduced/thickness ledger and witness target.
- [`PrymDoubleConic` checkpoint](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_DOUBLE_CONIC.md): same interior-contact family, conditional global comparison.
- [`PrymKernelComparison` checkpoint](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_KERNEL_COMPARISON.md): genuine Hermitian quotient/norm identities.
