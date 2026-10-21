# Remaining applications for normalized arithmetic Riemann–Roch

Publication anchor: `00fdd35e1dad6fd4e28211db59b11bedc565cfa5`

**Arithmetic RR is not proved.** The common geometric binding and all three actual local increments remain **OPEN**. The actual signed component decomposition is **CLOSED**. Checked source units are not a joint verification of the final endpoint.

## Fixed endpoint and normalization

For the same actual signed Arakelov divisor family on a regular integral projective flat arithmetic surface over R = O_K:

`chi_R(D) = I.pair D (D - omega_rel) / 2 + chi_R(0)`.

Here omega_rel is the **relative** dualizing line omega_(X/R), represented by a chosen genuine canonical divisor with its original line isomorphism and canonical metric. I is the geometric arithmetic intersection pairing, not a kernel chosen to fit chi.

The normalized Haar characteristic is

`chi_R(L) = -log(covol(H0_free)/#Tor(H0)) + log(covol(H1_free)/#Tor(H1)) + (rank_R H0-rank_R H1)*log(covol(R))`.

The base-covolume correction has a **plus** sign. The existing base Haar covolume uses `2^r2 * volume`; both torsion groups and the infinite-place multiplicities are retained. The fixed determinant norm is not defined by the proposed RR recurrence. The actual constant is chi_R(O_X), not a supplied numerical Noether constant.

The geometric hypotheses are those of Faltings §§2 and 4: smooth geometrically irreducible generic curve, in addition to the regular integral arithmetic surface and existing geometric embedding/LCI data. Genus is the actual generic H1(O) dimension. **H0(O)=K is derived, not assumed.** Nor is degree(omega_rel)=2g−2 a numerical hypothesis.

## Terminal call

`rr_of_three_local_insertion_rules_global I omega_rel chi_R (chi_R 0) horizontal vertical infinite rfl hHorizontal hVertical hInfinite hDecompose D`

The original theorem is at `RequestProject/Faltings/NoetherToRRReverse.lean`, commit `868295142f2171d99ca747acc42b32e15d655e9b`, source SHA256 `f7f63ad32537e7a97064daefb461e1ef866342e3ca826929f78d2d329f7e98d8`. It proves the final induction once the inputs are attached; it does not establish the geometric increments.

## Current first uncompleted applications

1. **Common I/O(D)/norm/chi binding.** The signed line fold, distinct-prime local lengths, actual point Green norm, and native independent restriction degree are checked. The arithmetic prime fibre still needs the literal normalized affine/point evaluation attachment. The same fold must then carry the point-up/down norms and vertical determinant transport. Its horizontal restriction normLine retains the unit determinant denominator; its diagonal uses the genuine restriction line, not a free self-intersection constant. Global I evaluation is still open.

2. **Horizontal original Q and connecting maps.** The original unit/coefficient maps, support H0 evaluation, and proof-witness comparison are checked. The first open Q application is the exact Eq.rec transport for `arithmeticComplexQuotientH0Sections_support_apply`, then the original pure-tensor normalization. The repaired transport candidate is untested. The coefficient square still has a pullback/directComplexFibre conversion failure. The actual connecting representative must be attached and the original arrows composed to obtain the needed H0/H1 identifications. No global sheaf IsIso(kappa) is required.

3. **Horizontal determinant and norm.** The all-rank finite quotient Haar/determinant formula, canonical numerator/unit ratio, finite chi evaluation, and original lambda frame are closed. The literal row-map comparison and fixed-list point-norm successor/telescope are not accepted. The product geometric norm identity therefore remains open.

4. **Particular trace representative and metric adjunction.** Normalized S6 trace/naturality, `originalNormalizedAdjunction_lift`, and the algebraic `HorizontalIteration.horizontal_adjunction` are completed results. What remains is the evaluation of the particular original Cartier connecting class under that trace, with scalar +1 or a proved common norm-one sign, and the metric readback of the existing Picard equality. This is **not** a missing abstract trace normalization or local adjunction theorem.

5. **Vertical original determinant transport.** The six-term finite-index/Haar readback, weighted Jacobian, original determinant map cut, and native generator evaluation are checked. The first scalar-to-actual-point-map coordinate application and native fixed-unit pairing remain unaccepted. They must identify the norm term with `-log J0 + log J1` for the same original map and fixed signed-family norm. No L2-isometry hypothesis is introduced.

6. **Vertical geometric increment.** The independently defined native restriction degree and arithmetic log-Euler conversion are checked, with both supported H0 and H1. What remains is the same-I restriction-degree evaluation and the canonical correction from the existing S6 dual row for O_X and I_V. A native component may be singular; neither a smooth-genus substitution nor a line-duality call on i_*O_V is valid.

7. **Infinity on the same family.** Weighted Haar scaling, actual unit H0, generic genus, the unit exponent 1−g, and ordered-prime support Euler are checked. The signed arithmetic O(D) Euler-rank/norm attachment is still open. It must give `mult(v)*t*(degree(D)+1-g)` for metric scaling exp(−t), and derive degree(omega_rel)=2g−2 from the actual canonical identification and S6 ranks.

## Closed decomposition

`actualRR_hDecompose` decomposes the genuine codimension-one formal carrier into signed horizontal/vertical primes and real infinite-fibre contributions. Its source SHA256 is `5973d76d2589befa066395180a1d5844de86f5f57b76fab7db7f8948dcef3d05`. No decomposition hypothesis remains to be supplied.

## Verification boundaries

Missing compiled owners, import compatibility, timeouts, and proof-argument conversion failures are execution/elaboration boundaries, not missing mathematics. The historical complete `FaltingsRiemannRochBaseChange` source snapshot remains unrecovered, so dependent units are explicitly isolated. The already accepted S6 closure is not reopened.

The companion `RR_GAPS_NORMALIZED_FINAL.json` records exact module paths and full SHA256 identities for the checked producers, the current open applications, and the unchanged endpoint. It does not publish unfinished candidates or compiled artifacts. The publication anchor records the verified finished-source commit.
