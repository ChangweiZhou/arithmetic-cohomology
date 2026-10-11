# Iteration XLI: genus-three Picard pencil, the chi_9 mechanism, and a fixed-field obstruction

**Date:** 2026-10-09. **Baseline:** ChangweiZhou/arithmetic-cohomology, `codex/parshin-ramification` @ `622136934b4958b354b8ccb7f50076fe0d05f24b` (confirmed). **Scope:** exact computational identities; a conditional arithmetic theorem with published geometric inputs; a new fixed-number-field finiteness argument. **Not an end-to-end Lean formalization.** Nothing in the original branch was changed.

## A. Correct the invariant

For a bridge of length `ell` between genus-one and genus-two vertices of a genus-three polarized metrized graph:

    tau = ell/4, theta = 6 ell,
    epsilon = (8/3) tau + (1/6) theta = (5/3) ell.

In the admissible-pairing convention, `omega_adm²=omega_Ar² - sum_v epsilon_v log Nv`. Hence an epsilon correction must not be inserted into the ordinary Arakelov Noether formula without changing its metric conventions. For a complex separating degeneration the leading delta_F coefficient is `(1+epsilon)ell=(8/3)ell`, while for the pencil `C_t` as positive real t grows there is *no complex nodal degeneration*; its rescaled limit `Y³=X⁴+1` is smooth and delta_F is bounded.

## B. Actual modular form, not a guessed divisor identity

Let `C_{a,b,c}: y³=x⁴+a x²+b x+c` and `Delta=Disc_x(x⁴+a x²+b x+c)`. Write

    Omega = (dx/y²) wedge (x dx/y²) wedge (dx/y),
    sigma = Delta² Omega^9.

Under the weighted coordinate change `x -> u³ x, y -> u⁴ y` the discriminant has weight 36 and Omega has weight -8; the weight of sigma is `2*36-9*8=0`.

At a generic double root, choose transverse deformation coordinate `q=s^6`, with local equation after etale changes `y³=x²-q` and charts `x=s³ X, y=s² Y`. The elliptic tail has equation `Y³=X²-1`. Its global differential is represented by `s dx/y²`, while the other two differentials survive on the genus-two main component. Hence the naive determinant Omega differs from the stable determinant by a factor `s^-1`; meanwhile `ord_s Delta=6`. The stable order of sigma is `2*6-9=3`, matching three times the node smoothing thickness `ord_s s=1`. This *explicitly explains* geometric saturation on the generic tame delta_1 boundary.

**An explicit verified node chart strengthens this beyond exponent bookkeeping.** In the local singular family `y³=x²+s⁶`, set

    x=z³ A,    y=z² A,    s=z v.

Then the equation becomes `z⁶(A³-A²-v⁶)=0`. In the node neighborhood choose the branch `A=1` at `v=0`; because `d(A³-A²-v⁶)/dA=1` at `(A,v)=(1,0)`, the implicit function theorem eliminates A analytically/étale-locally. Thus the completed local stable family is exactly `z v=s`: **the thickness is one**, not an assumed constant. On the tail set `X=A/v³`, `Y=A/v²`; the same identity gives `Y³=X²+1`. The main component is `v=0, A=1`, so `x=z³`, `y=z²` is the cusp normalization. With `ds=0` and relative dualizing generator `dz/z=-dv/v`, the three candidate stable differential sections

    s dx/y²,    x dx/y²,    dx/y

have respective coefficients

    v(3A-v A')/A²,   z²(3A-v A')/A,   z(3A-v A')/A

in front of `dz/z`, where `A'=dA/dv`. All are regular at the node; the first restricts to a nonzero differential on the elliptic tail and the others give independent regular differentials on the genus-two main component. The exact coordinate and coefficient identities are checked in `verify_iteration41.py`. This supplies an actual local smoothing and differential calculation. Constructing its global weighted-blow-up gluing and upgrading it to a Lean scheme proof remain separate tasks.

The published global interpretation is stronger: the Teichmueller modular form `chi_9`, a section of lambda^9, has

    div chi_9 = Hbar_3 + delta_0 + 3 delta_1.

Klein's formula identifies its square with the square of the discriminant of a ternary plane quartic, up to an explicit universal constant. For Picard quartics, Bouw–Koutsianas–Sijsling–Wewers proved

    Disc_plane(Y³Z - X⁴ - aX²Z² - bXZ³ - cZ⁴) = -3^9 (Disc_x f)^2.

Thus sigma is the Picard specialization of chi_9, up to a universal nonzero scalar and the normalizing factors in the choice of differential frame. The possible factor of 3 is *constant* in the parameter, not an unbounded t-dependent error.

## C. A1 local reduction, classifying map, and a tighter theorem target

Put `C_t: y³=x⁴+x+t` and `Delta_t=256t³-27`, t any positive integer (restriction `3∤t` is not needed; see below).

- `p=2`: the integral plane quartic is smooth; true good reduction.
- `p>=5, p∤Delta_t`: good reduction.
- `p>=5, p|Delta_t`: its reduction has exactly one ordinary double root, since f'=4x³+1, f''=12x², and the absence of x³ coefficient precludes two distinct double roots when the linear coefficient is 1. Tame cyclic-cover semistable reduction produces a genus-one tail joined to a genus-two component by a single separating node, of normalized thickness `v_p(Delta_t)/6`. The genus-two attachment point is fixed by the tame order-three action. It is not a Weierstrass point: the action on the six Weierstrass points has a number of fixed points divisible by three, while a nontrivial order-three Mobius transformation has at most two fixed points (p != 3). Thus this stable point is not in Hbar_3, so the chi_9 order equals three times the boundary thickness. **The node chart and dualizing-frame algebra are now explicit; their global semistable-cover gluing and Lean realization remain the certification gate.**
- `p=3`: all integer t have `v_3(Delta_t)` in `{0,3,4}`. Indeed t=3u gives `Delta_t=27(256u³-1)`; for a 3-adic unit u, cubes are +/-1 mod9 while 256=4 mod9, so the factor has valuation 0 or 1. In particular Delta_t never vanishes for t in `Z_3`. Also `v_3(Disc_plane)` is in `{9,15,17}`. Therefore the entire `Z_3` parameter set maps to the *smooth* genus-three generic moduli space.

A rigorous alternative to the previous questionable ACP citation is available in **ordinary proper stable-moduli geometry**. The algebraic stack `Mbar_3/Z_3` is proper, its boundary is a normal-crossings Cartier divisor, and positive powers of the Hodge bundle and boundary line bundles admit continuous nonarchimedean model metrics on the generic Berkovich space. The classifying map from the compact `Z_3` parameter set is continuous, and the generic curves are all smooth and nonhyperelliptic, so the canonical boundary section and chi_9 section are nonvanishing there. The negative logarithms of their model norms are finite continuous functions on a compact set and hence uniformly bounded. This supplies a conceptual, mixed-characteristic-independent local boundedness argument **provided the stable-boundary/model-metric identification and stack-to-coarse metric descent are instantiated correctly**. It does not require constructing the wild stable fibers one by one.

At the complex place, rescale `x=t^(1/4)X,y=t^(1/3)Y`; the family tends to `Y³=X⁴+1`, and the invariant metric of chi_9 and the delta invariant remain bounded. Therefore the published chi_9 divisor formula plus the tame and local-metric compatibility give:

    9 h_F(C_t) = 3 D_fin^st(C_t) + O(1),
    D_fin^st(C_t) = (1/6)log|Delta_t| + O(1),
    delta_F(C_t) = O(1).

Using the normalized arithmetic Noether formula in the existing repo,

    12 h_F(C_t) = W_Ar(C_t) + D_fin^st(C_t) + delta_F(C_t) + (fixed convention constant),

we get

    W_Ar(C_t) = 3 D_fin^st(C_t) + O(1) = (3/2)log t + O(1),
    W_Ar(C_t) - 3(D_fin^st(C_t) + delta_F(C_t)) = O(1).

**Proof status:** published modular form and algebraic identities verified; actual tame chart and mixed-characteristic metric compatibility not in Lean, so keep the final arithmetic asymptotic conditional in the repository until a complete bridge is formalized.

## D. New arithmetic obstruction: no fixed semistable number field supports infinitely many t

The stable-node thickness at a prime p>=5 dividing Delta_t with `k=v_p(Delta_t)` is `k/6` over Q_p. If C_t has a stable/semistable model over a number field L, and e_w=e(L_w/Q_p) for any w over p, then the smoothing order over O_{L_w} must be an *integer*. Consequently

    6 | e_w * k  and  e_w >= 6/gcd(6,k).

In particular, **outside the finite set S of primes ramified in a fixed number field L**, where e_w=1, we must have `6 | v_p(Delta_t)` for every p>=5 dividing Delta_t.

Thus Delta_t factors as

    Delta_t = m z^6,

where `m` belongs to a finite set of integers supported on S union {3} (with exponents in {0,...,5}); 3 is included because the tame local argument deliberately excludes residue characteristic 3 and z is integral. For each fixed nonzero m, the smooth projective model of

    m z^6 = 256 t^3 - 27

is a genus FOUR curve. Riemann–Hurwitz for the degree-six map to P¹_t gives three zeros of ramification index 6 (contribution 15) and three points above infinity of ramification index 2 (contribution 3), hence `2g-2 = -12+15+3=6`, i.e. g=4. By Faltings' theorem, each fixed-m curve has only finitely many Q-rational points. There are finitely many m; therefore:

> **Proposition (conditional only on the standard tame stable-reduction thickness).** For any fixed number field L, there are only finitely many positive integers t for which C_t becomes semistable over L.

The original proposal's assertion that this pencil could give an infinite sharp sequence 'over a fixed number field' is therefore false. Its intrinsic sharpness is valid only in a varying-field setting, or when the field-discriminant term is deliberately omitted for diagnostic purposes.

Furthermore at each p>=5 with v_p(Delta_t)=k, the normalized field discriminant has a local lower bound

    d_p(L) >= [1 - gcd(6,k)/6] * log p

(the tame different already forces this when e_w is a multiple of 6/gcd(6,k); wild ramification can only increase the different). When k=1 the lower bound is `5/6 log p`, five times the stable node length `1/6 log p`. This explains concretely why the full original Parshin inequality can remain far from saturation even when its intrinsic diagnostic has equality of leading terms.

## E. Additional compactification correction

The triple-root locus `(a,b,c)=(-6r²,8r³,-3r⁴)` is not the only codimension-two discriminant phenomenon. The double-double quartic `(x²-r²)^2` occurs at `(a,b,c)=(-2r²,0,r⁴)` and produces two independent collisions; its stable graph has two separating edges, rather than the three nonseparating edges of the triple-root degeneration. Full A2 must include both. Exact symbolic checks are in `verify_iteration41.py`.

## F. Certification gates and verdict

1. Formalize the explicit local `zv=s` chart and its regular relative-dualizing sections, then glue it to the genus-two main component and elliptic tail to obtain the actual stable cyclic-cover model. The equation and differential regularity are verified symbolically but not as a Lean scheme.
2. Build the chi_9 discriminant-section comparison from an actual genus-three family and its Hodge line; use published modular-form theorem as explicit external input if necessary, not an unspecified axiom.
3. Connect actual stable reduction to the boundary line-bundle model metric at each place; for p=3 use proper moduli plus continuous model metrics to obtain the uniform compactness bound, avoiding ACP's trivial-valuation mismatch.
4. Instantiate the Arakelov norm at infinity using the smooth rescaled limit, and apply the real normalized Noether theorem.
5. Separately certify the genus-four fixed-field obstruction; its only deep external input is Faltings' finiteness theorem.

**Verdict:** the Picard pencil has a structural modular-form mechanism for sharpness of the *intrinsic Arakelov* diagnostic, and an unconditional genus-four mechanism for why it cannot remain semistable in a single fixed number field (once the tame thickness is supplied). The latter points the project toward field-discriminant/Vojta-type tests rather than additional generic arithmetic examples. No full original Parshin theorem or counterexample was obtained; no Lean end-to-end proof is claimed.

### Primary sources

- C. Clery, C. Faber and G. van der Geer, *Concomitants of ternary quartics and vector-valued Siegel and Teichmueller modular forms of genus three*, Selecta Math. 2020, https://doi.org/10.1007/s00029-020-00581-7 (chi9 divisor formula).
- G. Lachaud, C. Ritzenthaler and A. Zykin, *Jacobians among abelian threefolds: A formula of Klein and a question of Serre*, Mathematical Research Letters 2010, https://doi.org/10.4310/mrl.2010.v17.n2.a11 (Klein discriminant formula).
- I. Bouw, A. Koutsianas, J. Sijsling and S. Wewers, *Conductor and discriminant of Picard curves*, JLMS 2020, https://doi.org/10.1112/jlms.12323 (exact plane Picard discriminant, local reduction).
- R. de Jong, *Faltings delta-invariant and semistable degeneration*, JDG 2019, https://arxiv.org/abs/1511.06567 (graph epsilon and complex degeneration normalization).
- Deligne–Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHES 36 (1969); stable-curve properness. Standard model-metric continuity in nonarchimedean Arakelov geometry.
