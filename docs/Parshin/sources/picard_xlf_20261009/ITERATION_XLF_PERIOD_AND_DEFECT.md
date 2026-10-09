# Picard XL-F — Exact archimedean periods and a normalized defect variation theorem

**9 October 2026.** Independent research iteration. Repository baseline: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` commit `49ddb8ea0f3d1ab8891d209df5e49409288f855d` (XLE). Inputs reviewed: `ricci_flow_arakelov_torsion(1).tex` (Ricci-flow companion, August 2026) and `analytic_torsion_arakelov_twisted_2026_second_audit(1).tex` (the later analytic-torsion audit). This report is a mathematical calculation and reproducible exact/numerical check **not** a Lean proof of stable model geometry or Arakelov comparison. No repository files were modified.

## A. Audit boundary inherited from XLE

Codex's XLE focused Lean build is recorded as passed: 46 declarations in five producer modules, 3122 jobs. The checked output consists of the wild coordinate identity, characteristic-three projective polynomial and partial derivatives, three cubic unit classes, candidate coordinate equivalence, and the frame determinant `lambda^16=9`. Its audit explicitly does **not** construct the valuation ring of the degree-24 field, smooth projective model, geometric Hodge lattice, or stable-discriminant-zero theorem. The latter assertions are *paper-level geometric inputs* to the arithmetic conclusions below.

All notation below uses the classical arithmetic Noether convention

    12 h_F(C) = W_Ar(C) + D_st(C) + delta_F(C) - 12 log(2 pi),

and the Faltings norm of a holomorphic determinant of differentials induced by `(i/2)∫ omega ∧ conjugate(omega)` (consistent with Faltings original convention). Other metric conventions can alter an additive constant but not the variation theorem.

## B. Smooth limiting family

For positive integers `t` with `3 ∤ t`, put

    C_t: y^3 = x^4 + x + t,     Delta_t = 256 t^3 - 27.

Over the real numbers let

    x=t^(1/4)X,  y=t^(1/3)Y,  epsilon=t^(-3/4).

Then

    C_epsilon: Y^3 = X^4 + 1 + epsilon X,
    Disc_X = 256 - 27 epsilon^4.

The limit `C_0: Y^3=X^4+1` is smooth of genus 3. For all sufficiently small complex epsilon, these give a smooth proper holomorphic genus-three family. We write

    alpha_1=dX/Y^2,   alpha_2=X dX/Y^2,  alpha_3=dX/Y.

These are a holomorphic frame of its Hodge bundle.

## C. Unconditional theorem: exact limiting Hodge Gram matrix

Let `G_0=( (i/2) ∫_{C_0} alpha_j ∧ conjugate(alpha_k) )_{j,k}`. The actions

    (X,Y) -> (i X,Y),  (X,Y) -> (X,zeta_3 Y)

have distinct joint characters on the three differentials. Hence `G_0` is diagonal.

The diagonal norms are integrals

    I_{k,j} = (i/2) ∫_{C_0} (X^k dX/Y^j) ∧ conjugate(X^k dX/Y^j)
            = 3 ∫_{C} |z|^(2k) |z^4+1|^(-2j/3) d^2z,

for `(k,j)=(0,2),(1,2),(0,1)`. Under `w=z^4`, the four-to-one Jacobian gives

    I_{k,j} = (3/4) ∫_C |w|^(2a-2) |1+w|^(2b-2) d^2w,
    a=(k+1)/4, b=1-j/3, c=1-a-b=j/3-a.

In all three cases `a,b,c>0`. The exact complex beta integral is

    ∫_C |w|^(2a-2)|1-w|^(2b-2) d^2w
      = pi Gamma(a)Gamma(b)Gamma(c)
          / (Gamma(1-a)Gamma(1-b)Gamma(1-c)).

### Self-contained proof of the beta integral

Use the Laplace representations

    |w|^(2a-2) = [Gamma(1-a)]^(-1) ∫_{r>0} r^(-a) exp(-r |w|²) dr,
    |1-w|^(2b-2) = [Gamma(1-b)]^(-1) ∫_{s>0} s^(-b) exp(-s |1-w|²) ds.

Completing the square in `w`, the Gaussian integral is

    ∫_C exp[-r|w|²-s|1-w|²]d²w
      = pi/(r+s) exp[-rs/(r+s)].

Put `r=uv`, `s=u(1-v)` with `u>0, 0<v<1`. The resulting `u`-integral is `Gamma(c) [v(1-v)]^{-c}` and the `v`-integral is `B(a,b)=Gamma(a)Gamma(b)/Gamma(a+b)`, where `a+b=1-c`. This yields the identity. All exchanges are justified by positivity/Tonelli for `a,b,c>0`.

The three exact entries are

    I_02 = (3pi/4) Gamma(1/4)Gamma(1/3)Gamma(5/12)
                     /[Gamma(3/4)Gamma(2/3)Gamma(7/12)],
    I_12 = (3pi/4) Gamma(1/3)Gamma(1/6)
                     /[Gamma(2/3)Gamma(5/6)],
    I_01 = (3pi/4) Gamma(1/4)Gamma(2/3)Gamma(1/12)
                     /[Gamma(3/4)Gamma(1/3)Gamma(11/12)].

Their product is

    P_0 := det G_0
      = (3pi/4)^3 [Gamma(1/4)/Gamma(3/4)]² [Gamma(1/3)/Gamma(2/3)]
        * Gamma(1/12)Gamma(1/6)Gamma(5/12)
           /[Gamma(7/12)Gamma(5/6)Gamma(11/12)].

Numerically `P_0 = 16937.3420670067876942991169379...`, `log P_0=9.737276053121419867...`.

This is an unconditional exact calculation for the smooth complex limit. The script independently checks it through a polar-angle Gauss-hypergeometric integral (not the same Gaussian proof).

## D. Conditional arithmetic defect identity with NO unspecified O(1)

**Geometric hypotheses (do not conflate with currently checked Lean algebra):**

1. At each `p>=5`, the actual proper stable model has one separating node for each discriminant prime with normalized thickness `v_p(Delta_t)/6`, and the stable Hodge frame has determinant `s` relative to the naive frame with `s^6` equal to the colliding-root displacement unit times `Delta_t`.
2. At `p=2`, good reduction and integral naive Hodge frame.
3. At `p=3` for `3 ∤ t`, the projective wild coordinate change over a valued degree-24 local extension induces an actual smooth proper integral model, and the naive Hodge frame has determinant `9` relative to the good-reduction frame. Thus the normalized Hodge-degree correction is `+2 log 3`, and the stable boundary is zero.
4. The chosen Faltings Hodge metric and arithmetic Noether normalization are mutually consistent. The ordinary Arakelov self-intersection `W_Ar`, NOT Zhang's admissible version, is used.

Then the actual stable finite boundary is

    D_st(C_t) = (1/6) log(Delta_t).

Writing `G(epsilon)` for the Hodge Gram matrix of the displayed complex frame and `P(epsilon)=det G(epsilon)`, the exact stable Faltings-height identity is

    h_F(C_t)
      = (2/3)log t - (1/6)log Delta_t + 2 log 3 - (1/2)log P(epsilon).

Explanation: the original determinant of differentials is `t^(-2/3)` times the rescaled determinant; the tame finite Hodge adjustment is `-(1/6)log Delta_t`; the wild 3-adic adjustment is `+2log3`.

Define the *ordinary-Arakelov* coefficient-three defect

    B(t)= W_Ar(C_t)-3[D_st(C_t)+delta_F(C_t)].

Arithmetic Noether and the preceding exact height give

    B(t)
      = 24 log3 +12 log(2pi)
        -(8/3)log(256-27 epsilon^4)
        -6 log P(epsilon) -4 delta_F(C_epsilon).

**No residual unaccounted O(1) term remains** once the stated Hodge and Noether comparisons are proved. In particular, the subtraction

    B(t)-B_infinity
       = -(8/3)log(1-27 epsilon^4/256)
         -6 log[P(epsilon)/P_0]
         -4[delta_F(C_epsilon)-delta_F(C_0)]

is independent of any additive Faltings-height or Arakelov-metric normalization convention consistent between the two sides.

The limiting constant is

    B_infinity = 24log3 +12log(2pi) -(8/3)log256
                 -6log P_0 -4delta_F(C_0)
               = -24.78957644572724074226029726... -4delta_F(C_0).

**Important:** The number `-24.789576...` is only the fully determined *non-delta* part. `delta_F(C_0)` has NOT been numerically calculated and should not be conflated with an additive genus-only bound.

## E. Stronger convergence rate by an order-four automorphism

The substitution `X -> iX` identifies `C_epsilon` with `C_{i epsilon}`. Its action on the ordered canonical differential frame has determinant `i*(-1)*i=1`, so `P(i epsilon)=P(epsilon)`. Since `delta_F` is an isomorphism invariant, `delta_F(C_{i epsilon})=delta_F(C_epsilon)`.

Both functions are smooth in a neighborhood of `epsilon=0` because the family is smooth proper and its Hodge/Arakelov determinant data vary smoothly. In particular, the restriction to real epsilon is an even `C^2` function (already from `X-> -X`). Its first derivative at zero vanishes. Taylor's theorem therefore yields

    log[P(epsilon)/P_0]=O(|epsilon|²),
    delta_F(C_epsilon)-delta_F(C_0)=O(|epsilon|²).

The explicit discriminant term is `O(|epsilon|^4)`. Consequently,

    B(t) = B_infinity + O(t^(-3/2))

subject to Section D's arithmetic geometric hypotheses. This rate is stronger than the preceding conclusion that the defect merely converges, and stronger than the naive `O(t^(-3/4))` continuity estimate.

The pointwise rate is an existence theorem with an unspecified finite Taylor bound; it does not give an explicit numeric constant without spectral-variation data.

## F. Role of the two user-provided analytic-torsion papers

The **second audit**, rather than the older Ricci-flow companion's inherited constants, fixes Wentworth's normalization:

    delta_F(C) = c_g - 6 log Z_Ar(C),
    Z_Ar(C) = det' Delta_Ar(C)/Area_Ar(C),
    c_1 = -8 log(2pi),
    c_0 = -24 zeta'(-1)+1-6log(2pi)-2log2,
    c_g=(1-g)c_0+g c_1.

At genus 3, this converts the defect variation to

    B(t)-B_infinity
      = -(8/3)log(1-27epsilon^4/256)
        -6 log[P(epsilon)/P_0]
        +24 log[Z_Ar(C_epsilon)/Z_Ar(C_0)].

And, in this specific genus-normalization,

    B_infinity = 92.09902744344879592704821826...
                 + 24 log Z_Ar(C_0).

That is the exact **one-curve spectral bottleneck**. To evaluate `B_infinity` numerically, it suffices to compute one normalized zeta determinant on the fixed smooth CM-type genus-three surface `C_0`. The accompanying Ricci-flow note proves a one-sided energy inequality and identifies its Jensen-gap loss; it does **not** calculate this determinant. Applying the genus-only Wilms/JK bounds gives only a bound, not the exact constant. The separating-degeneration no-go mechanism studied in the papers is irrelevant to this particular *smooth* archimedean limiting family.

## G. Certification gates and interpretation

- **Unconditional, independently checked:** exact beta/Gamma Hodge determinant for `C_0`; discriminant identity `256-27eps^4`; character-based Gram orthogonality; frame scaling exponent `-2/3`; formal algebra of the BMY defect; isomorphism `epsilon ~ -epsilon` and cancellation of first variation (given standard smooth family spectral regularity).
- **External standard analytic geometry:** smooth variation of Hodge metrics and Faltings delta/Quillen determinants in a smooth family; Wentworth bosonization identity and Noether in the stated convention.
- **Unproved geometric inputs specific to this repository:** actual global tame stable family/Hodge lattice; actual wild good integral model/Hodge basis; integration into arithmetic Noether. Codex's XLE audit does not yet discharge these.
- **Remaining spectral numerical task:** `log Z_Ar(C_0)`. This is a fixed one-curve spectral computation, not another height asymptotic.

The next efficient producer is an end-to-end actual Hodge-lattice comparison (tame and wild) feeding one Noether theorem. A second, independent numerical project may approximate the normalized spectral determinant on `C_0` using a rigorously controlled finite-element or heat-kernel method, but it should **not** be mistaken for an arithmetic model certificate.


## H. Explicit canonical measure of the limiting curve

The gamma computation gives more than a determinant. Since the three differentials are orthogonal and their squared norms `I_02`, `I_12`, `I_01` are explicit, the canonical probability form on `C_0` has the following **explicit local density**. Writing `f(z)=z^4+1`, `d²z=(i/2)dz∧d\bar z`, and reading the formula on each of the three sheets,

    mu_can|_{C_0} = (1/3)*[ (I_02^(-1)+|z|² I_12^(-1)) |f(z)|^(-4/3)
                              +I_01^(-1)|f(z)|^(-2/3) ] d²z.

Although this density appears singular at branch roots when projected to the `z`-plane, its pullback is smooth on the curve. Its integral over all three sheets is exactly one. This makes the remaining *one-curve* spectral computation unusually concrete: the input canonical metric and its normalization are available in closed form.

The Arakelov **surface** metric is not identical to this canonical probability measure; it is defined through the Green function. Consequently this formula alone does not evaluate `Z_Ar(C_0)`, but supplies explicit source data for a Green-function/Polyakov or Quillen computation.

### References and provenance

- G. Faltings, original Faltings Hodge norm: `(i/2)^g` wedge-integral convention; compare Xinyi Yuan's 2026 survey https://doi.org/10.1137/25M1804091.
- R. Wentworth, *Addendum to Gluing Formulas for Determinants of Dolbeault Laplacians*: https://math.umd.edu/~raw/papers/CAG-Addendum.pdf.
- Jorgenson--Kramer, *Bounds on Faltings's delta function through covers*, Ann. of Math. 2009: https://annals.math.princeton.edu/2009/170-1/p01.
- User-uploaded `analytic_torsion_arakelov_twisted_2026_second_audit(1).tex`, equations for `delta_F=c_g-6D_Ar` and precise bosonization constants.
- User-uploaded `ricci_flow_arakelov_torsion(1).tex`, Liouville/flow energy and Jensen-gap wall.
- GitHub commit `49ddb8ea0f3d1ab8891d209df5e49409288f855d`, with its explicit nonclaims in `docs/Parshin/PICARD_XLE_2026-10-09.txt`.
