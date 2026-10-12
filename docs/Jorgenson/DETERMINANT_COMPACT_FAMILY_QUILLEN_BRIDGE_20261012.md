# Jorgenson: spectral normalization, compact model and Quillen curvature

Date: 2026-10-12. Branch: `jorgenson/branch`.

This note tracks **actual mathematical equations** against genuine Lean proof
producers. Five narrow source candidates were added in this round, WITHOUT
Lean compilation and WITHOUT creating a branch:

* `ForwardSquareMellinDerivative.lean`: differentiates the actually
  constructed square theta/Mellin continuation at zero, reducing the operator
  constant to the actual finite part at one.
* `ForwardHyperellipticAffineJacobian.lean`: factors the discriminant-root
  obstruction and computes the exact local node smoothing equation.
* `ForwardHyperellipticInfinityChart.lean`: provides the x-infinity patch,
  overlap equation and nonvanishing vertical Jacobian at its two points.
* `ForwardSquareOperatorDirichletAgreement.lean`: joins the original square
  operator positive spectrum to its Mellin/Dirichlet series and identifies
  the regularized continuation on Re(s)>1. This source imports the narrow
  `ForwardHeatPositiveMellinDirichlet` producer, which was independently
  published on this branch while the current work was in progress.
* `ForwardThetaMetricCurvaturePolarization.lean`: gives the mixed finite
  difference of the theta metric's genuine log-Gaussian quadratic potential.
  This computes a curvature coefficient, not the Quillen family index form.

Their source-level proofs are **unverified**, not kernel-checked results.
They are not included in an aggregate import until a future authorized
proof check. The algebraic smoothing and infinity identities were checked
independently by symbolic expansion; the determinant constants by two
numerically independent formulas. Neither is a Lean compilation.

## 1. Original spectral object, with all scaling factors

For `tau=a+ib` with `b>0`, take the genuine geometric torus
`X_tau=C/(Z+tau Z)` with Euclidean metric `|dz|^2`, of area `b`.
The positive spectrum of the scalar negative Laplacian is

```
lambda_(m,n) = (4*pi^2/b^2) * |m*tau-n|^2,  (m,n) != (0,0).
```

The built complex-torus operator and Fourier-basis comparison are in
`ForwardFlatTorusComplexClosed` and `ForwardFlatTorusComplexSpectrum`.
A single zero eigenvalue is removed in the zeta sum.

Let
```
E_tau(s) = sum_(m,n)!=0 |m*tau-n|^(-2s).
Z_tau(s) = (b/(2*pi))^(2s) E_tau(s)            [Re(s)>1].
```

For the square torus `tau=i`, let
```
theta(t) = sum_(m,n) exp(-pi*t*(m^2+n^2)),
Lambda(s) = integral_0^infty (theta(t)-1)*t^(s-1) dt,
          = pi^(-s)*Gamma(s)*E_i(s)            [Re(s)>1].
```

The checked forward series provides the heat theta and its FE; the
completed Mellin construction is

```
Lambda(s) = F(s) - 1/s - 1/(1-s),
F(1-s)=F(s),   F entire.
Z_reg(s)=(4*pi)^(-s) *
         (s*F(s)-1-s/(1-s))/Gamma(s+1).
```

Note the factor `(4*pi)^(-s)`, **not** `(4*pi^2)^(-s)`.
The second `pi^(-s)` is already inside `Lambda(s)`:
`(4*pi)^(-s)Lambda(s)/Gamma(s) = (4*pi^2)^(-s)E_i(s)`.
This is the normalization of the actual eigenvalues.

Differentiating the removable expression at zero gives exactly

```
Z_reg(0) = -1,
Z_reg'(0) = F(0)-1+log(4*pi)+Gamma'(1)
          = [F(1)-1]+log(4*pi)-EulerGamma.
```

`ForwardSquareMellinDerivative.lean` supplies a source-level proof of
the first derivative formula and uses the checked functional equation
for `F(0)=F(1)`. This is a derivative of the constructed analytic
continuation, NOT YET the assertion that it equals the original
spectral Dirichlet series.

### The exact Kronecker/eta constant

The ordinary square Epstein series is

```
E_i(s) = 4*zeta_R(s)*beta(s),
beta(s) = 4^(-s) * [zeta_H(s,1/4)-zeta_H(s,3/4)].
```

The known actual special values (to be proved/connected in Lean) are

```
zeta_R(0)=-1/2,       zeta_R'(0)=-(1/2)*log(2*pi),
beta(0)=1/2,
beta'(0)=log Gamma(1/4)-log Gamma(3/4)-log 2.
```

Therefore

```
E_i(0)=-1,
E_i'(0)=-log(2*pi)-2*beta'(0),
Z_i'(0)=log(4*pi^2)+E_i'(0)
       =log(2*pi)-2*beta'(0)
       =-4*log|eta(i)|,
eta(i)=Gamma(1/4)/(2*pi^(3/4)),
det'(Delta_square)=exp(-Z_i'(0))=|eta(i)|^4.
```

A second, independent route is the classical first Kronecker limit
formula, for `G_tau(s)=b^s E_tau(s)`:

```
G_tau(s) = pi/(s-1) +
  2*pi*(EulerGamma-log 2-log(sqrt(b)*|eta(tau)|^2)) + O(s-1).
```

At `tau=i`, after dividing by `pi^s/Gamma(s)`, the **exact**
finite-part target becomes

```
F(1)-1 = EulerGamma - log(4*pi) - 4*log|eta(i)|.
```

This is the missing Kronecker **producer**; making it a field in a
record would not prove it. An explicit Dirichlet/Tonelli identification has since been added as
`ForwardHeatPositiveMellinDirichlet` (independent concurrent producer);
`ForwardSquareOperatorDirichletAgreement` specializes it to the *original*
square geometric spectrum and the constructed regularized function on
`Re(s)>1`. The latter new Lean source is uncompiled and has no
accepted audit; therefore this spectral identification is now a
**source-level candidate**, not yet a checked original-operator endpoint.

Numerical cross-check (not formal proof):

```
eta(i)             = 0.76822542232605665900...
Z_i'(0)            = 1.05468828099567193062...
det'(Delta_square) = 0.34830098242141921480...
F(1)-1             =-0.89912030107208600175...
```

For general `tau`, the same Kronecker formula predicts

```
det'(Delta_Euclidean) = b^2*|eta(tau)|^4,
det'(Delta_unit_area) = b*|eta(tau)|^4,
```

since the unit-area metric is `b^(-1)|dz|^2`, with Laplacian
`Delta_unit_area=b*Delta_Euclidean` and `Z(0)=-1`.
Do not conflate these metrics in Jorgenson's genus-one normalization.

## 2. An actual compact genus-two family: what is and is not attached

Use the *same* explicit family already on the branch:

```
C_t: y^2 = (x^2-t)(1-x^2)(4-x^2),  0< t < 1/16.
```

There is a standard double-cover compactification over `P^1`. Its
second affine chart near infinity is explicitly

```
u=1/x, w=y/x^3,
w^2 = (1-t*u^2)(u^2-1)(4*u^2-1).
```

At `u=0`, `w=+1,-1`; both are nonsingular because the w-derivative
is `2w!=0`. Away from infinity, the factorized affine Jacobian shows
the six finite branch points are simple when `t` avoids `0,1,4`.
These are concrete local equations for a smooth proper
hyperelliptic genus-two curve. The Lean files now contain the
overlap and local Jacobian algebra; **scheme gluing, properness and
the genus computation are still not formalized**.

At the central node `(x,y)=(0,0)`, the uncorrected tangent coordinates
`U=y-2x` and `V=y+2x` obey the exact on-curve identity

```
U*V = -4*t - 5*x^4 + x^6 + 5*t*x^2 - t*x^4.
```

This gives the **first smoothing coefficient -4**, NOT an equality
`q=t` with a Fay plumbing parameter. Analytic coordinate correction,
a transverse base coordinate, and the normalization of marked tangent
vectors are still necessary before asserting a normalized `q(t)`.
Even multiplying q by a nonzero constant affects finite periods and
their theta-characteristic normalization.

The central fibre normalizes to

```
E: v^2=(1-x^2)(4-x^2),  y=x*v,
P_+=(0,2),  P_-=(0,-2).
```

A true bridge into the checked theta theorem must now supply:

1. A proper analytic family with the above overlap atlas and a
   continuously marked integral symplectic basis of `H_1(C_t,Z)`.
2. Actual A-normalized holomorphic differentials and the period expansion
   in the **same** marking, with `Omega_22=(log q)/(2*pi*i)+c+o(1)`.
3. Explicit transport of the even theta characteristic, including the
   quadratic refinement/spin line and its possible theta-null vanishing.
4. An identified positive imaginary period block, so the checked Schur
   complement and finite Gaussian one-node estimate apply literally.

The bielliptic quotient period `tau_-(t)` is not literally
`2 Omega_22(t)`; the polarized isogeny and constant shift must be
carried through. Do not use the separating-node log-log law:
the log-log factor applies to a nonseparating degeneration with the
specified nonvanishing limiting theta value.

## 3. Curvature and canonical Quillen/Faltings comparison

On `Pic^(g-1)(X)` for a FIXED curve X and normalized period matrix
`Omega`, write `Y=Im Omega>0`, `z=x+iy`. The standard theta-squared
norm, in a holomorphic theta frame, is

```
||theta(z,Omega)||^2 =
 (det Y)^(1/2) * exp(-2*pi*y^T*Y^(-1)*y) * |theta(z,Omega)|^2.
```

Away from the theta zero locus its Chern form, with convention

```
c1(L,h) = -(i/(2*pi))*del dbar log(||frame||^2),
```

is `(i/2) sum_ij (Y^(-1))_ij dz_i ^ dbar(z_j)`,
the principal polarization. For genus one its integral over
the standard period cell equals one. The computation follows from
`del_i dbar_j(y^T Y^(-1)y)=(1/2)(Y^(-1))_ij`; the holomorphic theta
factor contributes zero locally. This supplies the exact candidate
curvature normalization for an original-object Quillen comparison,
not merely an abstract scalar relation.

The pending geometric theorems are:

* Identify the **actual determinant-of-cohomology line** (orientation
  `lambda=det H^0 tensor (det H^1)^(-1)`) with the theta line and prove
  equality of its Quillen Chern form with this theta polarization
  (family local-index/Quillen curvature, including zero modes).
* Construct Faltings' original line metric using the canonical
  Arakelov measure, the Green/residue insertion and Serre-dual frames;
  compare its Chern form on the same Picard torus.
* Use compactness of `Pic^(g-1)(X)` to deduce that the log metric ratio
  is constant *for fixed X* once curvature equality is established.
  Evaluate that constant in an actual common fibre/frame, including
  both `2*pi` factors, not through a free scalar record.
* Compare the global Deligne/Mumford map and its determinant/pairing
  orientations with the DRR convention. Only then promote the
  present `MetricRelations` and `QuillenFaltingsMetric` consumers.

The **log norm**, not squared norm, convention already used by
`DeligneConstantMetric_Lemma3` is

```
h_Q = h_L2 - (1/2)*log det'(Delta).
```

For the unit square torus this predicts the analytic torsion
contribution `-2*log|eta(i)|`. This sign is valid in that particular
determinant-line convention; one must explicitly track dualization,
the Dolbeault operator versus scalar Laplacian, and the canonical
zero-mode volume before identifying it with Jorgenson's `h_Q`.

## 4. Exact remaining critical path

Spectral:
`actual operator spectrum -> [source-level square Tonelli/Dirichlet bridge] ->
[square Z_reg=Z_spectral on Re(s)>1; uncompiled] -> Kronecker finite part ->
eta and Gamma constant -> original genus-one anchor`.

Geometry:
`affine/infinity equations -> proper compact family ->
symplectic marking and A-periods -> period/characteristic transport ->
checked one-node theta bound -> actual normalized degeneration`.

Curvature:
`canonical determinant/theta identification -> actual Quillen curvature ->
actual Faltings curvature -> constant log ratio ->
one-fibre residue/Serre normalization -> Theorem 7.4 / DRR map`.

No downstream endpoint in this note is labelled completed without its
original-object producer, and the square torus is not silently
substituted for an arbitrary elliptic curve.
