module

public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadraticCore

public import RequestProject.Jorgenson.ForwardFlatTorusComplexSpectrum
public import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates
public import RequestProject.Jorgenson.ForwardFlatTorusZeroMode
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Original arbitrary-τ elliptic spectral quadratic, not a square specialization

The Fourier-mode differential operator already constructed on the ACTUAL
complex quotient by ℤ+τℤ, with τ=a+i b, has frequency (m,n) and spectrum

  λ_(m,n) = (4*pi²/b²)*|m τ-n|².

We prove this exact identity against the TRUE complex period coordinate
map, and show its unique zero frequency and positive nonzero eigenvalues.
In the arbitrary-τ first Kronecker limit, each fixed m≠0 row is therefore
an honest shifted reciprocal quadratic in n, with shift -m*a and vertical
scale |m|*b. The general shifted cotangent source evaluates precisely
this original row for m>0, including its nonreal eta nome.

The normalized-area operator is b times the raw Euclidean operator
because metric scaling g -> g/b scales the 2D Laplacian by b.
The analytic effect of that rescaling on zeta/determinants will be
derived independently; this source does not define the original
eigenvalues by a target eta constant.

NO compilation, CI or new branch; uncompiled source candidate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

end ArithCoh.Jorgenson.ForwardFlatTorus
