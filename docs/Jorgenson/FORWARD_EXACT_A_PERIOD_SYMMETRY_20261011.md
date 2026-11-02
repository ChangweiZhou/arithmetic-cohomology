# Forward Jorgenson iteration 17b: exact central/surviving A-period relation

Base: Jorgenson forward 4ac111da9ed6e2db3c85b62c5be81fa6d6730786.
Family C_t: y²=(x²-t)(1-x²)(4-x²), for real 0<t<1/16.

## New analytic fact, not a hypothesized period-matrix identity

Previous work gave
 alpha(t)=4i I(t),
 beta(t)=-2i J(t), with
 I(t)=integral[0,pi/2] 1/sqrt((1-t sin²θ)(4-t sin²θ)) dθ,
 J(t)=integral[0,pi/2] 1/sqrt((1+3sin²θ)(1+3sin²θ-t)) dθ.

The identity I(t)=J(t) is EXACT, not only asymptotic.
First substitute u=tan θ in both:
 I(t)=integral[0,infty] du /
       sqrt((1+(1-t)u²)(4+(4-t)u²)),
 J(t)=integral[0,infty] dv /
       sqrt((1+4v²)(1-t+(4-t)v²)).
Use u=1/(sqrt(4-t)*v), reversing limits.
The exact rational radicand equation is
 [1+(1-t)/((4-t)v²)] [4+1/v²] (4-t) v⁴
    = [1+4v²] [1-t+(4-t)v²].
The Jacobian |du/dv|=1/(sqrt(4-t)v²) cancels the
sqrt radicand factor. Thus I=J, proving

  alpha(t)=-2 beta(t) identically for every 0<t<1/16.

Consequently the globally A-normalized differential is

  eta_van(t) = omega0/alpha(t) + omega1/[2gamma(t)],
  eta_ell(t) = omega1/gamma(t),

and the half-period coefficient is EXACT. This is a genuine
period relation for the explicit family, not an artificial matrix
constraint. It is an important ingredient for the eventual integral
homology / polarization comparison, though it alone does NOT prove
the B-period relation c=-B/2 or the theta characteristic.

## Formalization and verification

ForwardHyperellipticAReciprocal.lean proves the precise rational
identity, positive radicands, and normalized coefficient algebra.
The improper-integral substitution I=J and the geometric mapping
of paths to compact Riemann-surface cycles are proved mathematically
above but are NOT yet encoded as a Lean integral theorem.

Numerical/symbolic checks: 420 independent tests (240 pointwise,
90 pairs of complete integrals, 90 normalized coefficient relations)
passed. The existing Humbert theta audit passed 1,360 checks.
No Lean compiler or GitHub Actions was used; new source proofs
are drafts, not kernel-certified.

The named reverse Jorgenson branch remains at bfffb766 and does
not have a published Theorem 2.4 interface. The branches have NOT met.

NEXT: prove integral homology action of x->-x on dual B cycles and
the consequent c=-B/2 (possibly up to half-integer shift).
Then finish the actual infinite tsum reindexing and compare the
correct zero-characteristic theta norm to the normalization.
