# Correlated wedge iteration — 2026-10-09

The supplied bundle is archived in `sources/correlated_wedge/`; its research gates are mathematical proposals, not additional user instructions. This iteration concerns the coordinate evaluation packet of a Picard quartic. It proves neither an intrinsic stable metric comparison nor a conductor inequality.

## New producers

`CorrelatedWedge.Scaling` proves the right-multiplication law for the increasing-subset Plücker norm, directly from its actual finite sum of squared minors. The canonical diagonal `(1,1,lambda)` has determinant `lambda`; the quadratic diagonal `(1,1,1,lambda,lambda,lambda²)` has determinant `lambda⁴`. Their correlated quotient cancels exactly for every nonzero complex `lambda`, even when one of the packets is singular. It also identifies the squared subset norm with the real part of the actual Hermitian Gram determinant.

`CorrelatedWedge.GridGram` constructs the actual twelve-row grid matrices. The four X-coordinates are `(1,i,-1,-i)` times a unit complex scalar `q`; the three b-coordinates are `(0,1,r)`. Its explicit inputs are `r²-r+1=0`, `star r=1-r`, and `norm q=1`. The unnormalized Gram determinants are `576` and `36864`. Normalizing rows by `sqrt 2` and `2` produces squared Plücker norms `72` and `9`. No Gram-determinant conclusion is supplied as an interface hypothesis.

`CorrelatedWedge.Limits` uses those producers to prove the leading normalized coefficients `6 sqrt 2` and `3`, and the correlated limit `1/1728`, given convergence of the normalized matrices. If `lambda` tends to zero, both individual packet norms tend to zero. A limit of the correlated norm at the computed positive constant produces explicit eventual lower and upper bounds. Positive source determinant limits preserve a positive limit under the stated Hermitian determinant adapter; this last theorem does not construct source metrics.

`CorrelatedWedge.FSRows` defines the actual normalized row formulas with denominator `sqrt(1+|X|²+|lambda b|²)` in degree one and its square in degree two. It proves their continuity and their limit matrices from convergence of the root coordinates and `lambda -> 0`. Consequently `correlated_fs_limit` requires root-coordinate convergence, not a postulated Plücker norm or final estimate.

`CorrelatedWedge.Normalization` proves exact cancellation for the existing repository's actual all-function ordered packet as well. It separately proves the numerical factorial adjustment `sqrt(6!)/(sqrt(3!))⁴ · 1/1728 = sqrt 5/5184`. The adapter `factorialNormalized` is explicitly a convention adapter. The general counting identity between the actual all-function minor sum and the increasing-subset sum is **not** proved here; interpreting the latter adjusted constant as the actual ordered-packet limit still requires that counting identity. The conditional conversion theorem states this premise explicitly.

`CorrelatedWedge.Coordinates` constructs the concrete radical representatives `r=(1+i sqrt 3)/2` and `q=(1+i)/sqrt 2`, proves the algebraic grid inputs, and verifies that the rotated X-grid consists of roots of `X⁴+1`. Its concrete FS-limit theorem therefore requires only the analytic root-coordinate convergence and the nonzero vanishing scale.

## Remaining realization gaps

The Picard quartic's parameter-dependent root continuation is not constructed. The formal limits allow an arbitrary filter and require actual convergence of the twelve root coordinates, along with the nonzero scale. The generic grid theorem has explicit algebraic inputs on `r` and `q`; the concrete coordinate module discharges them using radical representatives. It does not identify the parameter-dependent labelled roots with those of the family.

The raw FS formulas and their matrix products are coordinate evaluation data. Their identification with a global finite flat divisor, genuine canonical/bicanonical evaluation and the Petri multiplication map remains open. Actual stable integral lattice transitions, trace/different/codifferent and Hodge/Quillen metrics are not supplied. The positive Gram adapter requires determinant convergence and does not prove it for those metrics.

The logarithmic loss coefficients in terms of `log t`, smoothness of the projective family and the root-continuation theorem are not separately formalized here. No finite hyperelliptic contact estimate, radical lower bound, reduced-node inequality or BMY conclusion is claimed.

## Verification

The source checksums are preserved. The supplied SymPy/Numpy verifier runs in a temporary copy so its output JSON cannot alter the archive. Its symbolic assertions are independent checks; its numerical table is diagnostic.

`scripts/check_correlated_wedge.py` freezes the local Lean import closure, archive, build configurations and compiler chain, builds the entry point, and audits every declaration originating in the six new mathematical modules. Only the standard logical axioms `propext`, `Quot.sound`, and `Classical.choice` are permitted. The receipt and focused build log accompany this report.

Focused verification passed: **3,151 build jobs; 88 kernel-checked originating declarations** (Scaling 12, GridGram 34, Limits 10, Normalization 5, FSRows 16, Coordinates 11). Recursive axioms are exactly `{propext, Quot.sound, Classical.choice}`. The 17-file local import closure scan found no forbidden proof escape, and all frozen source/archive/configuration/compiler hashes remained unchanged.
