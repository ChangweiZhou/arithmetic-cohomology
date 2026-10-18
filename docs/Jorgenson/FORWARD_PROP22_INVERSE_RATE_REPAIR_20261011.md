# Jorgenson forward iteration 11: correct Proposition 2.2's inverse-polarization rate

**Source:** J. Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the constant in Deligne's arithmetic Riemann–Roch theorem*, May 30, 2019, printed page 12 (PDF physical page 12), Proposition 2.2 and Corollary 2.3. The printed formula was visually checked against the supplied PDF, not inferred from OCR alone.

**Branch:** `jorgenson/forward-deligne-20261011`, started from `dd80df1ce0048d91283e74a38d4b244915dcde44`. Keep reverse and main unchanged. This iteration is a genuine SOURCE CORRECTION and a constructive inverse-matrix proof, not another conditional restatement of Theorem 2.4.

## 1. Exact mistake in the paper

Section 1 defines the principal-polarization Hermitian matrix

    M_X = (Im Omega_X)^(-1).

Proposition 2.2 states the correct nonseparating period expansion

    Omega_tau = [[Omega_0,b],[b^T, log(tau)/(2*pi*i)+c]] + O(tau),

but its subsequent "Hence" asserts

    M_tau = diag(M_0,0) + O(|tau|).

**The quoted rate is false.** Its (new-cycle,new-cycle) entry decays as a **reciprocal logarithm**, not as the plumbing parameter. The formula must be weakened to

    M_tau = diag(M_0,0) + O(1/T),   T=-log |tau|^2 -> +infinity,

for a fixed nonseparating family with positive definite transverse period block. In general this rate is sharp (Theta(1/T)). One cannot deduce the claimed O(|tau|) from a period-matrix remainder O(tau): inversion is badly conditioned in the normal direction.

## 2. Derivation, first genus two and then arbitrary genus

For transverse imaginary entry `a>0`, cross entry `ad`, and Schur complement `kappa>0`, let

    Y=[[a,a*d],[a*d,a*d^2+kappa]].

Its determinant is `a*kappa`, and straightforward multiplication proves

    Y^(-1)=[[1/a+d^2/kappa,-d/kappa],[-d/kappa,1/kappa]].      (1)

Consequently its difference from `diag(1/a,0)` is

    [[d^2,-d],[-d,1]]/kappa,                                  (2)

and the bottom-right entry is **exactly `1/kappa`**. The positive lower bound is unavoidable, even if d=0.

For an arbitrary genus-g transverse block `A>0` and cross block b, put `d=A^(-1)b` and `kappa=t-b^T A^(-1)b`. The analogous exact block identity is

    Y^(-1)=[[A^(-1)+d*d^T/kappa,-d/kappa],[-d^T/kappa,1/kappa]].  (3)

When `Im Omega_tau = [[A_0,b_0],[b_0^T,T/(4*pi)+Im c]]+O(|tau|)`, the actual Schur complement is

    kappa_tau=T/(4*pi)+c_*+O(|tau|),
    c_*=Im c-b_0^T A_0^(-1)b_0.

Therefore

    (M_tau)_(normal,normal) = 4*pi/T - 16*pi^2*c_*/T^2
         +O(T^(-3))+O(|tau|/T^2),                              (4)

and **all** entries of `M_tau-diag(M_0,0)` are O(1/T), not O(|tau|).

To see the contradiction directly: `|tau|=exp(-T/2)`, and

    ((M_tau)_(normal,normal))/|tau| ~ (4*pi/T)*exp(T/2) -> +infinity.

For example, with the perfectly valid positive-imaginary block model `a=1`, `d=0`, `c_*=0`, the lower-right entry is `4*pi/T`, whose ratio to `|tau|` diverges. The same lower-right rate persists for any genuine family satisfying Proposition 2.2's period expansion.

## 3. The error persists under actual Fay O(tau) perturbations

Let the perturbed real-imaginary block be

    Y'= [[a+r,a*d+s],[a*d+s,a*d^2+kappa+t]],

and set `D=det(Y')`. The exact inverse bottom entry is

    (Y'^(-1))_22=(a+r)/D,

and the previously proved determinant identity gives

    D-a*kappa=a*t+(a*d^2+kappa)*r-2*a*d*s+r*t-s^2.

Thus

    (Y'^(-1))_22-1/kappa = [kappa*r-(D-a*kappa)]/(kappa*D).  (5)

No convergence result is assumed in (5). When `|r|<=delta<=a/2` and the explicit determinant-error budget `E` of ForwardFayDeterminant satisfies `2E<=a*kappa`, we have

    a/2<=a+r<=3a/2,    a*kappa/2<=D<=3a*kappa/2,

so the actual inverse satisfies the rigorous **two-sided** bound

    1/(3*kappa) <= (Y'^(-1))_22 <= 3/kappa.                 (6)

It remains on the reciprocal-logarithmic scale; an O(|tau|) error in the original *period* does not make the inverse correction exponentially small.

## 4. What survives downstream: Corollary 2.3 and theta normalization

The determinant identity, rather than the false rate claim, yields

    det M_tau = 1/(det A_tau * kappa_tau),
    log det M_tau = log det M_0 + log(4*pi/T) + o(1)
                  = log det M_0 + log(2*pi/T)+log 2+o(1).

This agrees with **Corollary 2.3** as printed. The leading theta-metric normalization from (1.2) also survives because it depends on `det(Im Omega_tau)=det A_tau*kappa_tau`, not on a fictitious exponential convergence of the inverse matrix. The source discrepancy **does not by itself disprove** Deligne's final constant formula or the remaining degeneration results.

The earlier forward proof modules use the explicit period matrices, Schur complements, and determinant bounds, so their analytic mathematical route is compatible with this correction. Any additional module invoking the literal `M_tau=diag(M_0,0)+O(|tau|)` MUST be repaired or rejected. The reverse dependency ledger should track `J2.2.inverseRate` as O(1/T) when the agents meet.

The separate earlier issue with Theorem 2.4's unrestricted assignment of a log-log term to separating nodes also remains; it is **not** resolved by this inverse-rate correction.

## 5. Formalization scope and verification

- New module `RequestProject/Jorgenson/ForwardPolarizationInverse.lean`: 10 elementary `sorry`-free **source-level theorem drafts**, defining all the real inverse coefficients, checking the four scalar product equations, the model and actual inverse's bottom-right entries, exact difference (5), and the perturbation enclosure (6).
- The source is not Lean-kernel certified. The authoring container has neither `lean` nor `lake`, and direct GitHub access cannot resolve the host. No GitHub Actions run and no compilation is claimed.
- Independent SymPy audit verified the two exact inverse identities, determinants, inverse difference, and Schur factorization; 912 deterministic numerical checks passed, including 300 generic model inverses, 300 perturbed inverses, 300 quantitative enclosures, six explicit `O(|tau|)` counterexamples, and six Corollary 2.3 consistency checks.
- For the forward proof, the next genuinely geometric task is constructing the original-period plumbing family, including Abelian differential periods, normalized cycles and the applicable theta characteristic. Do not substitute the abstract model for the actual family.
