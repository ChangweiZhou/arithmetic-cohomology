# Jorgenson forward iteration 12: actual plumbing collar, residues and local periods

Date: 2026-10-11. Source: Jorgenson, May 30 2019, Section 2, plumbing equation (2.2), identifications (2.3), and the logarithmic entry of Proposition 2.2. This is **forward construction**, not a conditional assertion of Theorem 2.4. Base: `jorgenson/forward-deligne-20261011@8dcfd8f`.

## 1. Exact geometry on the local smoothing

On the smooth local fibre `C_tau = {(z,w): z*w=tau}` with `tau != 0`, its two coordinate charts are related by `w=tau/z`. The inverse change is `z=tau/w`, and differentiation gives

    (dw/dz) / w = (-tau/z^2)/(tau/z) = -1/z.

Therefore the meromorphic logarithmic differential transforms by

    dw/w = - dz/z,

and `c dz/z` on the z-branch matches `-c dw/w` on the w-branch. The opposite residues are **forced algebraically** by the plumbing transition; they are not independent assumptions about a normalized differential.

The new Lean draft `ForwardPlumbingCollar.lean` defines the literal plumbing coordinate change, verifies its involution, differentiates it and proves the log-form transformation. This uses no abstract plumbing-family record, period matrix, or theta limit.

## 2. Actual exponential path and its logarithmic integral

For arbitrary `L0,L1 in C`, define a path, parameterized by real `t in [0,1]`,

    gamma(t) = exp(L0 + t*(L1-L0)).

It is nonzero, has derivative `gamma'(t)=(L1-L0)*gamma(t)`, and has exactly constant logarithmic pullback

    gamma'(t)/gamma(t) = L1-L0.

By the real interval integral of this genuine complex-valued function,

    integral_[0,1] gamma'(t)/gamma(t) dt = L1-L0.       (I)

The module `ForwardCollarLogPeriod.lean` drafts `HasDerivAt`, the logarithmic derivative, and the interval integral by reusing the pinned Mathlib complex exponential derivative and real interval integral; it does not assume (I) as a new axiom.

For `eps>0`, the exponential path with `L0=log eps` and `L1=L0+2*pi*i` is a closed positive loop on the annular collar. Its log-form period is exactly `2*pi*i`, so the coefficient of `dz/z` in an A-normalized differential must be precisely `1/(2*pi*i)`.

## 3. Crossing the annulus and the universal log(tau) term

Fix `0<|tau|<eps^2` and choose a branch of `Log tau` on the slit punctured disc. Take

    L0=log eps,
    L1=Log tau - log eps,
    gamma_tau(t)=exp(L0+t*(L1-L0)).

This is a genuine path on the smooth `z*w=tau` fibre, starting at `z=eps` and ending at `z=tau/eps`. Its radius interpolates geometrically between `eps` and `|tau|/eps`, so the entire path lies in the plumbing collar `|tau|/eps <= |z| <= eps`.

Equation (I) then reads

    integral_gamma_tau (dz/z) = Log tau - 2 log eps,       (B)

and for the A-normalized residue

    integral_gamma_tau [dz/(2*pi*i*z)]
      = (Log tau)/(2*pi*i) - (log eps)/(pi*i).            (B-normalized)

This is the **actual local producer** for the singular `(Log tau)/(2*pi*i)` term in Jorgenson Proposition 2.2. Branch monodromy `Log tau -> Log tau + 2*pi*i` changes its normalized value by `+1`, which is the expected integral symplectic change of the dual B-cycle, not an ill-defined matrix coefficient.

The source drafts include loop closure, A normalization, crossing endpoints and crossing-period integral. They do **not** claim the global normalized holomorphic differential or its full period matrix is constructed.

## 4. Regular Laurent terms have NO logarithmic singularity

Let `omega = [c/z + sum_(k=0)^N a_k z^k] dz` for finite N, with the coefficients regarded as fixed along the collar path. The exact one-variable primitive gives

    integral_gamma_tau omega
      = c*(Log tau - 2 log eps)
        + sum_(k=0)^N a_k*((tau/eps)^(k+1) - eps^(k+1))/(k+1).    (Laurent)

Each regular term has a finite limit as `tau->0` and its integral over the closed A-loop vanishes. Thus, **only the simple-pole coefficient can produce the divergent logarithm**. In particular, the A-period normalization forces `c=1/(2*pi*i)` exactly, not merely up to `O(tau)`; otherwise a spurious `tau*Log tau` error would appear.

The new module `ForwardCollarRegular.lean` drafts a genuine real-interval proof of the primitive for each integer exponent k>=0 using Mathlib's `HasDerivAt.pow` and `intervalIntegral.integral_eq_sub_of_hasDerivAt`. It also drafts the closed-loop vanishing and the exact longitudinal endpoint formula. Summing the finite family is a formalization convenience, not yet an additional Lean theorem.

When the coefficients `a_k(tau)` are holomorphic in tau and the expansion converges uniformly in an appropriate common disc, the regular term contributes an analytic part in tau, subject to the uniformity at the end-points. Proving this for the **globally A-normalized differential** remains a genuinely geometric problem.

## 5. Where the forward/reverse sweeps meet and what remains

This iteration proves the *local logarithmic mechanism*, previously missing upstream of the period-matrix model. It does not bootstrap arbitrary global holomorphic differentials, choose a global symplectic homology basis or solve the matching problem at the node.

The critical next geometric input is to construct (or link existing project infrastructure for) the normalized differential `omega_{g+1,tau}` on the globally plumbed surface such that its collar Laurent expansion has residue `1/(2*pi*i)` and a regular remainder with controlled tau dependence. Global integration along the B-cycle then produces the finite constant c and the O(tau) remainder in the period entry, with the previously corrected inverse-polarization convergence rate **O(1/(-log|tau|^2))**, not the false O(|tau|) in the paper.

Once that geometric input is established, the existing theta and metric transfer results on the forward branch become usable by the reverse branch's J2.4 input. Do not copy the spectral, Mellin, spin or Quillen machinery from the reverse branch.

## 6. Reproducibility and source status

- The analytic formulas are exact and justified by complex differentiation and the fundamental theorem of calculus; no theorem in this report is established only by numerical tests.
- The independent mpmath audit in `scripts/jorgenson_forward_collar_period_audit.py` passed **870 deterministic checks**: involutive charts (180), logarithmic transition (180), longitudinal integral (50), normalized A-period (50), regular monomial primitive (50), annulus containment (180), and integral monodromy (180).
- Three `sorry`/`admit`/new-axiom-free Lean source modules are prepared. The runtime lacks `lean`, `lake`, and the complete pinned Mathlib checkout. **No Lean kernel compilation was performed.** The new modules must be checked and repaired before claiming formal certification.
- No Github Actions were run. Main and the reverse Jorgenson branch remain unchanged.
