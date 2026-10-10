# Wentworth Lemma 3.3: finite mixed-mode Green-energy development

Date: 2026-10-10. Based on \`main\` commit \`211638e1f415d2aa88d2de7e5503efdc1db787d6\`.

Primary source: Richard A. Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces. I* (2008), Lemma 3.3 on pp. 343–344. The paper constructs the harmonic extension \(E_{R(\varepsilon)}\) from the boundary of the punctured compact Riemann surface at radius 1 to the boundary at radius \(\varepsilon\), and obtains \(\|E_{R(\varepsilon)}f\|_{L^2(S^1)}\geq\|f\|_{L^2(S^1)}\) by differentiating the boundary squared norm and using Green's energy formula on the exterior domain.

## What was already done

- WentworthFourierJump.lean: scalar elimination of the two Fourier boundary equations.
- WentworthFourierTraceBound.lean: two-sided universal annular Fourier diagonal \(\ell^1\) correction, bound \(4r/(1-r)^3\).
- WentworthFourierTransferTraceBound.lean: Fourier factor \(V(U^-_\varepsilon)^{-1}\) \(\ell^1\) bound \(4\varepsilon/(1-\varepsilon)^3\).
- The constructed spectral zeta and determinant from the unrelated degree-zero Dolbeault stream remain untouched. Ongoing draft degree-one / Quillen bridge work is not reproduced.

## New mathematics

The files in this branch develop finite *Galerkin* versions of the actual Green mechanism, allowing a non-diagonal exterior boundary map \(P\).

1. **FiniteEnergy.lean:** For each Fourier mode \(i\), under explicit equations \(u_i'=v_i\) and \(v_i'=\omega_i^2u_i\), the flux
\[
\Phi(t)=\sum_i u_i(t)v_i(t)
\]
obeys \(\Phi'(t)=\sum_i(v_i(t)^2+\omega_i^2u_i(t)^2)\geq0\). If \(\Phi(0)\geq0\), the boundary energy \(\sum_i u_i(t)^2\) is nondecreasing on \(t\geq0\). This is a proved consequence of the ODE and the positivity of the initial exterior boundary pairing, *not an assumed coercivity conclusion*.

2. **FiniteGalerkin.lean:** For any finite frequency set with all \(\omega_i\ne0\), construct the explicit solution
\[
u_i(t)=\cosh(\omega_it)\,f_i+\frac{\sinh(\omega_it)}{\omega_i}(P f)_i,\qquad
u_i'(t)=\omega_i\sinh(\omega_it)\,f_i+\cosh(\omega_it)(P f)_i.
\]
Both differential equations and the boundary initial conditions are proved from the actual functions. Assuming only the Green-positive boundary quadratic form \(\sum_i f_i(Pf)_i\geq0\), show \(\sum_i u_i(t)^2\geq\sum_i f_i^2\). The map \(P\) need not be Fourier diagonal, so this is not merely independent one-mode positivity.

3. **GalerkinInverse.lean:** If \(P\) is linear, construct \(E_t\) as a linear endomorphism of the finite Fourier coefficient space. Energy coercivity yields injectivity; finite-dimensionality yields an actual linear inverse; its squared Euclidean norm is at most that of its input.

**Verified:** [focused Actions run 38071400185](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38071400185) passed on the final proof-source commit `06677fd432ab9580e1527f5f0650b52da0028967`: 3,108 Lake build jobs, 14 listed `#print axioms` endpoints, each using only `propext`, `Classical.choice`, and `Quot.sound`. Both actual cosh/sinh derivative modules and finite linear inverse compile. This is not a full repository build or external comparator. Initial CI iterations exposed binding, conversion, and pinned-Mathlib API problems, all corrected without changing the theorem hypotheses.

## Remaining necessary mathematical producers

This does **not** create the geometric extension \(E_{R(\varepsilon)}:L^2(S^1)\to L^2(S^1)\). In particular, it does not prove:
- the existence/regularity of a harmonic function on the punctured compact surface with arbitrary \(L^2\) boundary values;
- the continuity of the radial traces and \(L^2\) convergence of the Galerkin models, or uniform control of the derivatives;
- the exterior Green positivity formula for the **actual** Dirichlet-to-Neumann operator, including zero-mode treatment and sign/orientation of normal derivatives;
- surjectivity of the geometric \(E_R(\varepsilon)\) (a norm-expanding map has a bounded inverse *on its range*; global surjectivity must be shown);
- the infinite-dimensional \(\ell^1\) trace-ideal multiplication and determinant convergence needed for Wentworth Proposition 3.5 and Corollary 3.6.

None is silently packaged as \`GreenPositive\` or inferred from a finite-mode calculation.
