# Direct Deligne-section criterion for the Picard thickness inequality

Research note, 2026-10-09. Source base \`codex/parshin-ramification@76adc3652a3bdab14918192f2211e3fac5b4cd01\`.

**No Robin de Jong genus-three theorem or special modular-form result is used.** This is a precise conditional global geometric construction, not an end-to-end Lean proof.

## Geometry and determinant lines

Take the Picard pencil \(C_t:y^3=x^4+x+t\), \(t\ge1\), \(3\nmid t\), with \(\Delta_t=256t^3-27\). Fix a semistable model \(f:X\to S=\operatorname{Spec}\mathcal O_L\), its Gorenstein dualizing line \(\omega\), the Hodge bundle \(E=f_*\omega\) (rank 3), and \(F=f_*\omega^2\) (rank 6). Assume actual cohomology/base change and relative Serre duality. Denote \(\lambda=\det E\), \(K=\langle\omega,\omega\rangle\).

The general Deligne determinant-of-cohomology pairing, \(\langle M,N\rangle=\lambda(MN)\lambda(M)^{-1}\lambda(N)^{-1}\lambda(\mathcal O_X)\), with relative Serre duality \(\lambda(\mathcal O_X)\simeq\lambda(\omega)\), yields the integral line equivalence \(K\simeq\det F\otimes\lambda^{-1}\). Since \(\det(\operatorname{Sym}^2 E)\simeq\lambda^4\), the actual geometric Petri multiplication \(\nu:\operatorname{Sym}^2 E\to F\) determines the intrinsic map
\[
j_\nu:\lambda^3\longrightarrow K.
\]
At a tame separating Picard node with actual completed local equation \(UV=s\) and global Hodge/bicanonical bases, the geometric multiplication matrix is \(\operatorname{diag}(1,1,1,1,s,s)\), hence the local order of \(j_\nu\) is \(2v(s)\). At good fibres the canonical Petri map of the smooth plane quartic is an isomorphism, so its order is zero.

The independently defined Picard rational Hodge section is
\[
\Sigma_t=3^{-18}\Delta_t^2\Omega^{\otimes9}\in\lambda^9\otimes L,\qquad
\Omega=(dx/y^2)\wedge(x\,dx/y^2)\wedge(dx/y).
\]
Assuming the actual XL-D/E Hodge bases, it extends integrally with order \(3v(s)\) at each tame bad place and order zero at good places, including wild \(3\). Its finite degree is \(3D_{\mathrm{thick}}\), where \(D_{\mathrm{thick}}=(1/6)\log\Delta_t\).

## One section on the Deligne self-pairing

Compose once, without taking Hodge heights:
\[
\boxed{\Psi_t=j_\nu^{\otimes3}(\Sigma_t)\in K^{\otimes3}.}
\]
It is an actual **integral section** once the above geometric identifications hold. Its order at a tame node is
\[
\operatorname{ord}(\Psi_t)=3v(s)+3\cdot2v(s)=9v(s).
\]
At other primes the order vanishes. Therefore
\[
\boxed{\deg_{\rm fin}\operatorname{div}(\Psi_t)=9D_{\rm thick}(C_t).}
\]
This simultaneously realizes the two intrinsic mechanisms: \(3n\) Hodge-discriminant order and \(2n\) Petri order. **No global Fitting-invariance theorem, no Noether formula, no Mumford twelfth-root isomorphism, and no special modular-form divisor theorem are required to make this finite conclusion.**

Equip \(K=\langle\bar\omega,\bar\omega\rangle\) with its intrinsic Deligne metric, and normalize its arithmetic degree \(W_{\rm Ar}\) over \(L\). For a nonzero integral section \(\Psi_t\) the number-field product formula / arithmetic degree of a rational section gives, with metric convention made explicit,
\[
\boxed{3W_{\rm Ar}(C_t)=9D_{\rm thick}(C_t)-\log\|\Psi_t\|_\infty,}
\]
and thus the **direct defect formula**
\[
\boxed{W_{\rm Ar}(C_t)-3(D_{\rm thick}(C_t)+\delta_F(C_t))
=-\frac13\log\|\Psi_t\|_\infty-3\delta_F(C_t).}
\]
There may be fixed normalization constants if arithmetic degree, Deligne metric, or Faltings delta conventions differ; do not conflate them.

## Archimedean criterion

Set \(\epsilon=t^{-3/4}\). Via \(x=t^{1/4}X,\ y=t^{1/3}Y\), the complex curves become
\[
C_\epsilon:Y^3=X^4+1+\epsilon X.
\]
Their discriminant is \(256-27\epsilon^4\ge229>0\) on \([0,1]\), and each smooth plane quartic is nonhyperelliptic. The intrinsic Petri determinant is nowhere vanishing, and the rescaled Hodge section is nowhere vanishing. If the actual Faltings/Deligne metric on \(K\), the determinant-of-cohomology pairing comparison, and \(\delta_F\) vary continuously over this compact smooth family, then \(\|\Psi_\epsilon\|\) has a positive minimum and finite maximum. Hence the defect is bounded (and convergent as \(\epsilon\to0\)). This requires a *proof that the algebraically defined \(\Psi_t\) identifies with the rescaled smooth-family section without an extraneous \(t\)-dependent factor*. It is not enough to assert smoothness of \(C_\epsilon\).

## The actual remaining closure gates

1. **A:** actual global proper flat stable normalization, whose completed node agrees with the proved formal toric equations, including injectivity, normality, generic birationality, and completion/descent.
2. **B:** actual relative dualizing sheaf and base-change pushforwards \(E,F\); geometric realization of the three Hodge and six bicanonical sections and Petri Smith matrix. The latest \`PicardToricIntegration\` module proves finiteness of the formal-series cover map and the local adjunction-module divisibility, **not** these global identifications.
3. **D pairing:** instantiate the canonical determinant-of-cohomology Deligne pairing on this actual curve and \(j_\nu\). The general algebraic identity is established externally, but the repository does not yet instantiate it for the model.
4. **Metric:** actual adelic Hermitian line on \(K\), arithmetic degree for \(\Psi_t\), compatible Deligne metrics, rescaling of the section norm, and continuity/positivity on the compact smooth family.

This criterion is a genuinely shorter target than separately identifying \(h_F,h_2,W_{\rm Ar}\), but it cannot be declared proved simply by adding a Lean structure with all these fields as hypotheses. Advance A then B; only afterwards instantiate the direct section. The stronger reduced/contracted-node version remains excluded from this theorem.

General external input for the determinant-of-cohomology Deligne pairing: Paolo Dolce, *Explicit Deligne pairing*, European Journal of Mathematics 8 (2022), 101–129, https://doi.org/10.1007/s40879-021-00482-9. No de Jong results.
