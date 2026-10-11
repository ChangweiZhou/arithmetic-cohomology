# Picard vertical closure: canonical Petri-to-Deligne line map

**9 October 2026.** This memo works only with the Picard family \(y^3=x^4+x+t\), \(t>0\), \(3\nmid t\), and the thickness-weighted boundary. **No de Jong genus-three theorem is used.** Starting head: \`45a18bb2ccd976a8d876e1cce009ed2c79eb8d63\`.

## The decisive reduction

Let \(f:X\to S=\operatorname{Spec}\mathcal O_L\) be a proper flat Gorenstein stable curve of genus 3 with geometrically connected fibres. Put \(\omega=\omega_{X/S}\), \(E=f_*\omega\), \(F=f_*\omega^2\). Assume the actual cohomology-and-base-change identifications: \(E,F\) locally free of ranks \(3,6\), \(R^1f_*\omega\simeq\mathcal O_S\), \(R^1f_*\omega^2=0\), and \(R^1f_*\mathcal O_X\simeq E^\vee\).

Define \(\lambda_1=\det Rf_*\omega\simeq\det E\) (via the canonical trivialization of \(R^1f_*\omega\)), \(\lambda_2=\det Rf_*\omega^2\simeq\det F\), and \(K=\langle\omega,\omega\rangle\). The general determinant-of-cohomology definition of the Deligne pairing and relative duality give a **line isomorphism**, not merely an equality in the Picard group:
\[
K\simeq\lambda_2\otimes\lambda_1^{-1}.
\]
Indeed \(\langle M,N\rangle=\lambda(MN)\lambda(M)^{-1}\lambda(N)^{-1}\lambda(\mathcal O_X)\), and relative duality identifies \(\lambda(\mathcal O_X)\simeq\lambda(\omega)\).

The actual multiplication \(\nu:\operatorname{Sym}^2 E\to F\) defines its determinant map
\[
\det\nu:(\det E)^4 \longrightarrow \det F.
\]
(The functorial identity \(\det(\operatorname{Sym}^2 E)=(\det E)^4\) holds for rank 3.) Compose \(\det\nu\) with the preceding line isomorphism and cancel one power of \(\lambda_1\):
\[
\boxed{j_\nu:\lambda_1^{\otimes3}\longrightarrow K.}
\]
This map is intrinsic and **does not depend on a chosen trivialization of either bundle, Fitting-ideal presentation invariance, the Mumford twelfth-power isomorphism, or a genus-three moduli form**. It is injective whenever the generic Petri map is an isomorphism. The quotient \(Q_j=\operatorname{coker}j_\nu\) is a finite torsion \(\mathcal O_L\)-module.

Assume the *actual geometric* Picard model has at each tame separating bad place the three Hodge and six bicanonical bases exhibited in XL-C/D/H, for which the multiplication matrix is \(\operatorname{diag}(1,1,1,1,s,s)\). The coefficient of \(j_\nu\) in the corresponding local line frames is a unit times \(s^2\). Therefore
\[
\operatorname{length}_{\mathcal O_{L,v}}(Q_j)_v=2v(s).
\]
At every geometrically smooth plane-quartic fibre the canonical Petri map is an isomorphism (an elementary consequence of its plane-canonical model); the quotient has zero length. **Thus**
\[
\boxed{\deg_{\mathrm{fin}}\operatorname{div}(j_\nu)=2D_{\rm thick}.}
\]
This is a global *map of actual line bundles* with a finite cokernel, bypassing the global Fitting and annihilator detours. Its proof is conditional on the construction of the actual relative curve and relative Hodge/Petri sheaves, not merely on the abstract diagonal matrix.

## The second intrinsic input

For this Picard pencil let \(\Delta_t=256t^3-27\), let \(\Omega=(dx/y^2)\wedge(x\,dx/y^2)\wedge(dx/y)\) be the generic Hodge frame, and define
\[
\Sigma=3^{-18}\Delta_t^2\Omega^{\otimes9}\in\lambda_1^9\otimes L.
\]
Its local orders relative to the *actual* integral Hodge frames are \(3v(s)\) at each tame bad place and zero at good places, including \(3\) under XL-E's smooth wild model. Hence \(\Sigma\) is integral and the quotient \(Q_\Sigma=\lambda_1^9/\mathcal O_L\Sigma\) has
\[
\boxed{\deg_{\rm fin}\operatorname{div}(\Sigma)=3D_{\rm thick}.}
\]
This statement remains conditional on the XL-B/D/E geometric realizations. No modular-form interpretation is used.

## Arithmetic degree and exact metric sign

Equip \(\lambda_1\) with the Faltings determinant metric, \(\lambda_2\) with the chosen \(L^2\) metric, and \(K\) with the Deligne metric on the *same* relative dualizing sheaf. Define
\(h=\deg\bar\lambda_1\), \(h_2=\deg\bar\lambda_2\), \(W=\deg\bar K\), normalized by \([L:\mathbf Q]\).
Let \(P(C)\) be the archimedean norm of \(\det\nu\); let \(S(C)\) be the norm of \(\Sigma\). Let
\[
B(C)=\log\frac{\|\phi(\ell)\|_{\lambda_2\lambda_1^{-1}}}{\|\ell\|_K},
\quad \phi:K\overset\sim\to\lambda_2\lambda_1^{-1}.
\]
This ratio is independent of nonzero \(\ell\). In this sign convention the exact degree identities are
\[
h_2-4h=2D-\log P,\qquad
W=h_2-h+B,\qquad
9h=3D-\log S.
\]
Eliminating the degrees gives
\[
\boxed{W-3(D+\delta_F)=B-\log P-\tfrac13\log S-3\delta_F.}
\]
This is a **conditional actual-geometric arithmetic theorem**; the elimination itself is elementary. Nothing here supposes that \(\phi\) is an isometry. It is enough that \(B(C_\epsilon)\), \(P(C_\epsilon)\), \(S(C_\epsilon)\) and \(\delta_F(C_\epsilon)\) extend continuously, with \(P,S>0\), to the compact smooth plane-quartic family
\(C_\epsilon:Y^3=X^4+1+\epsilon X\), \(0\le\epsilon\le1\). Smoothness follows from \(\operatorname{Disc}(X^4+1+\epsilon X)=256-27\epsilon^4\ge229\). Then the defect is uniformly bounded and tends to a finite limit.

The analytic torsion manuscripts are existing inputs for metric normalization; they are not rederived. The determinant-line route still uses general relative duality and Deligne's determinant-of-cohomology pairing, so it is not a proof from *purely elementary* algebra.

## Correct acceptance gates

- **A / geometric construction OPEN in Lean:** construct the proper flat stable normalization of the blowup, prove normality and completion of the toric node as the *actual* local ring, verify all other charts.
- **B / geometric comparison OPEN in Lean:** make \(\omega\), \(E\), \(F\) and the geometric multiplication map; prove the explicit Hodge and bicanonical bases and the local Smith matrix on the actual sheaves.
- **C-line / new minimal target:** instantiate the genuine line map \(j_\nu:\lambda_1^3\to K\), prove it has finite cokernel and local length \(2v(s)\); reuse existing determinant-of-cohomology and relative-duality modules.
- **C-height:** instantiate the rational section \(\Sigma\), prove its integral orders and the arithmetic degree equalities for the actual metrized lines; prove continuity (not numerical evaluation) of the canonical metric ratio \(B\).

The current GitHub Lean modules \`PicardXLH.Presentation\`, \`PicardFittingBridge.Intrinsic\`, \`Mumford.SemistableBookkeeping\`, and \`DRR.Noether.Comparison\` cover the algebraic components and degree bookkeeping; **none produces the actual geometric line map \(j_\nu\) without the scheme/sheaf gates A and B**.

This memo is a new integration result and implementation target, **not** a new kernel-checked Lean theorem or an unconditional Picard inequality.