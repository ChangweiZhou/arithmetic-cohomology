# Picard XL-G — Primitive plane discriminant, genus-two attachment, and the arithmetic BMY defect

**Date:** 2026-10-09. **Baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` @ `ddfd2246ab35fb0130b7ae4a983d421dc42ca886` (Picard XL-F formalized). This is a new mathematical calculation with a symbolic audit, **not a new Lean kernel build** or a claim that the prior scheme-level gaps are closed.

## Executive result

For `C_t: y^3=x^4+x+t`, `t >=1`, `3∤t`, the **primitive plane quartic discriminant section** in the naive differential frame is

\[
\Sigma_t=3^{-18}(256t^3-27)^2\left(\frac{dx}{y^2}\wedge\frac{x\,dx}{y^2}\wedge\frac{dx}{y}\right)^9
\]

(up to an irrelevant constant sign). This normalization eliminates an apparent `3^18` vertical contribution. The new conclusion is structural: assuming the actual stable models and Hodge pushforward identifications established on paper in XL-B–XL-E, the finite divisor of `Sigma_t` is exactly `3` times the thickness-weighted stable boundary. The previous raw expression `Delta_t^2 Omega^9` is **not** the primitive integral discriminant form at `3`.

The correct arithmetic defect identity, with the XL-F Hodge/Noether convention, is

\[
\mathcal E(t)=W_{\mathrm{Ar}}-3(D_{\rm st}+\delta_F)=
12\log(2\pi)-\frac43\log\|\Sigma_t\|_\infty-4\delta_F(C_t).
\tag{G.1}
\]

With the genus-three delta lower wall `L_3^sharp` supplied in Zhou's analytic torsion second audit and compactness of the smooth complex Picard family, (G.1) gives a **uniform upper bound** without calculating any spectral determinant. This is conditional on actual arithmetic/geometric producers, not a new unconditional arithmetic theorem.

## 1. Correct primitive normalization at the prime 3

Let

\[
F_t(X,Y,Z)=Y^3Z-X^4-XZ^3-tZ^4,\qquad \Delta_t=256t^3-27.
\]

Bouw–Koutsianas–Sijsling–Wewers, *Conductor and discriminant of Picard curves*, (2.1.5), gives (in the primitive plane discriminant convention)

\[\operatorname{Disc}(F_t)=-3^9\Delta_t^2.\tag{G.2}\]

The plane-adjunction residue frame is

\[
\rho_1=dx/(3y^2),\quad \rho_2=x\,dx/(3y^2),\quad\rho_3=dx/(3y).
\]

If `Omega` denotes the exterior product of the naive frame, then `rho_1 ∧ rho_2 ∧ rho_3=3^{-3} Omega`; therefore

\[
-\operatorname{Disc}(F_t)(\rho_1\wedge\rho_2\wedge\rho_3)^9
=3^9\Delta_t^2 3^{-27}\Omega^9
=3^{-18}\Delta_t^2\Omega^9.
\tag{G.3}
\]

This is a polynomial discriminant/adjuction computation, not a numerical torsion calculation.

For the XL-E change of homogeneous coordinates `x=-1+lambda^3 X`, `y=a+lambda^4 W-lambda^3 X`, with `lambda^8=3`, the change-of-variables matrix has determinant `lambda^7` and the transformed quartic is `lambda^{-12} F_t(M(-))`. A ternary quartic discriminant has coefficient degree `27` and `GL_3` determinant weight `36`, so

\[
\operatorname{Disc}(F_{\rm new})=\lambda^{-12\cdot27+7\cdot36}\operatorname{Disc}(F_t)
=\lambda^{-72}\operatorname{Disc}(F_t)=3^{-9}\operatorname{Disc}(F_t)=-\Delta_t^2.
\]

The naive differential wedge has transform `Omega=lambda^16 Omega_good=9 Omega_good` (XL-E). Thus

\[
\Sigma_t=3^{-18}\Delta_t^2 (9\Omega_{\rm good})^9
=\Delta_t^2\Omega_{\rm good}^9.
\tag{G.4}
\]

For `3∤t`, `Delta_t` is a 3-adic unit. **If** the good-model adjunction establishes that `Omega_good` is an integral basis, (G.4) is a unit at the unique wild prime. The earlier `+2 log3` height correction is not wrong: it cancels precisely when one forms the intrinsic section.

At 2, `Delta_t` and `3` are units, and the plane model is smooth (the primitive discriminant is odd); there is no vertical contribution.

## 2. The tame attachment is NOT Weierstrass

In the `p>=5` generic collision, the genus-two main component is

\[
M:\quad u^3=z H(z)^2,\qquad H(0)=\beta\ne0,
\]

and the elliptic tail is attached at `P` above `z=0`. The two holomorphic differentials of XL-D are

\[
\eta_1=dz/u,\qquad \eta_2=H(z)dz/u^2.
\]

`u` is a local parameter at P, and the equation implies `z=beta^{-2}u^3+O(u^6)`. Hence

\[
\eta_1=(3\beta^{-2}u+O(u^4))du,
\qquad
\eta_2=(3\beta^{-1}+O(u^3))du.
\]

Their vanishing orders at P are therefore `1` and `0`. A genus-two Weierstrass point has canonical vanishing sequence `0,2`; thus P is non-Weierstrass. Consequently the compact-type genus-(2,1) stable fibre is **not** in the genus-three hyperelliptic closure: along the delta-1 boundary, the hyperelliptic condition requires that the genus-two attachment be Weierstrass.

Robin de Jong, *On the height of Gross–Schoen cycles in genus three*, Proposition 9.6, gives

\[
\operatorname{div}(\chi'_{18})=2\overline H_3+2\Delta_0+6\Delta_1.
\tag{G.5}
\]

The modular form `chi'_18` is primitive over the integers, hence does not carry extraneous vertical divisors. This is a useful squared version of the plane discriminant section: it avoids the question whether a weight-nine square root descends to every moduli presentation. Our local fibre has no H or delta_0 contribution and has one separating edge of thickness n, so `ord(chi'_18)=6n` and the weight-nine section has order `3n`.

Independently, with `v_L(Delta_t)=6n` and `Omega_st=s Omega_naive` of order n, direct substitution gives

\[
v_L(\Sigma_t)=2(6n)-9n=3n.\tag{G.6}
\]

This identity presumes the geometric Hodge-frame identification from the proper stable model, which is not yet a kernel theorem in the linked branch.

## 3. The arithmetic degree and defect identities

Let `D_st` denote the normalized thickness-weighted stable boundary and `h_F` the stable Hodge height, with the exact conventions adopted in XL-F. **Conditional on** the genuine arithmetic section of the stable Hodge line with no additional horizontal/vertical divisors, its arithmetic degree gives

\[
9h_F(C_t)=3D_{\rm st}(C_t)-\log\|\Sigma_t\|_\infty.
\tag{G.7}
\]

Using the arithmetic Noether convention

\[
12h_F=W_{\rm Ar}+D_{\rm st}+\delta_F-12\log(2\pi),
\]

we get (G.1). This identity is exact algebra following from (G.7) and Noether. With the complex family `C_epsilon:Y^3=X^4+1+epsilon X`, `epsilon=t^{-3/4}`, the Hodge pairing used in XL-F yields

\[
\|\Sigma_t\|_\infty
=3^{-18}(256-27\epsilon^4)^2(\det G_\epsilon)^{9/2}.
\tag{G.8}
\]

This immediately reconciles the `24 log3` constant in XL-F's defect with the primitive section normalization. Replacing XL-F's expression by a naively uncorrected `Delta_t^2 Omega^9` would shift the defect by `24 log3`.

## 4. Uniform boundedness using the existing analytic estimate

For `t>=1`, `epsilon in (0,1]`, and the full family over `[0,1]` is smooth, because

\[
\operatorname{Disc}(X^4+\epsilon X+1)=256-27\epsilon^4\ge229>0.
\]

The Hodge pairing varies continuously and is positive definite. Consequently

\[
m:=\min_{0\le\epsilon\le1}\det G_\epsilon>0.
\]

The user's analytic torsion manuscript supplies a genus-three delta lower wall `\delta_F\ge L_3^\sharp`. No spectral calculation is needed; inserting this estimate and (G.8) into (G.1) produces

\[
\boxed{\mathcal E(t)\le12\log(2\pi)+24\log3-
\frac83\log229-6\log m-4L_3^\sharp.}\tag{G.9}
\]

This bound is uniform for positive integral `t` prime to 3. It is not fully effective until a numerical lower bound on `m` is supplied (which could follow from rigorous interval arithmetic) and the arithmetic section comparison is certified. But it removes analytic torsion *as a research obstacle* for the pencil.

In particular, `-log ||Sigma_t||` is bounded, and from (G.7), `h_F=D_st/3+O(1)`. Since `D_st=(1/6)log Delta_t=(1/2)log t+O(1)` on the explicit models and `delta_F=O(1)` on the smooth compact complex family, Noether gives

\[
W_{\rm Ar}=3D_{\rm st}+O(1),\qquad
\frac{W_{\rm Ar}}{3(D_{\rm st}+\delta_F)}\longrightarrow1.
\]

This is the proposed coefficient-three sharpness in the **intrinsic diagnostic**, not in Parshin's original version with the field-discriminant term. It is conditional on the actual stable models and metric comparisons, and it is a fixed-curve-family statement, not a universal genus-three inequality.

## 5. Scope, no-go checks, and exact next producer

- **External exact inputs:** Bouw et al. primitive plane quartic discriminant and de Jong's divisor formula for primitive `chi18'`; the genus-three delta bound in the uploaded analytic torsion manuscript (not independently re-audited here).
- **Kernel-proved as of XL-F:** symbolic coordinate transformations, finite candidate normalization algebra, tame candidate differential coefficients, wild coordinate polynomial, character symmetries, and conditional algebraic defect/rate statements.
- **Not kernel-proved:** the actual proper tame stable scheme, the full geometric Hodge lattice/basis and gluing, the actual integral good model and Hodge basis at the wild prime, global discriminant/modular section with arithmetic Hodge metric, and the final Noether realization. This document does NOT upgrade any of them by renaming a polynomial calculation.
- **New focal producer:** formalize the canonical **squared** plane-discriminant section `Xi=Sigma^2` with the actual ternary quartic discriminant and relative residue frame; prove the 3-adic trivialization using the XL-E change, and the non-Weierstrass property of the genus-two attachment using the XL-D differential orders. Then apply the known primitive `chi18'` divisor formula with a precisely scoped external bridge, or fully formalize that theorem separately.

There is no need to estimate `Z_Ar(C_0)` again: the uploaded scalar delta lower wall suffices for the inequality, while XL-F already controls the variation if a limiting constant is desired.

## References

- I. Bouw, A. Koutsianas, J. Sijsling, S. Wewers, *Conductor and discriminant of Picard curves*, J. London Math. Soc. **102** (2020), §2.1, formula (2.1.5). https://doi.org/10.1112/jlms.12323
- R. de Jong, *On the height of Gross–Schoen cycles in genus three*, Research in Number Theory **4** (2018), Proposition 9.6 and Remark 9.7. https://doi.org/10.1007/s40993-018-0131-0
- C. Zhou, *analytic_torsion_arakelov_twisted_2026_second_audit(1).tex*, Theorem on the genus-dependent delta lower wall (provided by user). The companion Ricci-flow notes are not recalculated here.
- Repository: https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-ramification, baseline `ddfd2246ab35fb0130b7ae4a983d421dc42ca886`.
