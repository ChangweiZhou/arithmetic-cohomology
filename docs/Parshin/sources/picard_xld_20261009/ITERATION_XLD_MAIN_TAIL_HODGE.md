# Picard Iteration XL-D — completed-local-node and componentwise Hodge certificate

**Date:** 2026-10-09. **Baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `c717ea8b50d70b2545983882bba040799afd9620`. This is an independent mathematical iteration and reproducible exact algebraic audit; it is **not** a new Lean build or an assertion of globally formalized stable geometry.

## 0. Correction inherited from XLC

Let `H(z)=z²+αz+β`, `C=(1−q²)H(z)`, `M=z C_z−q C_q`, and `E=C+2M`. The source's provisional formula `M=C`, and hence `D(C)=3C²/E`, is incorrect in general. The true derivation formula is `D(C)=3CM/E`. This is already corrected in the XLC Lean producer at baseline commit `c717ea8`. The distinction is material, not a cosmetic typo. All calculations here retain `M` explicitly.

## 1. Tame local setup and node completion

Let `R` be a **complete DVR** of mixed characteristic `(0,p)` with `p≥5`, maximal ideal `(π)`, and `s∈πR` with `s≠0`. Assume a quartic branch-collision factorization

\[
 y^3=(z^2-s^6)H(z), \quad H(z)=z^2+\alpha z+\beta,
\]

where `β` and `disc(H)` are units, the two roots of `H` reduce away from `0`, and the reduction of `H` is squarefree. The unit condition on the collision resultant ensures these conditions. Put `q=s³/z` in a base blowup chart, and `C=(1−q²)H(z)`.

Consider the following finite algebra after inverting `C` and `E`:

\[
 zC^2=u^3,\qquad q=C^2v^3,\qquad yC=u^2,\qquad uv=s,
 \qquad C=(1-q^2)H(z).
\]

The blowup equation `zq=s³` and the cover equation `y³=z²C` follow from these relations by exact polynomial syzygies.

**Completed-local-ring lemma (paper proof).** At the distinguished closed point `z=q=u=v=0` on the special fibre, the completed local ring of this quotient is canonically, after choosing the parameters `u,v`,

\[
 \widehat{\mathcal O}_{N,P}\simeq R[[u,v]]/(uv-s).
\]

**Proof.** Write

\[
 F_1=z[(1-q^2)H(z)]^2-u^3,\qquad
 F_2=q-[(1-q^2)H(z)]^2v^3.
\]

The Jacobian in `(z,q)` at the closed point is `diag(β²,1)` and its determinant is a unit. The formal implicit-function/Hensel theorem over the complete local ring `R[[u,v]]/(uv−s)` gives unique `z=z(u,v)` and `q=q(u,v)` in the maximal ideal solving `F_1=F_2=0`. Set `C=(1−q²)H(z)`, which is a unit, and `y=u²/C`. This solves the remaining defining equations. In the opposite direction the quotient presentation gives the same `u,v`, and uniqueness of the implicit functions gives inverse maps after completion. This yields the asserted completed-ring isomorphism. □

If `s=επ^n` with a unit `ε` and `n≥1`, the completed surface ring is normal: it is a hypersurface, hence `S₂`, and is regular at every height-one prime (`R₁`). For `n>1`, the *total space* is singular at the closed point; normality is **not** the same as regularity. The special fibre is still a normal-crossings node and its thickness is `n`.

The local relative dualizing sheaf is free with generator `η=du/u=−dv/v`, interpreted as the logarithmic dualizing section of the nodal complete intersection. This follows from the residue/adjunction construction; it does not claim the global pushforward of the dualizing sheaf has been constructed in Lean.

## 2. Main component and its complete canonical differential basis

On the main branch `v=0`, we have `q=0`, `C=H(z)` and the normalization function field

\[
 M: \quad u^3=zH(z)^2, \qquad yH(z)=u^2.
\]

Over an algebraic closure of the residue field the branch places are `z=0`, the two simple roots `a,b` of `H`, and `z=∞`, each with Kummer ramification index `3`. Riemann–Hurwitz gives

\[
 2g(M)-2=3(-2)+4(3-1)=2,\quad g(M)=2.
\]

The generic differential forms `θ₂=z dz/y²` and `θ₃=dz/y` restrict in the function field of `M` to

\[
 \boxed{\theta_2|_M=dz/u,\qquad \theta_3|_M=H(z)\,dz/u^2.}
\]

For example, the identity `y²=zu` is a rational function-field consequence of `u³=zH²` and `yH=u²`; clearing denominators yields the exact certificate

\[
 H^2(zu-y^2)=u(zH^2-u^3)-(yH-u^2)(yH+u^2).
\]

The following orders use the tame local parameters and `p≠3`:

| Place | `ord(z)` | `ord(H)` | `ord(u)` | `ord(dz)` | `ord(dz/u)` | `ord(H dz/u²)` |
|---|---:|---:|---:|---:|---:|---:|
| above `z=0` | 3 | 0 | 1 | 2 | 1 | 0 |
| above `z=a` | 0 | 3 | 2 | 2 | 0 | 1 |
| above `z=b` | 0 | 3 | 2 | 2 | 0 | 1 |
| above `z=∞` | −3 | −6 | −5 | −4 | 1 | 0 |

All orders are nonnegative, and the resulting canonical divisors are exact:

\[
 \operatorname{div}_M(dz/u)=P_0+P_\infty,\qquad
 \operatorname{div}_M(Hdz/u^2)=P_a+P_b.
\]

They have degree `2=2g(M)−2` and differ, hence the forms are linearly independent, and they form a basis of `H⁰(M,ω_M)`.

## 3. Elliptic tail and its differential

On the blowup tail chart set `z=s³X` and `y=s²Y`. Its equation is

\[
 Y^3=(X^2-1)H(s^3X),
\]

and its special fibre is the smooth curve

\[
 T: Y^3=\bar\beta(X^2-1).
\]

It is a cyclic degree-three cover branched at `X=1`, `X=−1`, and infinity, so

\[
 2g(T)-2=3(-2)+3(3-1)=0,\quad g(T)=1.
\]

The restricted first frame differential is **exactly**

\[
 \boxed{\theta_1|_T=(s\,dz/y^2)|_T=dX/Y^2.}
\]

At the two finite ramification points `ord(dX)=2`, `ord(Y)=1`, so `ord(dX/Y²)=0`. At infinity `ord(X)=−3`, `ord(Y)=−2`, `ord(dX)=−4`, again `ord(dX/Y²)=0`. Thus `θ₁` is a nowhere-vanishing holomorphic differential and a basis of `H⁰(T,ω_T)`. The other two frame elements vanish on the tail because their expressions contain factors `s²` and `s`, respectively.

## 4. Global Hodge basis and the precise remaining hypothesis

**Conditional global theorem.** Suppose the finite local presentations and tame Kummer charts are assembled into a proper flat stable `R`-curve with special fibre `M∪T` meeting at the unique node `uv=0` (the still-unformalized global gluing/normality/properness gate). Then

\[
 \boxed{\theta_1=s\,dx/y^2,\quad
 \theta_2=(x-r)\,dx/y^2,\quad
 \theta_3=dx/y}
\]

form an `R`-basis of `H⁰(\mathcal C,\omega_{\mathcal C/R})`.

Indeed, on the compact-type special fibre the normalization/residue sequence identifies

\[
 H^0(C_0,\omega_{C_0})\cong
 H^0(M,\omega_M)\oplus H^0(T,\omega_T).
\]

Every component has only one attaching point, so residues at that point vanish by the global residue theorem. The three sections reduce to the basis `((0,dX/Y²),(dz/u,0),(Hdz/u²,0))`. Their regularity at all other points is exactly the branch and infinity order calculation above. Cohomology/base change and Nakayama then show they form the integral Hodge basis. All this is paper-level mathematics with standard theorems **conditional only on the proper stable family**; it does not assert a new global sheaf theorem in Lean.

The transition from the naive frame `(dx/y²,x dx/y²,dx/y)` has determinant `s`, so the Hodge determinant correction is `ord_R(s)=n`. If the quartic discriminant has valuation `ord_R(Δ)=6n`, the candidate scalar modular expression has order

\[
 \operatorname{ord}_R(\Delta^2/s^9)=2(6n)-9n=3n.
\]

The **integrally normalized** modular form `χ₉`, the possible constant factor at 3, and global Arakelov metrics still require independent comparison. Do not conflate this exact scalar calculation with a global arithmetic BMY proof.

## 5. What has changed and what remains

* **Completed at the paper level in this iteration:** formal node completion, local normality, all special-component differential orders, exact canonical divisors, and full special-fibre Hodge-basis identification.
* **Kernel-proved at baseline:** actual quotient derivation and algebraic differential coefficient certificates, local finite normalization candidate, Jacobian, overlap equivalence, determinant-frame algebra.
* **Not yet kernel-proved:** completed-local-ring isomorphism, scheme-level gluing, global proper stable family, geometric relative dualizing module and Hodge pushforward. This iteration must not be relabeled as full Lean certification.
* **Arithmetic frontier unchanged:** characteristic 3 wild reduction, stable Hodge correction there, global `χ₉` identification/metrics and same-model Noether/Parshin comparisons.

## References

- Bouw–Koutsianas–Sijsling–Wewers, *Conductor and discriminant of Picard curves*, J. London Math. Soc. 102 (2020): https://doi.org/10.1112/jlms.12323 . Their treatment of stable cyclic covers and Picard reduction is an external geometry reference, not a Lean theorem here.
- Stacks Project, *Families of nodal curves*: https://stacks.math.columbia.edu/tag/0C58 .
- Stacks Project, *Dualizing modules*: https://stacks.math.columbia.edu/tag/0AWH .
- `RequestProject/Parshin/PicardXLC/` and `docs/Parshin/PICARD_XLC_2026-10-09.txt` on baseline `c717ea8`.

Run `python3 verify_picard_xld.py` for reproducible symbolic checks and the machine-readable `verification_xld.json` receipt. That check does not substitute for proof of scheme-theoretic completion and global geometry.
