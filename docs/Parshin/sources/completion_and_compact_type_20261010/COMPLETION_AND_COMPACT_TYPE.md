# Parshin double-conic completion audit and compact-type refinement

## 0. Evidence and proof scope

The completion report inspected is GitHub PR #52 in
`ChangweiZhou/arithmetic-cohomology`, head
`4959b0ad525f4684700b876ab78c07320cd0852d`, branch
`codex/parshin-neron-stable-hodge-20261010`, based on
`codex/parshin-ramification` at `c557f3c`.

Its source note is
`docs/Parshin/NERON_STABLE_HODGE_DYADIC_BRIDGE_2026-10-10.md`.
The inspected PR is draft and unmerged. It explicitly supplies a paper-level
geometric argument, not an end-to-end Lean proof. Its
`IntegralQuotientDatum` supplies the integral maps and norm identities as fields;
`sum_pull_trace_two`, `two_mem_imageLattice`, and
`two_smul_quotient_eq_zero` establish consequences of that datum. They do not
instantiate it with Neron models or the stable Hodge module of the actual curve.
No matching successful build receipt was found by this review. No local Lean
build was run.

The paper invokes the integral comparison in Raynaud/Cais. Cais, *Canonical
extensions of Neron models of Jacobians*, Algebra & Number Theory 4 (2010),
Theorems 1.1 and 1.2, applies to the regular semistable resolution used here:
properness, flatness, normality, geometric reducedness, and rational singularities
are satisfied. This verifies applicability, not an internal reconstruction of the
comparison theorem. Its implementation remains an explicit formalization task.

The new deductions below are paper-level consequences of the specified
geometric inputs. They are not advertised as kernel-checked geometry. The
symbolic script checks identities only.

## 1. Frozen family and accepted inputs

Let

\[
 C_a:(XZ-Y^2)^2=a^2(X^4+Z^4),\qquad a=u/v\in\mathbb Q^\times,
 \quad v>0,\quad\gcd(u,v)=1.
\]

All global stable arithmetic invariants are normalized by the degree of a common
semistable-reduction number field. In particular D is the sum of node thicknesses
with residue-degree/logarithmic weights, not the sum over the support alone.
Write D_odd for the nonseparating odd-place contribution and D_2 for the whole
dyadic contribution. The previous actual odd-place comparison gives

\[
 D=D_{\rm odd}+D_2,\qquad D_{1,\rm odd}=0.
\]

The previous rational-compensation/Hodge proof supplies, uniformly in a,

\[
 h_F(C_a)\le\frac14D_{\rm odd}(a)+\kappa_2(a)+C_0. \tag{1.1}
\]

The PR's paper-level dyadic comparison supplies

\[
 -6\log2\le\kappa_2(a)\le-\frac52\log2. \tag{1.2}
\]

The exact interval (1.2) uses the residue frame

\[
 \eta=\frac{dz}{4yw},\quad y^2=z-aw,\quad w^2=1+z^4,
 \quad e=\eta\wedge y\eta\wedge z\eta.
\]

It is not invariant under an untracked rescaling of e. In contrast, the induced
height statement is frame invariant when the archimedean term is changed with it.

The analytic input is the user's actual manuscript
`analytic_torsion_arakelov_twisted_2026_polished(1).tex`, Theorem `thm:Lg`,
equation `eq:Lg`:

\[
 \delta_{\rm Fal}(X)\ge
 2g-(2g+50)\log2+(6-8g)\log\pi-26\log(g-1)-\frac{35}{8}.
\]

At g=3 this is

\[
 L_3=\frac{13}{8}-82\log2-18\log\pi,
 \qquad \delta_{\rm Fal}(X)\ge L_3. \tag{1.3}
\]

This uses the manuscript's proved lower wall, not its comparison remark citing
Wilms, and not an unnormalized raw torsion estimate. No new delta estimate is
postulated or reproved here.

For statements about the arithmetic self-intersection W, the required actual
Noether identity, in the same conventions, is

\[
 12h_F=W+D+\delta_{\rm Fal}-c_3. \tag{1.4}
\]

The fixed normalization correction c_3 is displayed rather than silently set to
zero. This note does not construct Noether's isometry or a full DRR theorem. The
height-form statement below does not need (1.4); the W-form does.

The constant C_0 is the uniform constant from the preceding Hodge-norm argument.
Its numerical value has not been computed. Accordingly these are uniform
fixed-family estimates, not claims of a fully explicit additive constant.

## 2. Audit of the dyadic bridge

Let J=Jac(C_a), and let E_0,E_-,E_+ be the Jacobians of the three degree-two
quotients. After a common finite extension of Q_2, all E_i have good reduction
and C_a is semistable. Write N_i:J->E_i for norm and j_i:E_i->J for pullback.
The Neron mapping property extends these homomorphisms to the models. On
invariant forms the directions are

\[
 P_i=\mathcal N_i^*:H_i\longrightarrow\Lambda,
 \qquad T_i=\mathcal j_i^*:\Lambda\longrightarrow H_i.
\]

Here Lambda is identified integrally with the actual stable Hodge lattice by the
stated Picard/Neron/dualizing comparison. The norm identities and the Klein-four
character sum give

\[
 \sum_iP_iT_i=2\,\mathrm{id}_\Lambda,
 \qquad 2\Lambda\subseteq B:=\sum_iP_i(H_i)\subseteq\Lambda.
\]

If e_R=ord_R(2), then

\[
 0\le\theta:=\frac{\operatorname{length}_R(\Lambda/B)}{e_R}\le3.
\]

With v(2)=1 and the specified quotient differentials beta_i, the actual pullback
wedge is 4e. Their Weierstrass discriminants are

\[
 \Delta_0=2^{12},\qquad
 \Delta_\pm=2^{15}(1+2a^2)(1-2a^2)^2.
\]

The differential order on a good model is -v(Delta_i)/12. Hence

\[
 \frac{\kappa_2(a)}{\log2}=
 \begin{cases}
 -11/2+\theta,&v_2(a)\ge0,\\
 -6+\theta,&v_2(a)<0.
 \end{cases}
\]

In the second case v_2(a)=-k, the raw determinant order is k-6+theta and the
existing denominator correction subtracts k. These facts reproduce (1.2).
Neither character projectors divided by 2 nor an assumed integral residue basis
are used. Good reduction of the quotient elliptic curves does not assert good
reduction of C_a itself.

## 3. Assembled theorem and a stronger self-intersection coefficient

Set

\[
 A=C_0-\frac52\log2,
 \qquad C_W=12A-L_3+c_3.
\]

Equations (1.1)-(1.3) prove

\[
 h_F(C_a)\le\frac14D_{\rm odd}+A, \tag{3.1}
\]

and the desired height-form thickness estimate with its margin retained:

\[
 3h_F-(D+\delta_{\rm Fal})
 \le-\frac14D_{\rm odd}-D_2+3A-L_3. \tag{3.2}
\]

No Noether identity is needed for (3.2). To pass to W, substitute (3.1) into
(1.4), retaining each sign:

\[
 \begin{aligned}
 W&=12h_F-D_{\rm odd}-D_2-\delta_{\rm Fal}+c_3\\
  &\le2D_{\rm odd}-D_2-\delta_{\rm Fal}+12A+c_3\\
  &\le2D_{\rm odd}-D_2+C_W.
 \end{aligned}
\]

Thus the assembled finite-thickness result is

\[
 \boxed{W(C_a)+D_2(a)\le2D_{\rm odd}(a)+C_W.} \tag{3.3}
\]

In terms of the original C_0,

\[
 C_W=12C_0+52\log2+18\log\pi-\frac{13}{8}+c_3.
\]

In particular W<=2D+C_W. This coefficient 2 is a consequence of multiplying
the height coefficient 1/4 by 12 and then subtracting the discriminant term once.
It is not claimed to be optimal. It is a theorem for this fixed family, not a
universal genus-three BMY theorem.

The original coefficient-three target follows with the additional margin

\[
 W-3(D+\delta_{\rm Fal})
 \le-D_{\rm odd}-4D_2+C_W-3L_3. \tag{3.4}
\]

No full twisted-determinant estimate is needed for these implications.

## 4. New geometric deduction: dyadic stable reduction is of compact type

### 4.1 Upgrade the differential identity to a group identity

In the generic function field set

\[
 t=z+z^{-1},\qquad r=w/z.
\]

Both are invariant under tau:(y,z,w)->(-y,z,w) and
sigma:(y,z,w)->(y/z,1/z,w/z^2), and

\[
 t^2-r^2=2.
\]

Their field is the full Klein-four fixed field: the remaining equations recover
z quadratically and y quadratically, and the four automorphisms are distinct.
It is rational, with s=t+r and

\[
 t=\frac12(s+2/s),\qquad r=\frac12(s-2/s).
\]

Therefore the quotient by the full group is P^1 on its smooth projective model.
For the full quotient pi, pushforward and pullback of divisor classes give

\[
 \sum_{g\in G}g^*=\pi^*\operatorname{Nm}_\pi=0
 \quad\text{on }\operatorname{Pic}^0(C_a),
\]

because Pic^0(P^1)=0. This is an equality of Jacobian homomorphisms, not merely
an equality of tangent maps. Similarly, for each double quotient,

\[
 j_iN_i=1+\iota_i^*.
\]

Adding gives

\[
 \boxed{\sum_i j_iN_i=[2]_J.} \tag{4.1}
\]

The identities on divisor classes include ramified points with their
multiplicities, so there is no missing branch correction. Extend all maps to
Neron models. The equality persists: the source is flat with dense generic
fibre, and the target is separated.

### 4.2 Exclude a torus in the special fibre

Pass to an algebraic closure of the residue field and let T be the maximal torus
of the identity component of the special Neron fibre. Each N_i restricts to a
homomorphism from T into the good elliptic special fibre, and this map is zero.

For completeness, a map G_m->a proper abelian variety extends to P^1. A
nonconstant map P^1->an abelian variety cannot exist: in the separable case,
some invariant differential would pull back nontrivially, contradicting
H^0(P^1,Omega^1)=0. In positive characteristic, if its differential is zero,
its rational coordinate functions factor through Frobenius; remove the finite
inseparability exponent first. The same argument on each factor kills every
homomorphism from a split torus. Thus every N_i|T is zero.

Restrict (4.1) to T. It would imply [2]|T=0. But on any positive-dimensional
split torus the multiplication-by-two map sends a Laurent coordinate x to x^2
and is not the constant identity map, including in characteristic two. Therefore

\[
 T=0. \tag{4.2}
\]

**Characteristic-two warning.** d[2]=0 in the special fibre; the differential
identity alone cannot prove (4.2). The group-scheme identity (4.1) is essential.

### 4.3 Translate the torus statement to the stable dual graph

For a connected nodal curve with dual graph Gamma, line bundles on its
normalization are glued at the nodes by one G_m parameter per edge. Rescaling
trivializations gives one parameter per vertex, with the common rescaling
ineffective. The exact Picard gluing sequence therefore yields

\[
 1\longrightarrow\mathbb G_m^{\,|E|-|V|+1}
 \longrightarrow\operatorname{Pic}^0(C_{\bar k})
 \longrightarrow\prod_v\operatorname{Jac}(\widetilde C_v)
 \longrightarrow1.
\]

Use the same semistable Picard/Neron comparison already present in the audited
bridge. Equation (4.2) forces |E|-|V|+1=0. Since Gamma is connected, it is a tree.
Resolving stable nodes only subdivides graph edges and does not change this
cycle number. Consequently every dyadic stable node is separating:

\[
 \boxed{D_{0,2}=0,\qquad D_2=D_{1,2}.} \tag{4.3}
\]

This is potential stable compact-type reduction, not necessarily smooth
reduction. D_{1,2} is not claimed zero or uniformly bounded.

## 5. Intrinsic refined family theorem

Combining (4.3) with the previous odd-place calculation D_{1,odd}=0 gives

\[
 D_0=D_{\rm odd},\qquad D_1=D_2.
\]

The bound (3.3) becomes

\[
 \boxed{W(C_a)+D_1(C_a)\le2D_0(C_a)+C_W.} \tag{5.1}
\]

All D_i retain thickness and arithmetic weights. The estimate is uniform for
rational parameters of the fixed double-conic family. It does not imply a
reduced-conductor estimate, a statement for arbitrary algebraic parameters, or
anything for generic genus-three curves lacking these quotient maps.

## 6. The general mechanism, with its hypotheses exposed

Suppose a semistable Jacobian J admits actual maps N_i:J->A_i and j_i:A_i->J,
where every A_i acquires good reduction over one common extension, and

\[
 \sum_i j_iN_i=[m],\qquad m\in\mathbb Z_{>0}.
\]

Then the same torus argument proves compact-type stable reduction, whether or
not the residue characteristic divides m. On invariant Hodge lattices, the dual
integral maps give

\[
 m\Lambda\subseteq\sum_i N_i^*H_i\subseteq\Lambda.
\]

For Lambda of rank g, the quotient length is at most g*ord_R(m). Thus one actual
integral correspondence identity controls both the lattice-index cost and the
presence of graph cycles. Existence of the maps and identity is a hypothesis,
not something supplied by abstract cohomological infrastructure for every curve.

## 7. Precise next formalization tasks

1. Instantiate the existing IntegralQuotientDatum on the actual invariant
   differentials and prove the comparison with the fixed stable residue frame.
   The cited Raynaud/Cais comparison has not thereby become an internal proof.
2. Compose the actual height inequality and the supplied scalar-delta lower wall.
   The height-form closure is independent of the separate Noether transport.
3. For W, consume the genuine normalized Noether identity and prove (3.3).
4. For (4.3), construct the group-level identity (4.1), not only its differential
   specialization, and connect the special Picard gluing sequence to the dual
   graph. Then (5.1) is a direct refinement of (3.3).

These are proof-realization and integration tasks. No new delta estimate is
being added to the research frontier. The stronger numerical family result and
the compact-type argument are new deductions in this note, not claims about
already-existing Lean declarations.

## 8. Verification

`check_completion.py` performs 21 exact checks of rational quotient identities,
residue action and wedge factor, the group-ring identity, elliptic invariants,
valuation bookkeeping, and final constant accounting. It does not verify
geometric existence, extension, Picard comparison, analytic estimates, or Lean.

No repository write, merge, or Lean build was made during this iteration.
