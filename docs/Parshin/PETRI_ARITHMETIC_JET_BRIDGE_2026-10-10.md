# Genus-three Petri excess: truncated boundary contact and arithmetic genus-two jets

**Research iteration — 10 October 2026.**  
**Repository audit:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `5d950be1202daefd5fca75e697d84c6a9d95b6fc`.  
**Restriction:** no special genus-three modular-form, Petri-divisor or Arakelov formulas of Robin de Jong are used. General constructions of the principal-parts bundle, stable-curve deformation theory, Hodge pushforward and Deligne pairing may be used with their hypotheses.  
**Status:** The jet-bundle theorem and the explicit genus-two arithmetic example below are ordinary mathematical arguments with independent exact polynomial checks. The identification with the *geometric* genus-three Petri map continues to require the sheaf-level separating-boundary realization; it is **not** asserted as an unconditional new Lean theorem. No full Lean build was run for this note.

## 0. Executive results

There are three connected, but logically different, statements:

1. For a smooth pointed genus-two family `(M/S,P)`, the determinant of the actual first-jet evaluation map is a canonical section
   \[
     \mathsf{Wr}_{M,P}\in H^0\bigl(S,(P^*\omega_{M/S})^{\otimes 3}\otimes(\det f_*\omega_{M/S})^{-1}\bigr).
   \]
   It cuts out precisely the Weierstrass attaching-point locus. Hence on the *smooth* pointed genus-two moduli space, its divisor has class `3 psi - lambda_2`.
2. In a versal genus-three separating degeneration, let `s` cut out the separating boundary and `h=det(Petri)/s^2` be the residual Petri coefficient. The first-jet calculation identifies `h mod s` with a unit times the genus-two Wronskian. Therefore the **scheme-theoretic intersection** is exactly the Weierstrass divisor:
   \[
       (s,h)=(s,w),\qquad
       \min\{v(h),v(s)\}=\min\{v(w),v(s)\}.
   \]
   Here `w` is any lift of the boundary Wronskian coordinate. This determines Petri excess **only up to thickness**; arbitrarily deep contact beyond thickness is not determined by the pointed special fibre.
3. Fix the prime `5`. The actual smooth genus-two curves over `Q`
   \[
     M_m:\ y^2=x(x-1)(x-2)(x-3)(x-4)+5^{2m},\quad P_m=(0,5^m)
   \]
   have **good reduction at 5**, independent reduced pointed fibre, and actual integral first-jet cokernel of length `m` over `Z_5`. The intrinsic archimedean Wronskian norm of this sequence stays bounded above and below after a smooth rescaling. Therefore pointed Weierstrass proximity can be unbounded at one good, unramified finite place while the complex point stays in a compact smooth family. This does **not** exhibit genus-three Petri index `2n+m` in a global arithmetic smoothing without an additional transversality/congruence argument.

## 1. The canonical jet evaluation map (without genus-three moduli formulas)

Let `f:M -> S` be a smooth proper genus-two family, let `P:S -> M` be a section, and assume cohomology and base change so `E=f_*omega` is locally free of rank two. The first principal-parts bundle `J^1_{M/S}(omega)` fits in the exact sequence
\[
0\longrightarrow \omega_{M/S}^{\otimes2}
\longrightarrow J^1_{M/S}(\omega_{M/S})
\longrightarrow \omega_{M/S}\longrightarrow0.
\tag{1.1}
\]
Restrict to `P` and take determinants:
\[
\det(P^*J^1(\omega))=(P^*\omega)^{\otimes3}.
\tag{1.2}
\]
The natural first-jet map `ev^1_P:E -> P^*J^1(omega)` therefore has determinant
\[
\mathsf{Wr}_{M,P}\in (P^*\omega)^{\otimes3}\otimes(\det E)^{-1}.
\tag{1.3}
\]
For local parameter `u` and basis `alpha=f(u)du`, `beta=g(u)du`, its scalar coefficient is
\[
 f(0)g'(0)-g(0)f'(0).
\tag{1.4}
\]
This is independent of local trivializations up to units, since it is the determinant of an actual bundle map. It vanishes exactly where the canonical sections fail to separate first jets, i.e. at Weierstrass points for genus two. Consequently on the smooth pointed moduli locus:
\[
[W_{2,1}]=3\psi_P-\lambda_2.
\tag{1.5}
\]
This is derived from the principal-parts sequence, **not** imported as a special genus-three divisor theorem. On compactified genus-two moduli additional boundary terms must be computed rather than inferred from (1.5).

For the hyperelliptic model `y^2=F(x)` in odd residue characteristic, the canonical basis `(dx/y, x dx/y)` gives
\[
\mathsf{Wr}=\frac{(dx)^3}{y^2}.
\tag{1.6}
\]
At a simple branch point, `x=a+u^2`, `y=u g(u)` with `g(0)` a unit, the coefficient of `(du)^3` is `8u/g(u)^2`, so the vanishing is simple. For a degree-five hyperelliptic model the five finite branch points and infinity account for the six simple zeros (the degree of `omega^3` is six).

## 2. What the genus-three boundary calculation actually determines

Let a regular versal deformation base near a stable curve `M union_P E` (genera two and one) have separating smoothing coordinate `s`. Assume the genuine geometric Petri determinant has been factored as
\[
\det\nu=s^2 h,\qquad h\in\mathcal O_{B},
\tag{2.1}
\]
with the residual coefficient reduced modulo `s` equal to an invertible multiple of the Wronskian of the pointed genus-two family:
\[
 h\equiv a w\pmod{s},\qquad a\in\mathcal O_B^\times.
\tag{2.2}
\]
Here (2.1)–(2.2) are the conclusion of the relative bicanonical principal-part argument **provided its actual geometric identifications have been constructed**; they are not deduced merely from a six-dimensional symbolic packet.

Taking ideals gives the stronger, coordinate-free statement
\[
 \boxed{(s,h)=(s,w).}
\tag{2.3}
\]
The right side means the inverse image of the Wronskian ideal from `D_1=(s=0)`; it is independent of the chosen lift `w` away from the boundary. Thus the restriction of the residual Petri Cartier divisor to the smooth separating boundary is scheme-theoretically the pointed Weierstrass divisor (with multiplicity one in the marked-point direction).

For a DVR arc `Spec R -> B` with `v_R(s)=n` and `v_R(h)=e`, (2.3) is equivalent to
\[
\boxed{\min(e,n)=\min(v_R(w),n).}
\tag{2.4}
\]
This is the **truncated contact theorem**. It is the strongest universal numerical statement supplied just by the first-jet boundary restriction:

- If `v_R(w)<n`, then `e=v_R(w)` exactly.
- If `v_R(w)>=n`, then only `e>=n` follows; the higher-order smoothing terms control `e`.
- If the special point is not Weierstrass, `w` is a unit and `e=0`; hence `ord(det nu)=2n`.

For example, over `R=Z_5` consider local analytic coordinates `s=5`, `w=5+5^m`, `h=w-s=5^m`. Then `v_5(w)=1`, `v_5(s)=1` but `v_5(h)=m`: the residual contact can grow arbitrarily although the *truncated pointed* contact is constant. This is an algebraic local-model illustration; realizing a prescribed arc as a global arithmetic genus-three family is an additional task. The actual invariant is the full residual divisor `H_Petri`, not a preferred extension of the boundary Wronskian coordinate.

A consequence for higher-level geometry is that the residual divisor is transverse to the separating boundary near a general Weierstrass attachment: its restriction has a reduced simple zero, so its defining function and `s` form part of a regular parameter system. Formal DVR arcs can have arbitrary residual contact order at fixed smoothing thickness.

## 3. An unconditional arithmetic smooth genus-two test family

Fix `p=5`; set
\[
 F_0(x)=x(x-1)(x-2)(x-3)(x-4)
 =x^5-10x^4+35x^3-50x^2+24x.
\]
For `m>=1` define
\[
 F_m(x)=F_0(x)+5^{2m},\quad M_m:y^2=F_m(x),\quad P_m=(0,5^m).
\tag{3.1}
\]
The point lies on the curve and defines a section over `Z_5`. Modulo `5`, `F_m(x)=x^5-x` with derivative `-1`, so `M_m` is smooth over `Z_5`; its generic genus is two. The integral Hodge basis is `alpha=dx/y`, `beta=x dx/y`.

At `P_m`, `F_m'(0)=24` is a unit in `Z_5`. The smooth local coordinate is `y-5^m`. The derivation formula `dx/dy=2y/F'_m(x)` gives
\[
  \alpha =\frac2{F'_m(x)}dy,\qquad
  \beta=\frac{2x}{F'_m(x)}dy.
\]
In the bases `(alpha,beta)` and `(dy,\partial_y dy)` the **actual first-jet matrix** at the marked section is
\[
 J_m=\begin{pmatrix}
 1/12 & 0\\[2pt]
 25\cdot5^m/864 & 5^m/144
 \end{pmatrix}.
\tag{3.2}
\]
Since `12`, `144`, and `864` are `5`-adic units, the Smith factors are `1` and `5^m`. In particular:
\[
\boxed{\operatorname{coker}(\mathrm{ev}^1_{P_m})\simeq\mathbb Z_5/(5^m),\quad
 \operatorname{length}_{\mathbb Z_5}=m.}
\tag{3.3}
\]
The determinant is
\[
\det J_m=\frac{5^m}{1728}.
\tag{3.4}
\]
The polynomial discriminant of `F_0(x)+t` is exactly
\[
\operatorname{Disc}_x(F_0+t)=3125t^4-47500t^2+82944;
\]
with `t=5^(2m)` this is `4 mod 5`. Thus the rising jet length occurs at a **good-reduction prime** with no increase of nodal thickness or local number-field ramification.

### The archimedean family remains compact after scaling

Set `Q=5^m` and over the complex numbers change coordinates
\[
 x=Q^{2/5}X,\qquad y=QY.
\]
Then
\[
\widetilde M_m:\quad Y^2=\prod_{j=0}^4(X-jQ^{-2/5})+1,
\qquad \widetilde P_m=(0,1).
\tag{3.5}
\]
As `m -> infinity`, this is a smooth family converging to `Y^2=X^5+1` with marked point `(0,1)`, which is **not** Weierstrass. The forms transform as
\[
\alpha=Q^{-3/5}\frac{dX}{Y},\qquad
\beta=Q^{-1/5}\frac{X\,dX}{Y},\qquad
\mathsf{Wr}_{\rm old}=Q^{-4/5}\frac{(dX)^3}{Y^2}.
\]
The factor `Q^(-4/5)` appears in both the Wronskian and the determinant of the Hodge frame, so it cancels in the invariant section of the jet line (1.3). In any compatible smoothly varying intrinsic Hermitian metrics, the complex norm of this Wronskian section tends to a **finite, strictly positive** limit. This part uses only smooth-family compactness, not an analytic torsion estimate.

Thus deep local Weierstrass contact coexists with controlled intrinsic archimedean norm. What grows is the arithmetic height of the pointed object and/or its contributions at other finite places, not a forced degeneration of the complex normalized curve.

## 4. The precise arithmetic object that requires control

Let `K` be a number field, and suppose a family of smooth pointed genus-two curves `(M/S,P)` over an open arithmetic base carries the line
\[
\mathscr W=(P^*\omega)^{\otimes3}\otimes(\det f_*\omega)^{-1}
\]
with a specified integral extension across omitted finite primes and compatible Hermitian metrics. The canonical Wronskian section `w` gives the arithmetic degree ledger
\[
\widehat{\operatorname{deg}}(\overline{\mathscr W})
 =\sum_{v<\infty}\operatorname{ord}_v(w)\log Nv
 -\sum_{\sigma\mid\infty}\log\|w_\sigma\|,
\tag{4.1}
\]
with the usual normalization by `[K:Q]` and weights for complex embeddings. Any omitted bad places require explicit extension/correction terms; they cannot be treated as smooth by definition. From the line construction, its arithmetic class is
\[
 3\widehat\psi_P-\widehat\lambda_2
\]
**plus the metric and boundary corrections** appropriate to the chosen integral compactification. Formula (4.1) does not by itself bound the finite Wronskian contact.

For genus three, the relevant global residual divisor is
\[
\mathscr H_{\rm Petri}:=\operatorname{div}(\det\nu)-2D_1.
\]
Its restriction to the smooth separating boundary is the pointed Wronskian divisor, but contact of an arithmetic arc *beyond the smoothing thickness* is governed by the full residual Petri section, not by the boundary Wronskian alone. Therefore a general arithmetic BMY argument must control an **adelic height/proximity for the residual Petri divisor**, together with its intrinsic metric and the remaining discriminant/boundary terms. An estimate for the node thickness alone is impossible; a bound on the pointed Wronskian alone is also insufficient beyond the truncated depth in (2.4).

This is the real place where arithmetic information enters: the local normal form is geometrically complete, but positive intersection multiplicity with a residual divisor is a Diophantine proximity problem.

## 5. Lean-facing acceptance targets (without claiming new kernel certification)

The shared repository already has:

- `PetriWronskianBoundary.PrincipalParts`: actual coefficient-0/1 map and kernel/equivalence for power-series jets;
- `PetriWronskianBoundary.BoundaryPacket`: actual six-direction determinant with residual Wronskian;
- `PetriBoundaryGeneralization.LocalOrder`: formal-packet order `2 ord(s) + ord(Wr)` subject to geometric transfer;
- `PicardNodeWeierstrass`: completed node **domain** over complete local PIDs;
- `PicardCompletedIntegralClosure`: an actual `s^4` conductor annihilation theorem; normality and global completion-to-stalk geometry remain open.

The next useful producers, instead of another scalar identity, are:

1. `GenusTwoJet`: actual order-one principal-parts sheaf from the diagonal ideal; its determinant line `(P^*omega)^3 (det E)^(-1)` and first-jet evaluation map.
2. `ArithmeticJetExample`: identify the actual `Z_5` Hodge/jet frames of the displayed `M_m` and certify the cokernel `Z_5/(5^m)`; this is a genuine smooth-family/sheaf statement, beyond merely inserting the matrix as data.
3. `PetriBoundaryRestriction`: after instantiating the actual genus-three relative Hodge/Petri pushforwards, prove the sheaf ideal equality `(s,h)=(s,w)` and the truncated valuation theorem. Do not postulate geometric equality of the Petri determinant with the formal packet.
4. `ResidualPetriHeight`: connect the global residual line and its actual rational section to the repository's `MetrizedFractionalLine` degree and to the Deligne–Petri three-norm ledger, preserving the archimedean anomaly rather than setting it to zero.

**What is and is not closed:** The local jet computation and explicit smooth arithmetic example are unconditional traditional mathematics. The genus-three boundary ideal theorem requires the relative principal-parts/Petri realization already identified as open in Codex's reports. The general global arithmetic inequality remains unproved. No forbidden special modular/Petri theorem is imported.

## 6. Reproduction and sources

The companion checker verifies the actual polynomial expansion and discriminant, mod-5 smoothness, exact first-jet matrix, local Wronskian coefficient, and the truncated-contact valuation identity over thousands of integer cases, together with the exact rescaling exponents. The numerical checks are regressions only; the theorems above are proved using the geometric constructions and commutative-algebra identities.

General references: Stacks Project [differentials and conormal of diagonal](https://stacks.math.columbia.edu/tag/01UM), standard principal-parts exact sequence on a smooth morphism, relative duality/cohomology and base change. No Robin de Jong genus-three results.