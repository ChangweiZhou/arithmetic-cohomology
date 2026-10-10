# XL-B — A tame stable-model producer for the genus-three Picard pencil

**Research date:** 2026-10-09  
**Family:** `C_t : y^3 = x^4 + x + t`  
**Purpose:** discharge Stage XL-B (generic double-root geometric stable reduction) before advancing to arithmetic comparisons.  
**Verification boundary:** the coordinate identities and residue-field stress checks are executable and passed; the global gluing/normalization theorem below is a paper proof, **not a Lean-kernel theorem**. No metric or Faltings-height result is claimed.

## Main theorem (local tame stable reduction)

Let `K` be a complete discretely valued characteristic-zero field with finite residue characteristic `p>=5`, with valuation `v_K(pi)=1`. Let `t` be integral, and put

`f_t(x)=x^4+x+t`, `Delta_t=256t^3-27`, `k=v_K(Delta_t)>0`.

Then, after an unramified residue-field enlargement and a tame extension `L/K` of ramification index

`e=6/gcd(6,k)`, 

`C_t` admits a **proper stable model** over `O_L` with geometrically reduced special fibre consisting of exactly two smooth irreducible components of genera 2 and 1, intersecting transversely at exactly one node. The completed local ring of the total model at this node is

`O_L[[U,V]]/(U V - s)`

for `s in O_L` with `s^6=d`, where `v_K(d)=k`. Hence the unique stable-node thickness is `n=v_L(s)=e k/6`. The normalized geometric length is `n/e=k/6`. Conversely any field on which the geometric stable model descends with integral nodal smoothing orders must have ramification divisible by `6/gcd(6,k)`. (An additional unramified extension may be needed to split the branch points and eliminate tame unit twists.)

For the thickness-weighted stable discriminant **as defined in the project**,

`D_p^st(C_t) = (k/6) log p` **when K=Q_p and k=v_p(Delta_t)**. Over a general already ramified base `K/Q_p`, convert using `v_K(p)=e(K/Q_p)`, so the Q_p-normalized thickness is `k/(6 e(K/Q_p))`.

Do not identify this term with the reduced node count, the Artin conductor, or the discriminant of the plane quartic.

### Proof 1: the cluster has exactly one double root

Over an algebraic closure of the residue field, `f'_t(x)=4x^3+1` and `f''_t(x)=12x^2`. A triple root would force `x=0` and `f'_t(0)=1`, a contradiction. Two distinct double roots would imply `f_t=(x-a)^2(x-b)^2`, and the zero cubic coefficient gives `a+b=0`, so the linear coefficient would be zero, whereas it equals 1. Therefore the special fibre of the *branch polynomial* has exactly one ordinary double root and two simple roots whenever `p|Delta_t`.

Over a finite unramified extension, Hensel factorization gives

`f_t(x) = ((x-r)^2-d) h(x)`, `h` monic quadratic,

where `h(r)` and `Disc(h)` are units and `v_K(d)>0`; set `z=x-r`. Indeed for `h(z+r)=z^2+alpha*z+beta`,

`Disc(f_t)=4 d (alpha^2-4 beta) ((beta+d)^2-alpha^2*d)^2`.

Both factors besides `4d` are units, so `v_K(d)=v_K(Delta_t)=k`.

### Proof 2: an extension with the exact required ramification

Write `d=pi^k u` with `u` a unit. Since `p>=5`, every residue-field unit becomes a sixth power after a finite unramified extension and lifts to an actual sixth power by Hensel's lemma. Let `g=gcd(k,6)`, `e=6/g`, `n=k/g`. After adjoining `pi^(1/e)`, which is tame, define `s=u^(1/6) pi^(k/6)`. Then `s^6=d`, `v_L(s)=n`, and `e` is minimal for the necessary divisibility `6 | e*k`.

An additional unramified extension can make `h(r)` a cube and split the two simple branch points; neither alters `e` or the normalized length.

### Proof 3: a proper base model separating the branch sections

Blow up the 5-pointed projective branch line `P^1_{O_L}` along `(z,s^3)` at the colliding branch point. The two relevant affine charts are

- **Tail**: `z=s^3 X`;
- **Main/node**: `z q=s^3`, equivalently `q=s^3/z`.

The resulting model has two copies of `P^1` in its special fibre joined in one node. The two colliding sections `z=±s^3` become `X=±1` on the tail; the other two finite sections and infinity stay on the main component. The base smoothing equation has exponent `3*v_L(s)`.

Take the **normalization in the function field** of the cyclic triple cover. Since the base model is excellent and proper, the normalization is finite and proper. We analyze its special fibres and its only possible singularity next.

### Proof 4: smooth elliptic tail and smooth genus-two main component

On the tail, put `y=s^2Y`. The finite normalization has the equation

`Y^3=(X^2-1)h(r+s^3X)`.

At `s=0` this is `Y^3=(X^2-1)h(r)`, a smooth curve after projective completion. Over the geometric residue field it is isomorphic to `Y^3=X^2-1`. Its degree-three map to `P^1_X` has three totally ramified points: `X=+1`, `X=-1`, and infinity. The tame Riemann–Hurwitz formula is `2g-2=-6+3*2=0`, hence `g=1`.

On the main component, reducing before normalization gives `y^3=z^2 h(r+z)`. Its **normalization** is a degree-three cover of `P^1_z`, with four totally ramified points: `z=0` (order 2), the two simple roots of `h`, and infinity (pole order 4). Riemann–Hurwitz gives `2g-2=-6+4*2=2`, hence `g=2`. Its local normalization at `z=0` is computed in Proof 5; away from this point, standard tame Kummer charts show smoothness.

Both components are geometrically connected (their Kummer defining functions are not cubes), appear with multiplicity one, and are stable with one attaching node. There are no further geometric irreducible components because the finite cover over each base-component generic point is connected.

### Proof 5: an explicit local normalization, not a stipulated graph

Near the base node `z=q=0`, `h(r+z)` is a unit. Extract its cube root in the completed local ring (after an unramified extension) and replace `y` by `y'` to obtain

`(y')^3=z^2-s^6`,  `zq=s^3`.

Set `A=1-q^2` and introduce coordinates `U,V` by

`z=A U^3`,  `y'=A U^2`,  `UV=s`,  `V^3=q A`.

These satisfy BOTH the base and cover equations **identically**, as may be checked by

`z q-(UV)^3 = -U^3 (V^3-qA)`

and

`(y')^3-z^2+(UV)^6 = U^6 (V^3-qA)(V^3+qA)`.

The local extension obtained by adjoining `U,V` is finite and generically the original cover: away from the node, `U=z/y'` and `V=s/U`, recovering the generic function field. The local equations are

`UV=s`,  `V^3-q(1-q^2)=0`.

The derivative of the second equation with respect to `q` at `q=V=0` is `-1`, a unit. The formal implicit-function theorem eliminates `q`; therefore the completed local ring is

`O_L[[U,V]]/(UV-s)`.

The ring is normal (regular for `v_L(s)=1`, a normal `A_(n-1)` surface singularity otherwise), so it equals the completed local normalization of the cover at the node. This is a nodal **stable** model even if the total space is not regular for thickness `n>1`. Resolving that singularity inserts a rational chain into a **regular semistable** model; contraction restores the stable node of thickness `n`.

One may see the gluing directly: on the elliptic-tail overlap, `q=1/X` and `V=Y/X`. The equation `V^3=q(1-q^2)` becomes `Y^3=X^2-1`. On the main branch, `q=V=0`, so `z=U^3`, `y'=U^2`, exactly the cusp-normalization parametrization. Thus the same chart attaches one genus-one tail to one genus-two main component at one node.

All other points of the normalized cover are smooth, as the branch sections are separated and residue characteristic is prime to 3. The normalization is therefore a proper stable model. Its special fibre has arithmetic genus `2+1=3` as required.

### Proof 6: normalized thickness and minimal tame index

The smoothing parameter in the completed local ring is precisely `s`. Thus its integral thickness over `O_L` is `v_L(s)=e k/6`. The geometric length normalized back to the original `K` is `k/6` and is independent of further ramification by uniqueness of the stable model and scaling of nodal smoothing valuations. If a different field `L'/K` admitted stable reduction, its node thickness would be `e(L'/K)*k/6`, necessarily integral. Hence `6|e(L'/K)*k`, proving the minimal divisibility. The extension in Proof 2 realizes the minimum up to unramified enlargement.

## Exact computational receipts

The accompanying `verify_xlb.py` verifies:

1. `Disc_x(x^4+x+t)=256*t^3-27`.
2. The quadratic-cluster discriminant factorization and its resultant identity.
3. Both node-chart polynomial identities above.
4. Formal étaleness `d_q(V^3-q(1-q^2))|_(0,0)=-1`.
5. Recovery of `Y^3=X^2-1` from the node chart and of `y'^3=z^2` from main normalization.
6. Riemann–Hurwitz genus arithmetic for the genus-one and genus-two components.
7. For every prime `5<=p<=250` and every residue `t mod p`, an exhaustive test of the singular cases for uniqueness of the double root.
8. Explicit `p=5` specializations with discriminant valuations `k=1,...,6`, demonstrating required tame indices `6,3,2,3,6,1`.

These are exact symbolic and finite modular computations. They are **not** a computer-assisted proof that a globally normalized cover exists and has the claimed chart; that step uses the normalization/gluing argument written above.

## Certification status and immediate next tasks

- **Paper-level XL-B:** complete conditional only on standard Hensel factorization, finite normalization, tame Kummer smoothness, and stable-model uniqueness; all explicit local equations supplied.
- **Executable XL-B algebra:** passed by independent exact CAS identities and exhaustive moderate finite-field tests.
- **Lean XL-B:** not yet established. No `lake build` or recursive axiom audit was run here. A kernel proof of the polynomial identities alone must not be called a certified global stable model.
- **XL-C:** connect the actual normalized ring `O_L[[U,V]]/(UV-s)` to the repository's definition of `D_p^st`; in particular distinguish one edge of normalized length `k/6` from one reduced node.
- **XL-D:** construct `f_*omega` and its determinant on the actual normalized family, including the `s`-factor in the Hodge frame. The local calculation is not a substitute for the global Hodge line.
- **Wild prime 3:** explicitly excluded from XL-B and still open for the claimed uniform arithmetic comparison.

The code and receipt are in this directory; the connected GitHub `codex/parshin-ramification` branch had advanced beyond iteration XXXIX to an unrelated XLII package at the time of this report. Avoid overwriting concurrent branch work.

## Main references

- I. Bouw, A. Koutsianas, J. Sijsling, S. Wewers, *Conductor and discriminant of Picard curves*, Journal of the London Mathematical Society 102 (2020), 368–404: https://doi.org/10.1112/jlms.12323
- M. Börner, I. Bouw, S. Wewers, *Picard curves with small conductor*, arXiv:1701.01986: https://arxiv.org/abs/1701.01986
- Stacks Project, *Semistable reduction* and *Models*: https://stacks.math.columbia.edu/download/models.pdf
