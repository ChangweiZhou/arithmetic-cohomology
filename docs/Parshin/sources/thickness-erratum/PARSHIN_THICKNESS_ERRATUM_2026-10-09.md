# Parshin reduced-node vs thickness convention: source audit and Petri–Plücker erratum

**Date:** 2026-10-09. **Read-only repository audit:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`; recent head `9509e43ddbfe5` (Picard XLH). The two `Petri_branch` reports and previous assistant research notes were checked against Parshin's original article and de Jong (2018). **No Lean build or GitHub mutation was performed for this erratum.**

## 1. Source verdict: Parshin's formula (10) uses the contracted/reduced count

Primary: A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sb. 66 (1990), pp. 250–252, equations (5), (6), and (10). Direct PDF: <https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng>.

Parshin initially uses `delta_v` for the number of singular points of the fibre of a regular semistable surface. Immediately after formula (6) (printed p. 251), he distinguishes `delta'_v`, namely the number of singular points remaining after contraction of the `(-2)`-curves. Equation (10), printed p. 252, uses `delta'_v`, not `delta_v`. It includes archimedean terms, the base-field discriminant and an additive constant with variable coefficients. Parshin explicitly motivates (9)–(10) as analogues of the stronger geometric inequality (6).

In the local stable equation `xy=pi^m`, the stable special fibre contains **one** node (reduced count 1; stable surface may have an `A_{m-1}` total-space singularity), while the minimal regular semistable resolution has an exceptional chain with **m** nodes. The pullback of the moduli boundary divisor has order **m**. Thus these are different, and the source commits to the reduced/contracted count for the arithmetic conjecture.

For nonsplit nodes the exact global arithmetic interpretation must also retain residual degrees / splitting normalization. A simplified geometric node count presumes compatible conventions.

## 2. Freeze exact notation and the source-backed ledger

All quantities below are normalized by `d=[K:Q]`. For the stable dual graph with edge thicknesses `m_e`:

- `D_i := d^{-1} sum_{v<infty} sum_{e of type i} m_e log Nv`, `D=D_0+D_1`: weighted moduli boundary degree; equivalently regular-resolution node total (in compatible normalization).
- `R := d^{-1} sum_{v<infty} (# geometric nodes of stable fibre) log Nv`: contracted/reduced node cost, interpreted with residue-field qualifications.
- `I := d^{-1} sum_{v<infty} length(coker Petri)_v log Nv`: Horikawa index.
- `H := d^{-1} sum_{v<infty} mult_v(s^* Hbar_3) log Nv`: finite hyperelliptic divisor contact.
- `delta_inf := d^{-1} sum_sigma delta_F(C_sigma)` and `S_chi := d^{-1} sum_sigma log ||chi'_18(C_sigma)||_Hdg`.
- `W := d^{-1} <omega_bar,omega_bar>`: the ordinary Arakelov canonical self-intersection in the same Noether metric convention; do not replace this by the admissible pairing without its graph epsilon corrections.

Robin de Jong, *On the height of Gross–Schoen cycles in genus three*, Res. Number Theory 4 (2018), <https://link.springer.com/article/10.1007/s40993-018-0131-0>:

- **Proposition 9.2 (fully proved):** `div(chi'_18)=2 div(Petri determinant)+2 Delta` on the compactified genus-three moduli stack.
- **Proposition 9.3 (fully proved):** `ord_v(chi'_18)=2 Ind_v+2 sum_e m_e` on each trait.
- **Proposition 9.4:** `Ind_v >= h(Gamma_v)+2 delta_{1,v}`; `delta_{1,v}` is a **weighted** separating-boundary degree.
- **Proposition 9.6 (published with a proof sketch):** `Ind_v=mult_v(Hbar_3)+2 delta_{1,v}`. It cites boundary Fourier expansions; it is an external mathematical theorem, **not** a fully internally formalized local proof. The classical relation `[Hbar_3]=9 lambda-delta_0-3 delta_1` is established, not an unverified guess.

With `h_F` the normalized stable Faltings height, de Jong's height formula and arithmetic Noether are

```
18 h_F = 2 I+2 D-S_chi
12 h_F = W+D+delta_inf-12 log(2 pi)   [genus 3, stated metric convention].
```

Define `Psi=delta_inf+S_chi/6-3 log(2 pi)`. Algebraically:

```
W-3(D+delta_inf) = 4 I/3 -8 D/3 -4 Psi.                    (T)
W-3(R+delta_inf) = 4 I/3 -8 D/3 +3(D-R) -4 Psi.          (R)
```

Using de Jong Prop. 9.6 (as a cited external proposition) to write `I=H+2D_1` gives

```
W-3(D+delta_inf) = 4 H/3 -8 D_0/3 -4 Psi.
W-3(R+delta_inf) = 4 H/3 -8 D_0/3 +3(D-R) -4 Psi.
```

**Correction:** the positive `3(D-R)` term was absent from our thick-node "success" discussion. It is not a local Petri-index error: it is the difference between the two *targets*.

## 3. The K4 thick-node regression

For the double-conic pencil `(a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0` at an odd good-characteristic prime `q>=7` with `3a+1=0 mod q` and smoothing order `k=v_q(3a+1)`, assume the reported scheme-level identification: the stable fibre is the four-line `K_4` configuration, with **six nonseparating nodes, each of thickness k**, and the actual Petri map remains an integral isomorphism. Then

```
I_q=0, D_{0,q}=6k log Nq, D_{1,q}=0, R_q=6 log Nq.
```

Its contribution to the **finite part** of the thickness ledger (T) is `-16k log Nq`; to the reduced ledger (R) it is

```
[-16k +18(k-1)] log Nq = (2k-18) log Nq.
```

This is positive when `k>9`, **before** summing the global archimedean and other-prime terms. It is **not** an unconditional lower bound on the complete arithmetic defect and is **not** a counterexample. At the fixed `q`-local place the Petri index and packet content can vanish even though the difference between the reduced and full boundary grows linearly in k.

Thus the original Petri_branch_2 claim "unit minors, locally zero evaluation cost" is compatible with the algebra, but the inference "no unavoidable positive k-dependent term for the reduced Parshin defect" was unwarranted. In addition, the claimed local net `9 E_q - D_{0,q}` being `-6k` is an auxiliary **witness bound**, not the exact modular/Noether finite term `-16k`.

## 4. Correct the next acceptance gate — two different routes

**Horikawa / modular route.** To prove the coefficient-3 reduced inequality `W<=3(R+delta_inf)+4 c_2 d(K)+c_3`, equation (R) is equivalent (with consistent constants) to

```
I <= -(1/4) D + (9/4) R + 3 Psi + 3 c_2 d(K) + (3/4) c_3.
```

There is **no** generic rule allowing one to drop the negative `-D/4` term. A bound on the finite hyperelliptic contact alone need not imply this. The mathematical obstacle includes conductor/radical versus full boundary multiplicity.

**Direct multipoint Hodge-height route.** The previously proved comparison `h_F <= E - (g/2)log(pi)` and Noether imply a bound of the shape

```
W-3(R+delta_inf) <= 12 E-D-3 R-4 delta_inf + C_g.
```

Hence a **sufficient** witness theorem would bound the globally selected correlated cost by

```
12 E <= D+3R+4 delta_inf+4 c_2 d(K)+C.
```

This route is not logically ruled out by the K4 calculation. But local primitive minors **do not establish** the bound for global `E`: they do not control differential orders, change-of-lattice scalars, auxiliary field discriminants or Hermitian transition costs. The witness must be globally legal, with the same determinant section at every place.

**New stop condition:** reject a proposed proof of reduced Parshin only if the **complete globally normalized** signed cost fails the required bound, not merely because a local thick node has a k-dependent contribution. Conversely, never label a local unit-minor calculation as closing the reduced-conductor challenge.

## 5. Residue-duality clarification from the trace-duality iteration

Let `A=R[y]/(f)` for a monic separable polynomial of degree n. The coefficient-of-`y^(n-1)` functional yields a **perfect R-pairing** even at ramified fibres. Over the fraction field it equals the trace-residue functional

```
tau(g) = Tr_{A_K/K}(g/f'(y)).
```

The different/codifferent factor `1/f'(y)` is essential. In particular, a unimodular residue pairing is **not** proof that the original trace evaluation and `d pi` contribute zero ramification cost. Ramification is relocated to the differential/trivialization; it does not disappear from the global adelic degree. For `f=y^2-p^m`, the trace Gram determinant is `4p^m`, while the residue Gram determinant is `-1`.

This corrects any literal reading of the earlier statement that residue duality "eliminates" parasitic evaluation primes: it eliminates a *basis artifact* in a suitable duality, but the full geometric witness still needs the codifferent and metric correction.

## 6. Orbifold correction and what to update

Parshin's original equation (4) is of the form `c_1^2(V)<=3(c_2(V)-sum(chi(E_i)-beta_i))`. For an `A_{m-1}` resolution, `chi(E_i)=m` and `beta_i=1/m`, giving **`3(m-1/m)` inside the total correction**. The informal formula with only `sum(m-1/m)` subtracted *outside* the prefactor 3 is not this formula.

Recommended repo-file corrections, without modifying the repo here:

1. `docs/Parshin/PETRI_BRANCH_2_2026-10-09.txt` and archived `NEXT_GATE.md`: distinguish the local packet content success from the unresolved `3(D-R)` target; include the K4 coefficient `(2k-18) log Nq` explicitly.
2. `docs/Parshin/PETRI_BRANCH_2026-10-09.txt` and any `TRACE_DUALITY` report: keep the codifferent and derivative contribution; distinguish abstract quotient evaluations from geometric evaluation into a relative dualizing sheaf.
3. All BMY ledger modules and manuscripts: use separate names `D_thick`, `R_contracted`, `delta_F_arch`, `Ind_Petri`, `H_hyp`; quote Parshin (10) as **contracted/reduced**, while de Jong 9.3 and Noether use **weighted** boundary.
4. Preserve de Jong 9.3 as the rigorous modular identity. Cite 9.6 as a published statement with a sketched proof and keep its local geometric comparison explicit in Lean.

**Research verdict:** The fundamental Petri–Plücker and multipoint algebra remains valid; the target interpretation and the asserted removal of thickness costs do not. In the original Parshin (10), radical/conductor-versus-thickness is an intrinsic unsolved arithmetic difficulty, not a definitional nuisance.
