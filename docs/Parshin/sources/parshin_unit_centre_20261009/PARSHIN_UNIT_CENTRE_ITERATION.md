# Parshin--Petri iteration: a unit-centre projection over the entire arithmetic base

**Date:** 9 October 2026. **Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, branch [`codex/parshin-ramification`](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-ramification), checked at [`41507b0c388457`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/41507b0c388457). **Status:** a new, unconditional geometric/algebraic packet for the **plane model** and an exact archimedean degeneration calculation. The identities were independently verified with SymPy. **Not yet an addition to GitHub or a Lean-kernel proof. Not a conductor inequality.**

## 0. Research decision

The earlier `Petri_branch`, `Petri_branch_2`, and `PetriTraceDuality` packages proved maximal-minor identities, primitive evaluations for special projections, and perfect monogenic residue pairing. `ThicknessErratum` correctly separated the full node-thickness budget `D` from the reduced/contracted-node budget `R`; the difference `3(D-R)` remains in Parshin's original reduced target. These are valuable algebraic checkpoints, **not** the missing global signed height estimate.

The projection-selection problem can now be **closed for this plane family**: there is one degree-four map and one *globally primitive* degree-twelve evaluation packet over the fixed quadratic ring `Z[ζ6]`, with no localization at `a`, `2a+1`, or even 2 and 3. The price is visible at infinity: the centre belongs to the limiting quartic (at a smooth point), and the auxiliary fibre discriminants have degree six in `a`. The next task is therefore the **stable Hodge/Petri lattice and Hermitian comparison**, not more candidate evaluation points.

## 1. The universal integral family

Let `ρ` be a primitive sixth root of unity:

\[
\rho^2-\rho+1=0,\quad \rho^3=-1,\quad
\rho-1=\rho^2\in\mathbb Z[\rho]^\times.
\]

Let `R=Z[ρ,A]` and set

\[
Q=XZ-Y^2,\qquad G=X^4+Y^4+Z^4,\qquad
\mathcal C_A: F_A=Q^2+A(Q^2+G)=0\subset\mathbb P^2_R.
\]

For each integer specialization `A=a=5^{2m}`, this is the original double-conic family `(a+1)Q²+aG=0`. Consider

\[
P=[\rho:0:1],\qquad
T=X-\rho Z,\quad U=Y,\quad V=Z,
\qquad\pi=[U:T].
\]

### Theorem 1 (one finite-flat map without exceptional projection primes)

1. The fixed centre is disjoint from the family **over every fibre of** `Spec R`:
   \[
     \boxed{F_A(P)=\rho^2\in R^\times.}
   \]
2. The map `π:C_A → P¹_R` is **finite locally free of degree four**.
3. The three base sections `b=U/T=0,1,ρ` are pairwise disjoint over *all* of `R`. Their inverse images define an effective Cartier divisor
   \[
   D=\pi^{-1}([0]+[1]+[\rho])
   \]
   whose structure sheaf is a free `R`-module of rank 12. It is a divisor on the possibly singular/nonreduced **plane family**, not automatically on its stable replacement.

**Proof.** At `P`, `Q(P)=ρ`, `G(P)=ρ⁴+1=-ρ²`. Hence

\[
F_A(P)=(A+1)\rho^2+A(-\rho^2)=\rho^2.
\]

On `T=1`, write `(X,Y,Z)=(1+ρz,b,z)`. Define

\[
g_{A,b}(z)=\rho^{-2}F_A(1+\rho z,b,z).
\]

The coefficient of `z⁴` is `ρ⁻²F_A(ρ,0,1)=1`, independently of `A,b`. Thus each fibre is the finite free algebra `R[z]/(g_{A,b})` with basis `(1,z,z²,z³)`. On the complementary chart `U=1`, use `(X,Y,Z)=(c+ρz,1,z)`; its defining quartic is also monic after dividing by `ρ²`. These two charts cover `P¹_R`, establishing finite local freeness of rank four. The three differences `1`, `ρ`, and `ρ-1=ρ²` are units. Therefore the base sections and their pullbacks are disjoint, and the resulting product of three monic quotient algebras is free of rank twelve. Flat pullback of the three Cartier sections gives the Cartier statement. **QED.**

### Theorem 2 (globally primitive canonical and quadratic evaluations)

By projective quartic adjunction, `ω_{C_A/R} ≅ O_{C_A}(1)` as the dualizing line of the **plane model**. For `n=1,2`, the hypersurface sequence and `H¹(P²_R,O(k))=0` identify

\[
H^0(\mathcal C_A,O(1))=R\langle T,U,V\rangle,
\quad H^0(\mathcal C_A,O(2))=
R\langle T^2,TU,U^2,TV,UV,V^2\rangle.
\]

Trivialize `O(n)` on `D` by `T^n`. For the fibre `b`, its evaluations in the power basis of `R[z]/(g_{A,b})` are

\[
E_1(b)=\begin{pmatrix}1&b&0\\0&0&1\\0&0&0\\0&0&0\end{pmatrix},\qquad
E_2(b)=\begin{pmatrix}
1&b&b^2&0&0&0\\0&0&0&1&b&0\\0&0&0&0&0&1\\0&0&0&0&0&0
\end{pmatrix}.
\]

Stack the three blocks for `b=0,1,ρ`. For `E₁` select the constant rows from `0,1` and the `z` row from `0`. For `E₂` select the constant rows from `0,1,ρ`, the `z` rows from `0,1`, and the `z²` row from `0`. Their determinants are exactly

\[
\boxed{\det E_1^{\mathrm{sel}}=1,\qquad
\det E_2^{\mathrm{sel}}=\rho(\rho-1)=\rho^3=-1.}
\]

In particular both maps are **split injections** of free `R`-modules and their full maximal-minor/Fitting-content ideals equal `R` at *every prime*, including 2, 3, 5 and any auxiliary fibre-ramification prime. No assumption that the finite fibres are étale is needed. This is a conclusion about the evaluation of the **plane-model** line bundles; it does not identify the actual stable integral Hodge/bicanonical lattices at 5.

## 2. The archimedean price is forced, not optional

Set `F_∞=Q²+G`. The fixed centre lies on the limiting quartic:

\[
F_\infty(P)=0,
\qquad \partial_X F_\infty(P)=2(\rho-2)\ne0.
\]

The following observation explains why a globally unit-valued projection is not automatically a cheap global arithmetic witness.

### Proposition 3 (unit-centre/limiting-fibre obstruction)

Fix a point \(P'\) with integral homogeneous coordinates in the imaginary quadratic ring \(\mathcal O=\mathbb Z[\rho]\). Suppose \(F_{5^{2m}}(P')\) is a unit of \(\mathcal O\) for infinitely many positive integers \(m\). Then \(F_\infty(P')=0\).

**Proof.** Write \(F_a(P')=Q(P')^2+aF_\infty(P')\). Every unit of \(\mathbb Z[\rho]\) has complex absolute value one. If \(F_\infty(P')\ne0\), the absolute value of this expression tends to infinity along \(a=5^{2m}\), a contradiction. **QED.**

Thus *every fixed integral centre whose defining value stays a unit* must lie on the limiting quartic. Our selected centre is smooth on that quartic, so the limiting projection has a base point. In any fixed finite fibre of the family, one point approaches that centre as `a→∞`.

More precisely, for `b=0,1,ρ`, write `H_b(z)=F_∞(1+ρz,b,z)`. `H_b` is cubic with leading coefficient

\[
h=2(\rho-2)\ne0.
\]

The quartic `g_{a,b}(z)` has coefficients

\[
[z^4]g_{a,b}=1,\qquad
[z^3](\rho^2g_{a,b})=2(\rho-2)a+2\rho.
\]

The scaled equation `a^{-4} F_a(1+ρ a w,b,a w)=0` tends to

\[
w^3\bigl(\rho^2w+2(\rho-2)\bigr)=0.
\]

The nonzero limiting root is simple. Hence one root has the rigorous asymptotic

\[
\boxed{z_{\mathrm{esc}}(a)=-\frac{2(\rho-2)}{\rho^2}\,a+O(1).}
\]

The remaining three roots stay bounded because the limiting cubic has degree three. In fact, the three cubic discriminants are nonzero:

| Base fibre `b` | `Disc_z(H_b)` | coefficient of `a⁶` in `Disc_z(g_{a,b})` |
|---|---|---|
| `0` | `12ρ` | `144` |
| `1` | `36(71ρ−29)` | `432(42+29ρ)` |
| `ρ` | `−720ρ` | `−8640` |

These are exact polynomial identities over `Z[ρ]`; the verifier checks the *actual quartic discriminants*. Therefore

\[
\boxed{\log|\operatorname{Disc}(g_{a,b})|=6\log a+O(1)}
\quad (a\to+\infty),
\]

for each of the three chosen fibres. The product of the three fibre discriminants has archimedean log size `18 log a+O(1)`. Equivalently the Vandermonde volume factor grows on the scale `9 log a`. These are **auxiliary fibre discriminants**, not stable boundary or conductor invariants.

**Interpretation.** The global integral packet is primitive, but its geometric complex evaluation metric is not constant. The fixed basis `(1,z,z²,z³)` becomes increasingly ill-conditioned in the splitting-point metric as a root escapes to infinity. The coefficient/residue pairing stays unimodular precisely by transferring the price into the trace/different and metric comparison. One must retain this archimedean/codifferent transition in the global height calculation.

## 3. What the new packet does NOT establish

The plane model is not stable at `a=0`. After taking `s²=-a/(a+1)` near the prime 5, the expected smooth weighted model has equations `Q=sW`, `W²=G`. At its hyperelliptic special fibre the bicanonical lattice contains the extra generator `W`; the plane quadratic span has relation `Q=sW`, producing a Petri cokernel of length `v_5(s)` once the stable/cohomological identification is made. This is compatible with our globally unimodular **plane** evaluation matrices. In fact it proves that further plane-model minors alone cannot see the intrinsic stable Petri index.

For the original reduced-node Parshin target, retain the notations `D` (thickness), `R` (contracted node count), `I` (Horikawa index) and the metric correction `Ψ`. The repo's `ThicknessErratum` correctly gives the conditional arithmetic ledger

\[
W-3(R+\delta_\infty)=\frac43 I-\frac83D+3(D-R)-4\Psi.
\]

The direct multipoint witness \(h_F\le\mathcal E-\frac32\log\pi\) and arithmetic Noether would yield the desired coefficient-three reduced inequality **if one could prove**, with consistent normalizations and field charges,

\[
\boxed{12\mathcal E\le D+3R+4\delta_\infty
+\text{field-discriminant and fixed terms}.}
\]

The new unit-centre projection supplies a genuine fixed algebraic packet for constructing `\mathcal E`. Its unit minors **do not imply** this signed inequality. The other geometric model corrections, the dualizing adjunction under stable replacement, the 5-adic Hodge/Petri transition, and the complex Hermitian norms still need a common comparison map.

## 4. The next single acceptance gate

**Do not add evaluation fibres or switch projection centres.** Use `π=[Y:X−ρ Z]` and the same global 12-point `D` everywhere. The next theorem must produce a single isomorphism of metrized determinant lines comparing:

1. the canonical/bicanonical **plane** evaluation determinants (now proved primitive),
2. the **stable** dualizing determinant and the 5-adic weighted-double-conic transition,
3. the geometric finite-fibre residue/codifferent determinant,
4. the archimedean evaluation quotient norm, retaining the escaping-root contribution.

Then compute the *signed* total witness cost and compare it with `D+3R+4δ∞`. If the remaining coefficient of a high node thickness is positive after all transports, document that obstruction instead of naming a conditional consumer a proof of reduced BMY.

### Explicit Lean follow-up targets

- `unitCentre_value`: `F_A(ρ,0,1)=ρ²`, and prove `IsUnit` in the Eisenstein integers.
- `unitCentre_finiteFlat`: both local quartic fibre rings are monic of degree four and glue to a finite flat projection.
- `unitCentre_packet`: actual line-bundle evaluations of `O(1)`/`O(2)` on the finite Cartier pullback divisor; the two selected minors equal `1` and `−1`.
- `unitCentre_stableAdapter`: identify the plane and weighted stable Hodge/bicanonical lattices at `a=5^{2m}` and compute the Petri index without assuming the desired height inequality.
- `unitCentre_archMetric`: compare the coefficient residue metric with the geometric fibre norm and prove the escaping-root asymptotic in one coherent determinant degree.

## Verification and provenance

The adjacent `verify_unit_centre.py` executes exact reduction in `Z[ρ]`, checks both projection charts, all row-minor identities, the smoothness at the centre of the limiting quartic, the scaled escaping-root polynomial and all three degree-six discriminant leading coefficients. Run:

```bash
python verify_unit_centre.py
```

The accompanying JSON receipt reports `PASS`. **No Lean build or GitHub write was performed in this iteration.** The existing repository audits remain valid within their stated scopes; no global reduced-conductor theorem is claimed.
