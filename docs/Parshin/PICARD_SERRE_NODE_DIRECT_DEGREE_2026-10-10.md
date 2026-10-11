# Picard–Parshin: Serre normality, finite normalization and direct Deligne degree
**Independent proof iteration:** 2026-10-10.  
**Input branch:** `codex/parshin-ramification@a7f8a7c76662e621e329406a50eeabf920224e2a`.  
**Scope:** a *mathematical proof*, using named standard commutative-algebra/geometry theorems, and an exact Lean implementation boundary. **Not a new Lean kernel certificate.** No Robin de Jong special genus-three modular-form/Petri-divisor result is used.

## 1. A1: unconditional normality of the actual formal node

**Proposition 1 (all thicknesses, all residue characteristics).** Let `R` be a DVR with uniformizer `pi` (not necessarily equicharacteristic or complete). Let `s=unit*pi^n`, `n>=1`, and set

```text
P := R[[U,V]]
f := U*V - s
T := P/(f).
```

Then `T` is a two-dimensional, Noetherian **normal local domain**, flat over `R`. Its special fibre is `k[[U,V]]/(UV)`. It is regular at the closed point iff `n=1`. For every `n` it is regular on the punctured spectrum, even if the residue characteristic divides `n`.

**Proof, with no unstated domain assumption.**

1. The DVR `R` is a one-dimensional regular local ring. Thus `P` is a three-dimensional regular local ring with maximal ideal `m=(pi,U,V)`. The element `f` is a **nonzero** element of the domain `P` and hence a nonzerodivisor. Therefore `T=P/(f)` is a two-dimensional Cohen–Macaulay local ring (a hypersurface), hence satisfies Serre `S_2`.
2. Let `p` be a nonmaximal prime of `T` and `q` its inverse image in `P`. It is impossible that both `U,V` belong to `q`: the equation gives `s=UV` modulo `f`, hence `pi^n in q` and therefore `pi in q`, forcing `q=m` and `p` maximal.
3. Suppose `U notin q`. Let `D=partial/partial V`, the continuous `R`-linear derivation of `P`. If `f in (qP_q)^2`, the Leibniz rule gives `D(f) in qP_q`, since `D(q^2) subset q`. But `D(f)=U` is a unit in `P_q`. This is a contradiction. If `V notin q`, use `partial/partial U`, whose value on `f` is `V`. Thus in either case `f notin (qP_q)^2`.
4. `P_q` is a regular local ring. A nonzero element of its maximal ideal not lying in its square belongs to a regular system of parameters, so `P_q/(f)=T_p` is regular. Every prime of height at most one in the two-dimensional local ring `T` is nonmaximal, hence `T` satisfies `R_1`.
5. By Serre's normality theorem for Noetherian rings, `R_1+S_2` makes `T` a normal ring. Since it is local, it is an integral domain. **Flatness requires a separate check that `R -> T` is injective.** In `P/pi P ~= k[[U,V]]`, the reduction of `f` is `UV`, a nonzerodivisor. If `pi*a=f*b` in `P`, reduction modulo `pi` gives `UV*bar(b)=0`, so `b=pi*b1`. Cancelling `pi` in the domain `P` yields `a=f*b1`. Hence multiplication by `pi` on `T` is injective. Also `T/pi T ~= k[[U,V]]/(UV) != 0`; consequently `R -> T` is injective. `T` is torsion-free over the DVR `R` and therefore flat.
6. If `n=1`, then `f=-unit*pi+UV` does not belong to `m^2`: `T` is regular also at its closed point. If `n>1`, then `f in m^2`, so the embedding dimension of `T` is 3 while its dimension is 2; its closed point is singular. Reduction modulo `pi` yields `k[[U,V]]/(UV)` regardless of `n`.

This proof avoids an often-dangerous use of the Jacobian criterion *relative to the DVR at the singular closed point*. The actual claim is `R_1`, not that `T` is everywhere regular or smooth over `R`. It also does not use a cyclic group whose order must be invertible in `R`.

**Lean status.** `PicardNodeWeierstrass.Completeness.completed_node_domain_complete_local_pid` already proves `IsDomain (SeriesNode s)` with explicit assumptions. Proposition 1 additionally requires the `IsIntegrallyClosed` producer: `P` regular/Noetherian, hypersurface `S_2`, localized derivations and regular-local quotient, followed by Serre `R_1+S_2`. This final package is *not* proved by the existing source. The alternate path via `PicardInvariantNormalization.GradedNormality.zeroSubring_normal` still needs the actual thickness-`n` internal grading and zero-part ring equivalence; the general zero-part lemma itself is already checked.

## 2. From the normal node to the actual completed cubic normalization

At a tame double-root collision, after a suitable unramified extension, put

```text
B0 := R[[z,q]]/(z*q - s^3)
C  := (1-q^2)*H(z)    (C(0,0)=beta in R^times)
A0 := B0[y]/(y^3 - z^2*C).
```

Here `C` is a unit **in this completed node neighborhood only**. For residue characteristic `p>=5`, Hensel gives a unit cube root `gamma^3=C` after a finite unramified extension. Define a homomorphism

```text
phi : A0 -> T
z |-> U^3,  q |-> V^3,  y |-> gamma*U^2,  U*V=s.
```

**Proposition 2 (completed integral closure).** Under these hypotheses `phi` identifies `T` with the integral closure of `A0` in its fraction field.

**Proof.** The homomorphism is well-defined: `zq=(UV)^3=s^3` and `y^3=gamma^3 U^6=z^2 C`. The map `B0 -> T` is injective by the actual completed cube-base retraction proved in `PicardInvariantNormalization2.BaseInjection.completedBaseMap_injective`. The monic cubic algebra `A0` is free over `B0` with basis `1,y,y^2`. The actual `Z/3`-graded decomposition splits their images into distinct degrees `0,2,1`. With Proposition 1 and the fact `U` and `gamma` are nonzero, each coefficient must vanish separately, proving `phi` injective. (Do **not** prove injection by reducing modulo `pi`: that reduction genuinely has a nontrivial kernel.)

For the whole *completed* target, the certified nine-summand formal-series decomposition, followed by reduction of mixed monomials using `UV=s`, gives finite `B0`-module generators `1,U,U^2,V,V^2`. Hence the extension is finite. In the fraction field of `A0`,

```text
U = z*gamma/y,       V = s/U.
```

These recover the target generators. To recover every *formal series*, invoke the proved `completed_residue_span` / `completed_subfield_generation` rather than tacitly equating the polynomial coordinate subring with the formal completion. Thus the rings have the same fraction field. Proposition 1 makes `T` normal. Every `A0`-integral fraction is integral over `T` and therefore lies in `T`; conversely `T` is finite over `A0` and hence integral. This proves the integral-closure assertion. QED.

**Necessary condition for the global claim.** The completed source really must be identified with the completion of the normalization input `B` at the blowup node, *before* invoking excellence and normalization/completion compatibility. In particular, normality of an abstract isomorphic-looking `SeriesNode` does not create this identification.

## 3. Globalization A1: precise arithmetic base change, with no local-to-global leap

Fix `t>=1`, `3 not divides t` and `Delta_t=256t^3-27`. At each tame prime `p>=5` dividing `Delta_t`, the exact quartic factorization gives `v_p(d)=v_p(Delta_t)=k_p`. Adjoining `s` with `s^6=d` produces local nodal thickness `n_P=e(P|p)k_p/6` after sufficient local extension. At `p=3`, use the separately constructed potential-good-reduction model; good reduction persists after extension. At `p=2`, the original smooth projective quartic has good reduction.

There are finitely many bad rational primes for each `t`. A finite set of prescribed finite extensions of different `Q_p` can be simultaneously dominated by completions of a **single** number field `L_t` (realize local extensions by Krasner/weak approximation and take the compositum). Stable reduction and uniqueness then give a common stable model over `O_(L_t)`. No assertion is made that all curves in the pencil share one fixed number field.

For a rational prime `p>=5`, the resulting weighted contribution is *independent* of `L_t`:

```text
(1/[L_t:Q]) sum_(P|p) n_P log N(P)
 = (k_p/6[L_t:Q]) sum_(P|p) e_P f_P log p
 = (k_p/6) log p.
```

Here `sum e_P*f_P=[L_t:Q]`. Thus `D_th=(1/6)log Delta_t` when the asserted component/coverage and good/wild calculations hold. Likewise the degree of a section whose local order is `9n_P` is `9D_th`. This is the exact normalized base-change compatibility required by the global arithmetic identity. It does **not** turn the *reduced* node count into the thickness count.

The model still has to be *constructed in Lean* as the finite normalization of the proper blowup, with an actual completed-stalk isomorphism, all residual component charts, and the genuine dualizing sheaf. The traditional geometric argument from the repository supplies these using standard external theorems; we do not recast that argument as a Lean theorem.

## 4. A3: canonical integral line map, without arithmetic Noether or modular forms

Let `f:X->S` be an actual proper flat stable genus-three family with relative dualizing line `omega`. Assume the standard cohomology/base-change and relative Serre duality conclusions for this *actual family*, and let

```text
E = f_* omega                    (rank 3)
F = f_* (omega^2)                (rank 6)
lambda = det E
lambda_2 = det F
K = <omega,omega>_(X/S).
```

For a family of curves the **integral** determinant-of-cohomology definition of the Deligne pairing gives, functorially and compatibly with flat base change,

```text
K ~= det Rf_*(omega^2) * det Rf_*O_X *
         (det Rf_*omega)^(-2).
```

Relative duality gives `det Rf_*O_X ~= lambda` and `det Rf_*omega ~= lambda`; vanishing of `R^1 f_*(omega^2)` gives `det Rf_*(omega^2)=lambda_2`. Consequently,

```text
K ~= lambda_2 * lambda^(-1).          (*)
```

For a rank-three module the integral identity `det(Sym^2 E) ~= (det E)^4` is canonical. The **actual geometric** Petri multiplication `nu:Sym^2 E -> F` therefore gives

```text
det nu : lambda^4 -> lambda_2
j_nu   : lambda^3 -> K
```

using (*). This is a morphism of genuine integral line bundles, not a Chern-class equality or a selected twelfth root. At a tame Picard node, once the *geometric* Smith form is `diag(1,1,1,1,s,s)`, the divisor order of `j_nu` is `2n_P`. At good smooth plane quartic fibres, Petri multiplication is an isomorphism (there is no quadratic equation cutting out a smooth plane quartic), so the local order is zero.

The general determinant-of-cohomology description is supported by Paolo Dolce, *Explicit Deligne pairing*, European Journal of Mathematics 8 (2022), 101–129. Instantiating it in **Lean** over the specific `Scheme` and proving the geometric Smith form remain open; the purely abstract tensor-cube transport in `PicardDirectDeligneSection` is not such an instantiation.

## 5. A4: explicit cancellation under complex rescaling

Write `Omega_t=(dx/y^2) wedge (x dx/y^2) wedge (dx/y)` and

```text
Sigma_t := 3^(-18) Delta_t^2 Omega_t^9   in lambda^9,
Psi_t   := j_nu^(tensor 3)(Sigma_t)       in K^3.
```

The local arithmetic orders, *assuming the genuine geometric bases and the verified wild good model*, are

| place | ord Omega | ord Sigma | ord j | ord Psi |
|---|---:|---:|---:|---:|
| tame collision of thickness `n` | `-n` | `3n` | `2n` | `9n` |
| other good places, including `2` | `0` | `0` | `0` | `0` |
| potentially good `3` after extension | `2e` relative to good frame | `-18e+9(2e)=0` | `0` | `0` |

Now make the complex isomorphism `x=t^(1/4)X`, `y=t^(1/3)Y`; put `epsilon=t^(-3/4)`. Then

```text
Y^3 = X^4 + 1 + epsilon X,
Delta_t = t^3 (256-27*epsilon^4).
```

The three Hodge differentials scale with powers `t^(-5/12)`, `t^(-1/6)`, `t^(-1/12)`; hence their determinant satisfies

```text
Omega_t = t^(-2/3) Omega_epsilon,
Delta_t^2 Omega_t^9
  = (256-27*epsilon^4)^2 Omega_epsilon^9.    (**)
```

Thus **no hidden `t`-power** survives in `Sigma_t`; this is the exact transport identity missing from a mere compactness assertion. Since `j_nu` is intrinsic and functorial, (**) also transports `Psi_t` to the smooth `epsilon`-family without an extraneous `t` factor.

For `epsilon in [0,1]`, `256-27*epsilon^4 >=229>0`; each curve is a smooth nonhyperelliptic plane quartic. Therefore the Petri determinant and `Sigma_epsilon`, hence `Psi_epsilon`, are nowhere zero. The usual smooth-family continuity of the Arakelov metric on `omega`, its Deligne-pairing metric on `K`, and Faltings' `delta_F` then imply

```text
0 < min_[0,1] ||Psi_epsilon|| <= max_[0,1] ||Psi_epsilon|| < infinity
sup_[0,1] |delta_F(epsilon)| < infinity.
```

**Metric nuance:** this direct argument equips `K` with its *intrinsic* Deligne metric. It does not identify a chosen determinant-of-cohomology/Quillen metric with the Deligne metric by fiat; that is unnecessary for the direct section degree formula. On a regular resolution of a thick `A_(n-1)` node, crepancy is still needed to identify this with the chosen **ordinary** Arakelov self-intersection, not Zhang's admissible self-intersection.

With the normalized arithmetic degree convention, a nonzero rational section of `K^3` yields

```text
3 W_Ar(C_t) = 9 D_th(C_t) - log ||Psi_t||_infty + c
W_Ar - 3(D_th+delta_F)
   = -(1/3)log||Psi_t||_infty - 3delta_F + c/3.
```

This proves a bounded, in fact convergent, defect **as a traditional mathematical theorem once the geometric and metric identifications stated above are supplied**. It uses neither a special genus-three modular-form divisor theorem nor arithmetic Noether.

## 6. Acceptance ledger: distinguish mathematical closure from the Lean frontier

- **Paper normality (Proposition 1): CLOSED**, with proof above. **Lean normality `IsIntegrallyClosed (SeriesNode s)`: OPEN.** A compiler/kernel proof must not be replaced by Proposition 1 as an axiom.
- **Paper completed integral closure (Proposition 2): CLOSED conditional on the explicitly cited, already checked formal-series decomposition and the completed geometric presentation.** **Lean integrated closure: OPEN** until actual grading or another injection proof, normality, and fraction-field transport are connected.
- **Global tame model / Hodge / Petri: paper-level geometric proof route exists in existing notes, not independently re-formalized here; Lean B1–B4, D1–D2, H1–H2 remain OPEN.**
- **Canonical line construction and rescaling: the algebraic determinant identity and the absence of a `t`-power are proved above, using standard external Deligne/dualizing/metric results.** Their instantiation on the actual global model and Hermitian arithmetic degree in Lean remain OPEN.
- **General genus-three Wronskian–Petri identification and global height bound: OPEN as research problems.** Arbitrary formal contact order does not constitute an arithmetic counterexample.
- **Reduced-node Parshin inequality: NOT PROVED.** The difference `D_th-R_red` and the number-field discriminant remain separate terms.

**Precise next kernel endpoint:** construct `node_normal_complete_local_dvr : IsIntegrallyClosed (SeriesNode s)` (with explicit DVR/`s` hypotheses), then feed it into the existing `PicardTerminalGeometry.IntegralClosure.finite_normal_closure_equiv` *only after* the actual completed cover map's injection and fraction-field equivalence have been established. The final acceptance file must import actual `Scheme`, Hodge/Petri and Hermitian producers; no `Real`-valued conditional identity is a replacement.

## References
- Stacks Project, Serre criterion for normality: https://stacks.math.columbia.edu/tag/031S ; normalization of schemes: https://stacks.math.columbia.edu/tag/035E ; normalization/completion: https://stacks.math.columbia.edu/tag/0C2T .
- Paolo Dolce, *Explicit Deligne pairing* (2022): https://doi.org/10.1007/s40879-021-00482-9 .
- In-repo audited sources: `PicardNodeWeierstrass.Completeness`, `PicardInvariantNormalization.GradedNormality`, `PicardInvariantNormalization2.BaseInjection`, `PicardToricIntegration.SeriesDecomposition`, `PicardNormalizationClosure.FiveGenerators`, `PicardTheoremBFromStableModel`, `PicardDirectDeligneSection`.
