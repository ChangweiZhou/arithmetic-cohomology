# Picard completed-node normality: a UFD–squarefree quadratic route

**Independent algebraic iteration — 2026-10-10.** This supplements the previously written Serre `R_1+S_2` proof. It is a **mathematical proof** and formalization design, **not** a newly kernel-checked normality theorem.

## Why this route is preferable for the pinned Lean environment

The pinned Mathlib 4.28.0 already supplies:

- `PowerSeries` over a principal integral domain is a UFD (`Mathlib.RingTheory.PowerSeries.Ideal`);
- `PowerSeries.derivative` and Leibniz's rule (`Mathlib.RingTheory.PowerSeries.Derivative`);
- the first-variable `X` is irreducible/prime (`Mathlib.RingTheory.PowerSeries.NoZeroDivisors`);
- `Squarefree` and divisibility lemmas (`Mathlib.Algebra.Squarefree.Basic`);
- the *actual quotient* equivalence
  `PicardNodeWeierstrass.weierstrass_root_equiv`
  and `PicardNodeWeierstrass.completed_node_domain_complete_local_pid`,
  with coefficient-adic completeness already provided by `coefficient_complete`.

Therefore one can avoid formalizing general Serre's criterion and `S_2`/regular-local `R_1` from scratch.

## Theorem Q1: squarefree discriminant

Let `R` be a domain, `s in R` nonzero, and `2 in R^times`. Put `A=R[[W]]`,
`D=W^2-4s`. Then **`D` is squarefree in `A`**, even when `s=unit*pi^n` with arbitrarily large `n`; there is no requirement that `n` be invertible.

Indeed, suppose `g^2 | D`. Formal differentiation with respect to `W` gives `g | D'=2W`. Since `2` is a unit, `g | W`. As `W` is irreducible in `R[[W]]`, either `g` is a unit or `W/g` is a unit. In the second case, `g` is associated to `W`, so `W | D`. This is impossible because `D mod W = -4s !=0`. Hence `g` must be a unit. This proves squarefreeness **without** assuming UFD.

For formalization: prove `nodeDiscriminant_squarefree` from `derivative_pow`, `derivative_C`, `PowerSeries.X_irreducible`, `PowerSeries.X_dvd_iff`. The proof works with `[IsDomain R]`, `s !=0`, `IsUnit (2:R)`. The condition is intentionally stronger than the existing mere `(2:R)!=0`, as expected at tame residue characteristic `p>=5`.

## Theorem Q2: normality of the quadratic order over a UFD

Let `A` be a UFD in which `2` is a unit, let `D in A` be a nonzero squarefree nonsquare, and set
`B=A[T]/(T^2-W*T+s)`, with `D=W^2-4s`. Then `B` is integrally closed in its fraction field.

First, the discriminant nonsquare condition gives a degree-two field extension `L=Frac(A)(sqrt(D))`. Put `delta=2T-W` so `delta^2=D`. Since `B` is finite free over `A`, a fraction `alpha in L` integral over `B` is integral over `A`. The trace `c=Tr_(L/K)(alpha)` and norm `N=N_(L/K)(alpha)` belong to `A`, by integrality and the fact that `A` is integrally closed.

Since `c in A`, the trace-zero element `2alpha-c` is `b delta` for a uniquely determined `b in K=Frac(A)`. Squaring gives
```
b^2 D = c^2 - 4N  in A.
```
Write `b=r/q` in lowest terms in the UFD `A`. Then `q^2 | r^2 D` and `gcd(q,r)=1`, so `q^2 | D`. The squarefreeness of `D` forces `q` to be a unit. Thus `b in A`, and `alpha=(c+b delta)/2 in B`. Therefore `B` is integrally closed.

This proof is elementary and *does not import arithmetic surfaces, smoothness, Serre's criterion, or any Picard-specific modular-form statement*. It is not a claim that Mathlib has already proved the general quadratic-order integrality lemma; that lemma is now the main Lean library subtask.

## Theorem Q3: transfer to the actual completed Picard node

Use the existing ring equivalences, not a hypothetical quadratic presentation:

```text
SeriesNode(s) = R[[U,V]]/(UV-s)
    ≃ QuadraticFormalNode(s)                [node_quadratic_equiv]
    ≃ R[[W]][[T]]/(T^2-WT+s)               [quadratic_iterated_equiv]
    ≃ AdjoinRoot_(R[[W]])(T^2-WT+s)        [weierstrass_root_equiv]
```

The second equivalence uses the `MvPowerSeries`/iterated-series ring isomorphism. The final equivalence uses a **distinguished degree-two Weierstrass polynomial** and coefficient-adic completeness, both already constructed in `PicardNodeWeierstrass`. By `IsIntegrallyClosed.of_equiv`, Q2 transfers an actual `IsIntegrallyClosed (SeriesNode s)` instance. This route is valid over every *complete local PID* with `s !=0`, `s in maximalIdeal R`, and `2 in R^times`. That includes all tame Picard collision places `p>=5` even if the node thickness is divisible by the residue characteristic.

The existing `CompletedCover` injection, finite-map, and conductor lemmas, together with the new domain and full-fractions bridge, would then identify `SeriesNode s` with the integral closure of the **actual completed cubic cover**.

### Remaining producers / nonclaims

1. **Lean open:** `nodeDiscriminant_squarefree` (Q1) and general `quadratic_order_integrally_closed_of_squarefree` (Q2), then compose with the already verified Q3 ring equivalences.
2. **Lean open:** construct the actual blowup and normalization `Scheme`, and identify its completed local ring with the cubic cover used here. The local ring-theoretic normality instance does not create this geometry.
3. **Lean open:** actual relative dualizing/Hodge/Petri pushforwards, Deligne line and metric.
4. No conclusion concerning reduced-node Parshin or general genus-three Petri-height estimates.

**Scope warning:** the argument explicitly uses `2` invertible, so it is a tame-node normality route. The earlier Serre proof covers residue characteristic two as well. This is sufficient for the Picard pencil because the special fibre at `2` is good, but should not be silently advertised as an all-characteristic formalization.
