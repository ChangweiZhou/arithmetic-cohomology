# Picard completed-node normality: genuine quadratic integral-element proof

**Date:** 2026-10-10.  
**Status:** traditional proof with concrete Lean implementation in PR #15; **not kernel-accepted unless the final CI and recursive axiom audit of `Normality.lean` passes.**  
**Constraint:** only the Picard thickness version; no de Jong genus-3 modular-form divisor theorem, no new general-genus hypotheses, and no use of a conditional `Real` identity as the target theorem.

## Algebraic theorem: normality of the completed node

Let `R` be a complete local PID/DVR of odd residue characteristic, `s` a nonzero nonunit, and `T=R[[U,V]]/(UV-s)`. Then `T` is an integrally closed domain. In particular there is **no restriction on the valuation `ord_R(s)`**, including when the thickness is divisible by the residue characteristic.

The older `PicardNodeWeierstrass` kernel-checked equivalences yield

```text
T = R[[U,V]]/(UV-s)
    ≃ R[[W]][[Z]]/(Z²-WZ+s)        (formal coordinate change)
    ≃ AdjoinRoot_(R[[W]])(Z²-WZ+s) (distinguished Weierstrass)
    ≃ QuadraticAlgebra_(R[[W]])(-s,W) (two inverse universal maps)
```

Write `A=R[[W]]`, `K=Frac A`, `D=W²-4s`. The previously certified `PowerSeries R` UFD theorem gives `A` integrally closed. Because `2∈R×` and `s≠0`, the derivative argument

```text
g² | D  ⇒ g | D' = 2W ⇒ g | W
 ⇒ (g unit or g associated to W)
 ⇒ g unit, since W∤D (D(0)=-4s≠0)
```

shows `D` is squarefree in `A`. This statement does **not** demand `s` squarefree. The earlier `QuadraticModel.quadraticNodePolynomial_no_root` proves that `Z²-WZ+s` has no root in `K`, so the quadratic `K`-algebra `L=K[Z]/(Z²-WZ+s)` is a field. The actual coordinatewise map from `B=A[Z]/(Z²-WZ+s)` into `L` is injective.

Now take **arbitrary** `z=x+yZ∈L` integral over the actual order `B`. Since `B` is finite over `A`, `z` is integral over `A`. Quadratic conjugation fixes `A` and sends `Z↦W-Z`, so the conjugate `z^*=x+y(W-Z)` is also integral over `A`. Consequently

```text
c = z+z* = 2x+Wy ∈ K
N = z*z* = x²+Wxy+sy² ∈ K
```

are integral over `A`. As `A` is integrally closed, **`c,N∈A`** (this is the crucial step that earlier versions left as an assumption). Exact algebra gives

```text
y² D = c² - 4N ∈ A.
```

The kernel-checked squarefree-fraction denominator theorem over the UFD `A` gives `y∈A`. Since `2` is invertible, `x=(c-Wy)/2 ∈ A`. Thus `z∈B`.

This shows every element of `L` integral over `A` lies in `B`, hence certainly every element integral over `B` does. Because `Frac(B)=L` (any `K`-coordinate has denominators from `A`), `B` is integrally closed in its fraction field. Transport by the displayed **actual** ring isomorphisms gives

```lean
IsIntegrallyClosed (PicardToricIntegration.SeriesNode s)
```

**This paragraph is the complete traditional mathematical proof; its validity must not be conflated with the separate Lean kernel acceptance gate.**

## Exact new Lean dependency spine in PR #15

1. `IntegralTraceNormProducer`: actual conjugation fixes the coefficient algebra; no trace/norm integrality assumption.
2. `IntegralCoordinatesProducer`: derives base coordinates from arbitrary integral quadratic field element.
3. `QuadraticFractionEmbedding`: actual coefficient-extension ring injection.
4. `PicardQuadraticField`: field instance from the actual no-root theorem.
5. `IntegralClosedDescent`: finite integral order saturated in a field is integrally closed.
6. `QuadraticNormality`: Picard normal quadratic order in `PowerSeries R`.
7. `QuadraticAdjoinEquiv`: actual mutual inverses between the constructed monic `AdjoinRoot` and `QuadraticAlgebra`.
8. `Normality`: the required normality of `SeriesNode s`, with no `hNormal` premise.

## How to close A1 once kernel-certified

The earlier PR #13 **already** kernel-checked all of: `CompletedCover s c` is a domain, the actual completed-cover map is injective, its target is finite over the source, a universal common `s^4` denominator exists, the target's full fraction field equals the source fraction field, and `NormalizationEndpoint.actual_completed_picard_integralClosure_of_node_normal` produces the real `IsIntegralClosure` from exactly the missing target `IsIntegrallyClosed` instance. The Hensel cube-unit producer is also checked, but its genuine chart-level input still needs instantiation.

After `Normality` passes, instantiate it into `NormalizationEndpoint` and **remove the last algebraic normality premise** for the actual completed cubic source. That is a local theorem, not the global normalization of the blowup `Scheme`; the latter still needs the actual completion/stalk map, finite normalization descent and exhaustive main/tail/infinity chart verification. Only after that can actual Hodge/Petri `f_*ω`, `f_*ω²`, Deligne pairing and Arakelov metrics close A2–A4.

## Verification rule

The focused CI for this branch must build
`RequestProject.Parshin.PicardNodeWeierstrass.IntegralTraceNormProducerAudit`, traverse every new declaration, reject unchecked declarations, and report recursive axioms only from `propext`, `Quot.sound`, `Classical.choice`. It must not be accepted if the terminal theorem is missing from the imported declaration closure. **Any failed or cancelled run is not acceptance.**

PR: https://github.com/ChangweiZhou/arithmetic-cohomology/pull/15
