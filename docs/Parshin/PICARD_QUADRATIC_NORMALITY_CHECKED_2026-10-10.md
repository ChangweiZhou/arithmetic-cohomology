# Picard A1: checked quadratic normality sublemmas (2026-10-10)

**Proof status:** Four *new* Lean declarations were checked with the pinned Lean 4.28.0 and recursively audited; the final `IsIntegrallyClosed (SeriesNode s)` theorem is **not yet proved**.

**Checked source SHA:** `d0cf6641d4c26804093f6d2e924bbe56699eeec1`.

**CI:** https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38096040889

**Exact receipt:** 3,188 jobs, successful build; 4 declarations, all visited by the recursive axiom checker; recursive axioms only `propext`, `Quot.sound`, `Classical.choice`. No `sorry`, `admit`, new `axiom`, or assumed integrally closedness of the quadratic order.

## 1. Concrete rationalization of every quadratic fraction

For any domain `A`, parameters `a,b:A`, and **domain** `Q=QuadraticAlgebra A a b` with standard generator `omega` (`omega²=a+b omega`), `quadratic_fraction_denominator_coordinates` proves

```text
forall z : FractionRing Q,
  exists x y d : A, d != 0 and (d : FractionRing Q)*z=(x+y*omega : Q).
```

The actual proof chooses `z=u/v`, multiplies by `star(v)`, takes `d=QuadraticAlgebra.norm v` and uses `norm_mem_nonZeroDivisors_iff` to certify `d != 0`. This is a theorem about **the whole fraction field** and constructs the two coordinates: they are not assumed. It needs `[IsDomain Q]` (not `[IsIntegrallyClosed Q]`). The latter domain instance for the Picard quadratic presentation will be supplied by the existing checked `SeriesNode` domain theorem *after* the missing ring equivalence is connected.

## 2. Integral coordinates from *actual* trace/norm integrality

For a GCD/Decomposition domain `A`, let `K=FractionRing A` and `L/K` be a finite-dimensional field extension. The theorem `quadratic_coordinates_of_integral_field_trace_norm` assumes an **actual element** `z:L` integral over `A`, elements `x,y:K`, `2 in A^times`, squarefree `w²-4s`, and the two explicitly displayed *computational equalities*:

```text
Algebra.trace K L z = 2*x + w*y
Algebra.norm  K L z = x² + w*x*y + s*y².
```

It **derives**, rather than assumes, `Tr(z),N(z) in A`: `Algebra.isIntegral_trace`, `Algebra.isIntegral_norm`, and integrally closedness of the **base** GCD domain are used. The earlier checked `quadratic_coordinates_of_trace_norm` / `squarefree_fraction_denominator` then return `x,y in A`.

This avoids any circular invocation of `IsIntegrallyClosed Q`. The concrete trace and norm formulas are still hypotheses and must be derived for the actual quadratic field extension; proving those identities is a separate mandatory gate.

## 3. Characteristic identity at the actual quadratic-order and fraction levels

`quadratic_order_characteristic_identity` proves, for every `q:Q`,

```text
q² - (2*q.re+b*q.im)*q + norm(q)=0.
```

Its proof uses the quadratic involution, the already constructed norm, and commutative ring algebra. Then `quadratic_fraction_characteristic_identity` combines that identity with item 1 to give, for **every** fraction `z in Frac(Q)`, witnesses `t,n,d in A` with `d != 0` such that

```text
d²*z² - d*t*z + n = 0.
```

Here `t=2*x+b*y` and `n=norm(x+y*omega)` from the produced denominator presentation. The leading factor is the *square* of the chosen denominator, not 1; this is not yet a monic integral relation for `z`.

## 4. Exact remaining normality closure and dependency control

**A1-P1: actual quadratic presentation and extension.** Transfer the source quadratic algebra with `A=R[[W]]`, `a=-s`, `b=W` to `AdjoinRoot(Wroot²-W*Wroot+s)` through a checked algebra equivalence. The existing Weierstrass quotient equivalences then connect it to `SeriesNode s`. Do not assume these equivalences are definitional equalities.

**A1-P2: field trace/norm formulas.** Construct the *actual* `K=Frac(A)`-algebra structure on `L=Frac(Q)`, verify the extension's 2-dimensional basis `(1,omega)`, and prove for arbitrary `x,y:K` the exact field trace/norm formulas used in item 2. These identities do not follow solely from the denominator-cleared polynomial without establishing its characteristic-polynomial interpretation.

**A1-P3: integral closure.** Given `z in Frac(Q)` integral over `Q`, first use finite integrality of `Q/A` to obtain `IsIntegral A z`. Then the checked results of items 1 and 2 show `z in Q`. Only here infer `IsIntegrallyClosed Q` and transport to the *constructed* `SeriesNode s`.

The necessary squarefree discriminator `W²-4s` and GCD/UFD structure of `R[[W]]` were investigated in the earlier `PicardNodeWeierstrass` modules; they must be instantiated under the complete DVR/PID and `2`-unit hypotheses.

**A1-P4: scheme-level geometry.** Even after A1-P1–P3, the finite normalization of the entire Picard blowup as a proper flat stable `Scheme`, completion compatibility at the node, the other charts and the geometric Hodge/Petri objects A2–A4 remain separate open gates. No claim about the original reduced-node Parshin bound or a general genus-three height inequality is made.

### Source provenance and audit

- New modules: `QuadraticFractionCoordinates.lean`, `QuadraticIntegralTraceNorm.lean`, `QuadraticFractionCharacteristic.lean`.
- Audited through `QuadraticFractionCoordinatesAudit.lean`.
- Prior certified dependencies: `QuadraticTraceNorm`, `SquarefreeFraction`, `SquarefreeDiscriminant`, `PicardNodeWeierstrass.Completeness` (see their own CI receipts).
- Stacked PR: https://github.com/ChangweiZhou/arithmetic-cohomology/pull/48

**Verdict:** Three logically necessary new producers (four declarations) closed and audited. The remaining problem is a specific **field-theoretic and equivalence transport** bridge, not arbitrary local contact or an assumed normalization wrapper.
