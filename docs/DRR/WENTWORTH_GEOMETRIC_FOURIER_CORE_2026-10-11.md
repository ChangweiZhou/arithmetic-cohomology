# Wentworth §3: original geometric DtN → true two-sided Fourier H¹

Date: 2026-10-11. Isolated source candidate on codex/wentworth-branch.

The REAL original geometric exterior boundary/normal relation
is built from globally smooth harmonic fields on the original compact
complex fibre. Existing constructions provide smooth round-disk trace,
radius-scaled exterior normal, Fourier coefficients with both ℤ signs,
and the maximal weighted |n| domain = circle weak H¹.

This iteration derives from actual smoothness and radial chain rule:

    for every (v,n) in the ORIGINAL real geometric DtN graph,
    v ∈ D(|D|) and n ∈ D(|D|)

where the domains use the genuine complex Haar L² circle, including
both positive and negative frequencies. This assertion is only for
the ORIGINAL smooth geometric graph, not its L² graph closure.

There is then an honest real-linear core operator

    Q_geom v := Lambda_geom v − |D| v

with the exact identity Lambda_geom = |D| + Q_geom,
the physically correct radius-scaled normal and Haar normalization,
and the original Green lower-form inequality

    Re ⟨v, Q_geom v⟩ ≥ − Re ⟨v, |D|v⟩.

This is an actual geometric operator on the original domain,
not the independently chosen bounded Q of the older Fourier models.
The codomain is complex H viewed as a real vector space until the
real-Fourier compatibility lemma is proved.

## Critical next analytic gate

The essential missing theorem is a uniform bound of Q_geom from
the correct original boundary Sobolev domain into boundary L²,
together with a **domain/core comparison**. In particular, do not
infer from smooth-core H¹ membership that the closed geometric DtN
has domain exactly H¹ or is self-adjoint. Those implications require
a geometric elliptic estimate or pseudo-differential comparison.
Only then can one transport the accepted Fourier inverse to the
actual surface and rule out the Robin adjoint deficiency.

## Status

Small proof producers, one recursive axiom audit, no placeholders,
no new mathematical assumption in theorem statements. The runtime
has no Lean/lake executable and no usable local Mathlib cache.
This is authored source and unverified against the Lean kernel;
no GitHub Actions run or broad repository build.
