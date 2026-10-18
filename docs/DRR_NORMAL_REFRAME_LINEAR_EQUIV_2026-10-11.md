# DRR CP2 — original normal-dual reframing is a genuine linear equivalence

**2026-10-11; codex/drr-branch.**
**Status: source-level Lean producer, uncompiled; zero new GitHub Actions jobs.**

The earlier PrincipalConormalNormalDualUnit constructed
normalReframe f u merely as a function on the actual Cartier normal
dual Module.Dual (A/(f)) ((f).Cotangent), multiplying by the inverse
residue class of the ambient unit u. It had an inverse-evaluation
identity and a pointwise two-unit cocycle, but no bundled equivalence.

## Actual structural improvement

- residueUnitAsUnit f u is a genuine unit of the ORIGINAL quotient
  A/(f), obtained by Units.map (algebraMap A (A/(f))).
  The coe and inverse-coe lemmas identify its original residue classes
  with the existing residueUnit and residueUnitInv.
- normalReframeEquiv f u uses the **Mathlib unit-scalar linear
  equivalence** LinearEquiv.smulOfUnit on the ORIGINAL module, not an
  assumed isomorphism between arbitrary line objects.
- normalReframeEquiv_apply identifies it with the pre-existing
  normalReframe on every original functional.
- normalReframeEquiv_inverse proves the inverse identity on **all**
  original functionals, not only after evaluation on [f].
- normalReframeEquiv_cocycle promotes the already constructed and
  mathematically necessary pointwise two-unit cocycle to an equality
  of whole LinearEquiv objects. The regularity premise is inherited
  from the earlier source theorem.

No new axiom, sorry, opaque Mumford comparison or metric input was
introduced. Seven new #print axioms audit requests are included but
have not run.

## Exact independent algebraic verification

The file tests/drr_normal_reframe_equiv_symbolic.py checks 11 symbolic
polynomial identities by Gröbner reduction in the universal ring

    Q[u,v,U,V]/(u*U-1, v*V-1)

where U=u^-1 and V=v^-1 are formal inverses. It tests inverse
identities, the two-unit cocycle, additivity and the intrinsic
conormal/normal-dual inverse scaling. All eleven exact remainders
were zero in the local environment. This is NOT a Lean kernel
check and it does not prove global étale sheaf descent.

## Verification boundary and next work

- The original PrincipalConormalFrame source has an earlier verified
  Lean 4.28 receipt with an exact source/config hash match.
- PrincipalConormalUnit remains the first new uncompiled module.
  PrincipalConormalNormalDualUnit (modified here) is second.
  None of their new declarations is kernel certified.
- This environment has no Lean/Lake executable or Mathlib cache,
  and outbound GitHub release DNS is unavailable. No Actions run
  was launched.

In a compatible checkout:

    python3 scripts/verify_drr_cp2.py --family plane --timeout 300
    lake env lean RequestProject/Mumford/PrincipalConormalNormalDualUnitAudit.lean
    python3 tests/drr_normal_reframe_equiv_symbolic.py

The next mathematical dependency is the strict full adjunction
tensor cocycle across multiple equation-unit changes, then actual
étale chart gluing. The global Mumford generic section, node
discriminant orders, and Quillen/Deligne/Faltings metric normalization
remain open.
