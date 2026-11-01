# Faltings 1984 — forward sweep VI: actual horizontal × vertical finite-fibre geometry

Date: 2026-10-11. Branch: `codex/faltings-branch` (same branch; no
merge into `main`, no new Faltings umbrella imports or CI workflows).

**STATUS**: newly committed WIP Lean source drafts. The current
execution runtime has NO `lean` / `lake` binary and cannot clone
GitHub by network. GitHub Actions were deliberately not started.
Static source inspection of the implementation modules finds no
`sorry`, `admit` or user-defined `axiom` declarations. This is
NOT a successful Lean compiler or kernel receipt.

## 0. Reuse scan

At the start of this iteration, `main` remained at `bfffb76655da`,
whose important Kähler/cotangent/determinant work had already been
selectively imported into the existing Faltings branch by a parallel
agent. Concurrent Faltings branch commits were mainly Z06/Z07
divisor-zeta work and the Theorem 1/GAGA bridge. Neither main nor
the parallel forward files contained the genuine horizontal-vs-vertical
fibre intersection below.

The existing DRR source gives a geometric
`RelEffCartierDivisor C.f`, including
`IsFinite (E.ι ≫ C.f)` and `Flat (E.ι ≫ C.f)`.
Mathlib already has `Scheme.Hom.fiber`,
`Scheme.Hom.range_fiberι` and
`IsArtinianScheme (f.fiber v)` for finite f.
These are REUSED; no second surface/fibre category was built.

The prior forward sweep addressed two horizontal finite-flat Cartier
divisors, often assuming generic-fibre disjointness.
A vertical divisor is NOT finite-flat over `Spec(O_K)`;
the horizontal-vs-vertical geometry must be treated separately.

## 1. Actual vertical intersections have finite point support

`ForwardHorizontalVerticalFibreSupport.lean`:

- for the original horizontal Cartier divisor E and ANY point
  v of the arithmetic base, define the TRUE scheme
  `W = (E.ι ≫ C.f).fiber v`;
- derive `Finite W` from E's actual finite base morphism
  and Mathlib's preexisting finite-fibre Artinian theorem;
- construct the original map `W→E.D→C.X`;
- identify its underlying image EXACTLY with

  ```
  range(E.ι) ∩ C.f^{-1}({v});
  ```

- derive finiteness of that intersection in `C.X` and construct
  its exact finite point Finset.

No chosen finite point-index Z, generic-disjointness premise, bad
scalar, local length or zero-dimensional-intersection premise.
It works over a bad finite place, including nonsmooth special fibres.

## 2. Intrinsic original VERTICAL fibre ideal sheaf

`ForwardVerticalFibreIdealSupport.lean`:

- a genuine `v : HeightOneSpectrum(O_K)` is nonzero and maximal;
- the original residue-field point
  `Spec(kappa(v))→Spec(O_K)` is a CLOSED immersion
  using the pinned Mathlib closed-point correspondence;
- its base change `j_v : X_v→X` is an actual CLOSED immersion;
- define its ORIGINAL intrinsic ideal-sheaf data
  `I_v := j_v.ker : X.IdealSheafData`;
- identify `support(I_v)=C.f^{-1}({v})`;
- for the original horizontal ideal `I_E:=E.ι.ker`,
  derive `support(I_E+I_v)=range(E.ι)∩C.f^{-1}({v})`,
  and prove it is finite via the preceding scheme fibre.

This removes the need to invent a global vertical-divisor ideal
or a finite-support assumption, but does NOT yet prove local
principality/nonzero-divisor of `I_v` or split it into individual
special-fibre irreducible components with multiplicities.

## 3. Actual original H×V LOCAL ideal kernels

`ForwardHorizontalVerticalLocalIdeals.lean`:

- build the CANONICAL map `W=E_v→X_v` as a genuine
  `pullback.lift` from `W→X` and `W→Spec κ(v)`;
- prove that `W→X_v→X` is the ORIGINAL `W→E→X` map;
- for every `z:W`, define literal ideals in the same
  original local ring `O_{X,x_z}`:

  ```
  I_E(z) := ker((E.ι.stalkMap e_z).hom),
  I_v(z) := ker((j_v.stalkMap v_z).hom).
  ```

- define the honest quotient module length
  `ℓ_z = length_{O_{X,x_z}} O_{X,x_z}/(I_E(z)+I_v(z))`
  as an `ℕ∞`-valued quantity, and derive equality upon
  swapping the sum of ideals.

**Safety firewall**: even though `Finite W`, a finite SET
of scheme points does not alone ensure `ℓ_z ≠ ⊤`.
No use of `ENat.toNat` is permitted as a substitute for
this finite-length proof.

## 4. Correct local length and residue weights under geometric gates

`ForwardHorizontalVerticalLocalLength.lean` reuses the existing
`FiniteCartierIntersectionArtinian` argument, generalized from
two principal equations to an ARBITRARY ideal `J⊂A`:

```
IsNoetherianRing A
+ Ring.KrullDimLE 0 (A/J)
⇒ Module.length A (A/J) ≠ ⊤.
```

Projectivity already supplies the Noetherian stalk in
`ForwardProjectiveNoetherianStalk`. Therefore, for the
ACTUAL `I_E(z)+I_v(z)`, zero-dimensional local quotient is a
sufficient PREDECESSOR to finite local length.

The code defines the source-shaped finite arithmetic contribution

```
sum_{z : E_v}
  (ℓ_z : ℕ) · log #κ(x_z),
```

**only when the original local quotient zero-dimensionality and
finite residue fields are supplied as explicit hypotheses**.
There is no fabricated residue-degree-one assumption;
the weight is the actual surface-point residue cardinality.

## 5. Reuse the ALREADY-PROVED DRR finite-algebra Artinian producer

`ForwardFiniteFlatVerticalQuotient.lean` REUSES
`ArithCoh.DRR.Divisor.isArtinianRing_quotient` from
`RequestProject/DRR/Divisor/NormMultiplicative.lean`.

For ANY finite algebra B over the true Dedekind `O_K`,
and any nonzero base prime v, set

```
J := v·B := Ideal.map (algebraMap O_K B) v.asIdeal.
```

The existing `v.ne_bot` produces a NONZERO base scalar in J.
The existing DRR theorem proves `B/J` is Artinian. The source
then derives that `Module.length B (B/J) ≠ ⊤`.

This is an **unconditional algebraic producer once B is a genuine
finite O_K-algebra**. No artificial dimension-zero premise,
numerical multiplicity or global Arakelov pairing is used.

The remaining geometric map is to instantiate B with the
AFFINE original `E.D` algebra (E is affine since finite over the
base), then identify localizations of B/vB with the ACTUAL
meeting fibre stalks `O_{E_v,z}` and finally the surface quotient
`O_{X,x_z}/(I_E(z)+I_v(z))`.
The last comparison, needed to discharge the local zero-dimensional
hypothesis of the real arithmetic contribution, is the NEXT
proof bottleneck. It is not silently inferred from `Finite W`.

## 6. What has and has not been established

**New mathematical source-level reductions:**

- H×V finite support for every base place from actual finite E;
- the vertical fibre's actual globally defined ideal sheaf;
- finite intrinsic support of I_E+I_v;
- canonical fibre map W→X_v and both genuine stalk ideals;
- arbitrary-ideal Artinian criterion for finite local quotient length;
- Artinian and finite B-module length of B/vB by DRR reuse.

**Still open:**

1. identify the geometric fibre stalk with the quotient of
   original surface local rings by `I_E+I_v`, ensuring local
   length finiteness without a hypothesis;
2. prove `κ(x_z)` finite and the true base-to-surface residue
   extension identification and multiplicity;
3. prove flat pullback of prime v gives a regular effective
   Cartier divisor and decompose vertical fibre into its actual
   irreducible components with multiplicities;
4. extend from effective finite-flat horizontals to arbitrary
   height-one Weil primes, including self-adjunction;
5. construct the actual globally compatible Arakelov principal
   relation and Green metric, then join §3's true determinant
   insertion and §4 RR.
   
No original Faltings §3/§4/§5/§6 unconditional result is asserted
by this local finite-fibre sweep.

## 7. Focused verification queue (no root build)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardHorizontalVerticalFibreSupport.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalFibreIdealSupport.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardHorizontalVerticalLocalIdeals.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardHorizontalVerticalLocalLength.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteFlatVerticalQuotient.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardHorizontalVerticalFibreSupportAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalFibreIdealSupportAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardHorizontalVerticalLocalIdealsAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardHorizontalVerticalLocalLengthAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteFlatVerticalQuotientAudit.lean
```

Only after successful pinned `lean` typechecking and a real
`#print axioms` inspection should these be counted as kernel
verified. No changes to the checked umbrella root were made.
