# Faltings 1984 — forward sweep XVII: original global Weil components and multiplicity gluing

**Date:** 2026-10-11  
**Working branch:** `codex/faltings-forward-vertical-components-20261011`  
**Starting commit:** `c1103d9075ba0255a90465910a019ece37aa3c63`  
**Upstream parallel branch:** `codex/faltings-branch`, unchanged at `3a5e076362973c22f2c41097ca33964f65a6a639`.

**STATUS WARNING:** Every new Lean declaration in this sweep is a **SOURCE-ONLY PROOF CANDIDATE**, not compiled or Lean-kernel certified. The user explicitly requested iterations to continue without compilation. No GitHub Actions, `lake build`, umbrella imports, merges, or edits to the original Faltings branch and `main` were made. Absence of `sorry` does not establish correctness; transports in the stalk square are particularly vulnerable to elaboration errors.

## 1. Repository synchronization and nonduplication

Reused the previous Faltings-forward branches:

- The original `ProjectiveFlatRelativeCurve K` with genuine `C.X` and `C.f`.
- The original DRR `RelEffCartierDivisor C.f`, its true closed immersion, finite/flat structure and finite meeting `W_v`.
- The source-defined original local H×V quotient length `length_{O_X,x}(O_X,x/(I_H+I_v))`.
- The vertical-base uniformizer, constructed via pinned Mathlib's Dedekind-local DVR and `Spec.stalkIso`, and original flatness.
- Sweep XV's UFD factorization and height-one principal-ideal factor support, and original finite arithmetic factor-mass decomposition.
- `section1HeightOnePoint C.X` and `FiniteWeilFormal` in the EXISTING reverse-sweep `Section1SurfaceGeometryReverse.lean` and `FormalArakelovDivisor.lean`. No new numeric pairing model was introduced.

## 2. CANONICAL stalk-localization ring equivalence, and true global codimension one

**New source:** `ForwardOriginalStalkPrimeLocalization.lean`.

For any scheme X, point x and `p : PrimeSpectrum O_(X,x)`, set `y := X.fromSpecStalk x p`.

The local affine-germ homomorphism is a localization in pinned Mathlib, hence flat. Its map of affine spectra followed by the genuine open immersion of the selected affine neighborhood is flat, so the canonical `fromSpecStalk` morphism is FLAT. This morphism is also a PREIMMERSION in the same pinned version, hence SURJECTIVE on stalks. A flat local ring map is faithfully flat and INJECTIVE. Therefore the actual map `O_(X,y)→O_(Spec O_(X,x),p)` is bijective, with no extra isomorphism assumption.

Composing with Mathlib's literal `Spec.stalkIso` gives the candidate theorem

```
originalSurface_stalkAtGlobalPrimeEquivLocalization X x p :
  O_(X,y) ≃+* Localization.AtPrime p.asIdeal.
```

Taking Krull dimensions and using `IsLocalization.AtPrime.ringKrullDim_eq_height` yields

```
ringKrullDim (O_(X,y)) = p.asIdeal.height.
```

In particular a locally produced HEIGHT-ONE prime is a true global codimension-one point in the exact `section1HeightOnePoint X` predicate. This is stronger than the previous fact that it merely generizes x.

**New source:** `ForwardOriginalGlobalWeilPointBridge.lean` takes this theorem into the LITERAL preexisting `section1HeightOnePoint C.X` subtype for the original arithmetic surface, including irreducible UFD factors; the map of local primes is injective by the pinned original preimmersion.

## 3. Valuation invariance and LOCAL UFD factor counts

**New source:** `ForwardOriginalVerticalDVRLocalizationOrder.lean` proves normalized DVR valuations respect a genuine ring equivalence `B≃+*L`. It derives this by factoring any nonzero element as unit times a power of a DVR uniformizer (pinned `IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`), then comparing both actual `IsDiscreteValuationRing.addVal_def` evaluations.

Consequently, the GLOBAL original vertical order `m_y(X_v)=ord_{O_X,y}(f_y^#r_v)` is transferred to its CANONICAL local ring `(O_X,x)_p` without an independently chosen valuation normalization.

**New source:** `ForwardOriginalUFDLocalDVRFactorCount.lean`.

Let A be an original UFD stalk, `p=(t)` for an irreducible t, and suppose the true localization `A_p` is a DVR (a genuine regular-integral model condition). Pinned Mathlib's `Localization.AtPrime.map_eq_maximalIdeal` proves that the image of t is a DVR uniformizer, of order ONE. For any other irreducible factor s:

```
ord_(A_p)(s) = 1  if Associated s t,
ord_(A_p)(s) = 0  otherwise.
```

The zero case uses actual invertibility outside p (`IsLocalization.AtPrime.isUnit_to_map_iff`), not an assumed valuation rule. Multiset induction and `addVal_mul` then derive, for the genuine UFD factorization `π=prod(f)*unit`,

```
ord_(A_p)(π) = f.countP(fun s => Associated s t).
```

The RHS is the honest factor multiplicity, including repeated factors.

## 4. Scalar naturality from the ACTUAL original arithmetic surface

**New source:** `ForwardOriginalVerticalStalkSpecialization.lean` derives that, for a generization y specializing to x with `C.f(y)=C.f(x)=v`,

```
(O_X,x -> O_X,y)(f_x#(r_v)) = f_y#(r_v).
```

It uses the *original* `Scheme.Hom.stalkSpecializes_stalkMap_apply` and the fact that specialization between equal base points induces the identity (pinned `stalkSpecializes_refl`).

**New source:** `ForwardOriginalStalkPrimeLocalizationNaturality.lean` supplies the complementary candidate canonical localization square:

```
alpha_p( (O_X,x -> O_X,y)(a) )
   = algebraMap (O_X,x) ((O_X,x)_p) a.
```

It is constructed from the pinned `Scheme.stalkClosedPointTo_fromSpecStalk`, naturality of stalk maps along specialization, `StructureSheaf.toStalk_stalkSpecializes` and `Spec.stalkIso`. No abstract `hCompatibility` is an assumption of this last geometric theorem.

**Elaboration hotspot:** exact equality transports around `fromSpecStalk(closedPoint)=x`, and the identification of `stalkClosedPointIso` with `StructureSheaf.toStalk`. This theorem needs focused kernel checking before it can discharge anything in the ACCEPTED graph.

## 5. Intrinsic GLOBAL vertical order equals local factor count, with chart overlap

**New source:** `ForwardOriginalGlobalLocalWeilMultiplicityComparison.lean` first isolated the only remaining scalar-naturality condition as a conditional endpoint. It did NOT add arbitrary `hLength`, an arithmetic pairing or a numerical equality as a hypothesis.

**New source:** `ForwardOriginalWeilGlobalMultiplicityCanonical.lean` uses the derived candidate naturality square instead, and uses the pinned canonical factor multiset

```
UniqueFactorizationMonoid.factors
  (originalSurface_canonicalVerticalEquationAt C v x hx)
```

so it no longer takes a chosen factorization, unit, `π≠0`, or `hScalarNaturality` from its caller.

If t is a true factor, y the actual global codimension-one point represented by (t), and the true O_X,x is a UFD and O_X,y a DVR, its candidate conclusion is:

```
m_y(X_v) = count_{s∈factors(π_x)} [Associated s t].
```

The natural-number variant is safe because `C.flat` proves `m_y ≠ ∞` before ENat.toNat.

**New source:** `ForwardOriginalWeilMultiplicityGluing.lean` takes two original crossing points x₁,x₂ and factors t₁,t₂ whose GLOBAL `section1HeightOnePoint` labels are equal. Comparing their local factor counts to the SAME intrinsic global valuation m_y proves the counts agree. This is the desired *chart-overlap* independence for local Weil multiplicities, conditional only on actual regular-integral model hypotheses and the uncompiled predecessor chain.

## 6. TRUE finite global Weil support meeting E, and a finite integral divisor

**New source:** `ForwardOriginalMeetingGlobalWeilSupport.lean` defines

```
S(C,E,v) :=
  ⋃_{z∈(E.ι≫C.f).fiber(v)}
    { y : section1HeightOnePoint C.X |
      y arises from a height-one local prime
      of O_(X,x_z) containing the original π_z }.
```

Its finiteness follows by the ACTUAL finite scheme `W_v`, finite original UFD factors at every z and finite unions, not by a chosen artificial finite label type. It proves every global Weil point in S maps to v.

**New source:** `ForwardOriginalMeetingVerticalWeilDivisor.lean` constructs the honest FINITELY SUPPORTED INTEGRAL formal Weil divisor

```
D_(v,E-visible) := Σ_{y∈S(C,E,v)} m_y(X_v) [y]
    : FiniteWeilFormal (section1HeightOnePoint C.X)
```

and embeds it using `includeFinite` into the repository's existing `section1ArakelovDivisor C` type with zero infinite-place coefficient. Every m_y is computed from the *true* original global stalk DVR and original base scalar; none is a supplied numerical table.

**Critical mathematical caveat:** the divisor above contains only components of X_v MEETING E. A horizontal section can miss components of a reducible fibre; thus **D_(v,E-visible) is not asserted equal to the entire vertical Weil divisor X_v**.

## Immediate next mathematical dependencies

1. **Original Cartier stalk generators.** Prove directly from the genuine `RelEffCartierDivisor.cartier` and the true base-change `Scheme.IdealSheafData` that at each crossing x both original immersion stalk kernels have the intended horizontal/vertical local equations. No numerical arithmetic pairing hypotheses.
2. **Full vertical Weil divisor.** Construct the finite set of ALL codimension-one components of the whole fibre X_v, not only those meeting E, using the original Noetherian/proper fibre and regular-integral model context. Give coefficients by the intrinsic `m_y(X_v)`, then prove restricting that full divisor to E recovers `D_(v,E-visible)`.
3. **Finite pairing identification.** Reindex the earlier actual local-intersection/Cartier factor sums over those true global Weil primes, using the newly derived chart-independent `m_y(X_v)`. This is the bridge from whole-fibre finite log-cardinality to the genuine global Cartier–Weil intersection pairing.
4. **Remove original hKernel.** The separate ambient-stalk branch has a candidate sheaf/localization proof of the exact original H×V kernel base change, still UNCOMPILED. Only a genuine pin-version Lean kernel check justifies unconditional finite local-length claims.
5. **Principal divisors and metrics.** Reuse the existing number-field product formula, then establish principal invariance on the actual surface, archimedean Green/adjunction metric normalization, determinant insertion and the Faltings RR/Hodge/Noether results. None is claimed proved by this sweep.

No verified compilation, axioms audit, CI, or merge was performed. All work remains isolated on the specified branch.
