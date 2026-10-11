# Faltings 1984 forward sweep XVI — genuine global vertical component points and intrinsic multiplicity

**Date:** 2026-10-11.  
**Working branch:** `codex/faltings-forward-vertical-components-20261011`.  
**Previous branch head:** `626060c139b47e3f914bf8555c0fcac81df5c7fa`.  
**Upstream head (unchanged when checked):** `codex/faltings-branch` = `3a5e076362973c22f2c41097ca33964f65a6a639`.

**IMPORTANT:** This sweep was carried out as committed **Lean SOURCE WIP**, as requested without compilation. None of the new proof terms is a successful Lean elaboration, kernel verification, or axiom audit. No `lake` commands, GitHub Actions, main-branch edits, or upstream-branch rewrites were performed. Do NOT claim a completed proof of the full Faltings paper, Weil–Cartier equivalence or arithmetic RR from these drafts.

## New mathematical critical-path advances

### 1. Local height-one primes really represent GLOBAL scheme points

`ForwardStalkPrimeGlobalPoint.lean` reuses pinned Mathlib's existing
`Scheme.fromSpecStalk x : Spec(O_X,x)→X` and its preimmersion and stalk square:

- `surfaceStalkPrime_globalPoint_specializes`: the resulting genuine point (y) satisfies (y\rightsquigarrow x).
- `surfaceStalkPrime_globalPoint_injective`: different local primes yield different global points, without an arbitrary component-label injection.
- `surfaceStalkPrime_globalPoint_over_base`: if a local prime `p` contains the pullback of the maximal ideal of the base stalk `O_(S,f(x))`, the original (f:X→S) sends its global point (y) to (f(x)). The proof uses the genuine commutative `SpecMap_stalkMap_fromSpecStalk` square and maximality.
- `surfaceStalkPrime_globalPoint_over_base_of_uniformizer`: suffices to check the single genuine base-local uniformizer is in the local prime.

This sends local Weil factors into actual global surface POINTS, not a synthetic divisor support type.

### 2. Derive the ACTUAL vertical equation from the original surface geometry

`ForwardOriginalVerticalBaseScalar.lean` produces
(π_x=(C.f.stalkMap\,x)(r)) in the true original arithmetic surface stalk.

- Flatness of `C.f` implies regularity and nonzeroness of (π_x) whenever (r) is a regular element of the original base stalk.
- The equality of the pulled-back base scalar in `O_E,e` is proved by the pinned `Scheme.Hom.stalkMap_comp`, not assumed separately.
- The source-specific UFD/local-Cartier intersection theorem now **does not request independent `π≠0` or `hπBase` inputs**.

This reuses the original `C.flat` and `E.flat`, rather than imposing flatness on a fictional surface.

### 3. Dedekind-local DVR supplies a uniformizer: no arbitrary r

`ForwardOriginalBaseStalkUniformizer.lean` uses pinned
`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`
for the actual nonzero height-one prime v of the **number-field ring of integers** `O_K`. It uses the actual
`Spec.stalkIso` to transfer the principal nonzero maximal ideal of `(O_K)_v` to the scheme stalk `O_(Spec O_K,v)`.

The source theorem `originalFinitePrime_baseStalk_exists_regularUniformizer` constructs (r_v) satisfying

```
maximalIdeal(O_(Spec O_K,v)) = (r_v),
IsRegular(r_v).
```

`ForwardOriginalMeetingBaseUniformizer.lean` selects this genuine parameter at each actual original meeting z, then constructs the surface element `originalHorizontalVertical_actualBaseEquation C E v z`. Its nonzeroness follows from `C.flat`. Thus no free uniformizer, `hπNonzero`, or `hπBase` is passed to later source statements.

### 4. Every local factor gives a UNIQUE true vertical scheme point

`ForwardOriginalVerticalGlobalFactorPoints.lean` defines

```
originalSurface_irreducibleFactorGlobalPoint C x t ht
  := X.fromSpecStalk x (primeIdeal(t)).
```

It proves that it generizes x, and the *same* global point can only come from associated irreducible representatives; this uses the pinned preimmersion's injectivity.

For a factor (t\mid π_x), it proves (C.f(y_t)=v), by the true base-stalk maximal ideal and the genuine structural map. This is a **global vertical SUPPORT conclusion**, not a chosen support predicate.

### 5. Factor list is exhaustive among local height-one vertical primes

`ForwardOriginalVerticalFactorExhaustive.lean` proves a genuine algebraic statement:

For a Noetherian UFD A and a nonzero π,

```
P prime; height(P)=1; π∈P
    ==> ∃ irreducible t | π, with P=(t).
```

Primality forces one UFD factor into P; Krull's principal ideal theorem gives height one for (t); strict height monotonicity rules out (t) strictly contained in P. This closes **surjectivity** of the locally produced factor ideals onto all height-one local primes over π. They are no longer merely a subset of candidate components.

`ForwardOriginalVerticalGeometricFactorization.lean` composes these geometric mechanisms for the TRUE original H×V point z: under explicit integral/UFD assumptions and the original two Cartier-ideal generator identities, it produces a multiset of actual irreducible factors, actual height-one prime ideals, actual global vertical points, and

```
length_(O_X,x) O_X,x/(I_H+I_v)
    = sum_(local factors t) length_(O_X,x) O_X,x/(h,t).
```

No `hKernel` or asserted numerical pair value is an input to this local exact-sequence identity.

### 6. The set of global vertical components THROUGH x is finite

`ForwardOriginalVerticalGlobalComponentSupport.lean` defines the intrinsic subset of the ORIGINAL scheme X:

```
V_x(π) := { y | ∃ P⊂O_X,x prime, height(P)=1,
                    π∈P, y=X.fromSpecStalk(x)(P) }.
```

The finite canonical UFD factor multiset bounds this set, giving `originalSurface_verticalHeightOneGlobalPointSet_finite`. Specialized to the ACTUAL original base uniformizer equation at a true meeting point z, this is `originalHorizontalVertical_heightOneGlobalPoints_finite`.

The next theorem proves:

```
V_(x_z)(π_z) ⊆ C.f^{-1}({v}) ∩ {y | y specializes to x_z}.
```

Thus the new finite support consists of real global SCHEME POINTS over the true arithmetic finite prime, without any input `Finite` index type for hypothetical divisors.

### 7. An INTRINSIC global vertical Weil coefficient, independent of the uniformizer

`ForwardOriginalVerticalGlobalWeilOrder.lean` defines, for a true GLOBAL vertical point y over v with its actual local ring `O_X,y` a DVR,

```
m_y(X_v) :=
  IsDiscreteValuationRing.addVal(O_X,y)
    ((C.f.stalkMap y)(r_v)).
```

This is the natural intrinsic coefficient of the original vertical Weil divisor; it depends on the actual global point y, NOT on a chosen intersection point x or local UFD factorization at x.

The module proves from the original flatness of C that `m_y ≠ ∞`; it proves `m_y > 0` because (r_v) is a nonunit and the actual stalk morphism is local; and defines the correctly normalized `ℕ` coefficient. It also proves invariance under choosing a different original Dedekind uniformizer (r_v'), using equality of principal maximal ideals, associated generators and `IsDiscreteValuationRing.addVal_mul` / unit valuation zero.

**This is the key structural advance toward GLUING multiplicities across meeting points:** they can be compared against the canonical `m_y(X_v)` at the same global point.

## Remaining critical path (not quietly assumed)

1. **Actual model regularity and local UFD:** The original `ProjectiveFlatRelativeCurve` provides Noetherian, projective and flat geometry, but NOT automatic integrality, regularity or unique factorization of all local rings. Work in an explicitly honest regular integral arithmetic model context and derive the DVR/UFD consequences there.
2. **Local stalk codimension:** Prove that if (P\subseteq O_{X,x}) is height one and (y=X.fromSpecStalk_x(P)), then `ringKrullDim(O_X,y)=1`. This requires the canonical localized-stalk equivalence `O_X,y ≅ (O_X,x)_P`, and cannot be inferred from mere injectivity on points.
3. **Intrinsic coefficient comparison:** Under the actual local-stalk localization equivalence, show that the multiplicity of local irreducible factor `t` in π_x equals `m_y(X_v)` for (y=X.fromSpecStalk_x((t))). This will make the multiset factor coefficients independent of x and permit reindexing over honest global Weil-prime points.
4. **Actual Cartier generator sheaf data:** Derive that the original horizontal immersion-stalk kernel is locally principal from `E.cartier`, and the original vertical fibre-stalk kernel equals the ideal of the PRODUCED π_x using the base-change ideal sheaf and Dedekind localization.
5. **Existing hKernel verification:** The separate ambient-stalk branch's comparison between the original vertical surface-stalk kernel image and the horizontal finite-fibre stalk kernel remains uncompiled; reconcile it only when genuine proof terms are accepted.
6. **Global Weil–Cartier pairing:** Reindex the previously obtained whole-fibre arithmetic sum by the intrinsic global Weil coefficients, then join the genuine principal-divisor product formula and infinite-place Green normalization. This is BEFORE any complete Faltings RR/Hodge/Noether assertion.

No global Weil-Cartier isomorphism or final Faltings result is claimed in this source-only sweep. All new source stays on the isolated vertical-components branch.
