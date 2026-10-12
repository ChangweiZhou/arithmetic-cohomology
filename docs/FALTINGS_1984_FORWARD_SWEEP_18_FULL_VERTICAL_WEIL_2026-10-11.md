# Faltings 1984 forward sweep XVIII — full vertical fibre, global Weil support, and Krull principal minimality

**Date:** 2026-10-11  
**Branch:** `codex/faltings-forward-vertical-components-20261011`  
**Pre-sweep HEAD:** `71a2a2131b863c17c9038496d0a9a2604ef8edca`  
**Upstream original Faltings branch:** `3a5e076362973c22f2c41097ca33964f65a6a639` (unchanged when checked).

**VERIFICATION GATE:** All changes here are **committed Lean source candidates**, not compiled, kernel-certified or audited declarations. The user requested continued mathematics and source development with compile issues ignored. No `lake` jobs, GitHub Actions, umbrella imports, or merges to `main` / original Faltings branch were made. Absence of `sorry` is only static inspection; it does not prove elaboration.

## Why this sweep changes the geometry

Sweep XVII constructed a finite integral Weil divisor supported on the vertical components that intersect the ACTUAL relative horizontal DRR Cartier divisor E. That is mathematically insufficient as a definition of the FULL vertical fibre divisor: E may miss components of a reducible fibre.

The correct support must come from the entire scheme-theoretic vertical fibre

```
X_v := C.f.fiber (originalFiniteBasePrime v)
j_v := C.f.fiberι (originalFiniteBasePrime v) : X_v → C.X.
```

We **reuse** `projectiveCurve_noetherianScheme`, `originalVerticalFibre_isClosedImmersion`, and pinned Mathlib's `finite_irreducibleComponents_of_isNoetherian` rather than invent an arbitrary component label Finset.

## Module A — all original vertical-fibre geometric components

`RequestProject/Faltings/Calculus/ForwardOriginalFullVerticalFibreComponents.lean`

Declarations:

- `originalVerticalFibre_isNoetherianScheme`: X_v is locally Noetherian as a genuine closed immersion into original C.X, and compact as a closed subspace of compact C.X.
- `originalVerticalFibre_irreducibleComponents_finite`: all irreducible components of X_v are finite in number.
- `originalVerticalFibre_genericPoints_finite`: pinned `genericPoints.finite` transfers the finite irreducible components to the unique generic scheme points.
- `originalVerticalFibre_allGlobalComponentPoints`: the actual image under j_v of **all** generic points of X_v, with NO reference to E.
- `originalVerticalFibre_allGlobalComponentPoints_finite`: the global component set is finite, not an arbitrary finite label.
- `originalVerticalFibre_allGlobalComponentPoints_overPrime`: the actual `Scheme.Hom.range_fiberι` property shows every component point maps to v in the ORIGINAL structure morphism C.f.
- `originalVerticalFibre_allGlobalComponentFinset` and its exact support equality.

The support-over-v proof deliberately reuses the pinned `Scheme.Hom.range_fiberι` instead of a fragile manually expanded pullback condition.

## Module B — full integral Weil divisor (distinct from E-visible)

`RequestProject/Faltings/Calculus/ForwardOriginalFullVerticalWeilDivisor.lean`

The precise non-automatic regular-model predicate

```
OriginalVerticalGenericCodimensionOne C v :=
  ∀ η : genericPoints X_v,
    ringKrullDim (O_(C.X, j_v η)) = 1.
```

is kept explicit. Projective flatness by itself does not guarantee a regular integral model. Under this condition the true generic-point map constructs elements of the **preexisting** reverse-sweep `section1HeightOnePoint C.X`.

Other declarations:

- `originalVerticalFibre_componentWeilPoint`: canonical genuine global height-one point corresponding to a fibre component.
- `originalVerticalFibre_componentWeilPoint_injective`: no component duplication, using the actual closed immersion's injectivity.
- `originalVerticalFibre_fullWeilSupport`, `_finite`, `_overPrime`, and `_fullWeilFinset`: true finite full support independent of E.
- `originalVerticalFibre_fullWeilDivisor`: an honest `FiniteWeilFormal (section1HeightOnePoint C.X)` with integer coefficients

```
    m_y(X_v) := (IsDiscreteValuationRing.addVal (O_X,y) (f_y#(r_v))).toNat.
    X_v^(Weil) := Σ_(η ∈ IrrComp X_v) m_(j_v η)(X_v) · [j_v η].
```

Each coefficient is the intrinsic original DVR order already constructed in Sweep XVI, not a supplied multiplicity list. True global codimension-one DVR local rings are required as honest integral regular-model hypotheses; `OriginalVerticalGenericCodimensionOne` is NOT silently discharged from projective flatness.

- `originalVerticalFibre_fullArakelovDivisor` embeds the finite divisor in the repository's existing formal Arakelov group with **zero archimedean coefficient**. This is *not* the Green-metrized vertical divisor normalization.

## Module C — coefficients are positive and support is EXACT

`RequestProject/Faltings/Calculus/ForwardOriginalFullVerticalWeilSupportExact.lean`

- `originalVerticalWeil_globalMultiplicity_pos`: from original `C.flat`, the chosen Dedekind base uniformizer remains nonzero in O_X,y; being over v it is nonunit, so its true DVR order is positive. The previous `globalMultiplicity_correct` equality converts to a positive natural number **without** interpreting ENat.toNat(⊤)=0.
- `originalVerticalFibre_fullWeilDivisor_coeff_generic`: actual component coefficient is exactly the previously source-defined intrinsic global DVR order.
- `originalVerticalFibre_fullWeilDivisor_support_eq`:
```
  support(X_v^(Weil)) = fullWeilSupport(C,v).
```
- `originalVerticalFibre_fullArakelovDivisor_parts`: finite part is X_v^(Weil), infinite part is literally 0.

Thus the candidate full divisor does not accidentally omit a true component because its coefficient casts to zero.

## Module D — Krull principal ideal theorem reduces the height-one gate

`RequestProject/Faltings/Calculus/ForwardOriginalFullVerticalHeightOneByKrull.lean`

The new pure algebra lemma

```
  A Noetherian local integral domain;
  π ≠ 0;
  maximalIdeal(A) ∈ minimalPrimes((π))
     ⇒ ringKrullDim(A) = 1
```

is proved from:

- pinned `Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes`;
- `IsDomain.minimalPrimes_eq_singleton_bot`;
- positivity of maximal-ideal height when it contains the nonzero π.

The source-specific predicate `OriginalVerticalGenericMinimalOverBase C v` requires that the original global fibre-component point `j_v η` be minimal over the TRUE pulled-back principal base uniformizer ideal in O_X,j_vη, not over an artificial divisor.

Then `originalVerticalFibre_genericCodimensionOne_of_minimalOverBase` derives the earlier `OriginalVerticalGenericCodimensionOne` condition using original C.flat, original Dedekind r_v and projective Noetherian stalk geometry.

**Precise residual geometry:** derive that this maximal-ideal minimality is true at every generic point of the genuine scheme fibre X_v. It should follow from matching the intrinsic fibre immersion-stalk ideal with the base-change principal ideal, together with the local generic-component/minimal-prime correspondence. The existing global `Scheme.IdealSheafData.ker_fst_of_isClosedImmersion` and original vertical ideal sheaf data are the appropriate inputs. Do not replace this geometric comparison with an unexplained hCodim theorem.

## Module E — the converse minimal-prime property for local Weil factors

`RequestProject/Faltings/Calculus/ForwardOriginalVerticalHeightOneMinimalPrime.lean`

For a Noetherian integral domain A and π≠0:

```
P prime, ht(P)=1, π∈P
  ⇒ P ∈ minimalPrimes((π)).
```

Proof: if a smaller prime Q still contains π, strict monotonicity of prime height yields ht(Q)=0, hence Q=(0) in the domain; this contradicts π≠0. Specialized to the true original vertical base scalar `originalSurface_canonicalVerticalEquationAt`, every irreducible local UFD factor t of π produces a minimal prime (t) over (π). This makes the E-visible UFD prime ideals algebraically compatible with the global special-fibre component classification.

**Residual comparison:** show these local minimal primes correspond to geometric generic points of X_v under the ORIGINAL closed immersion and local stalk quotient; then prove the earlier E-visible Weil divisor equals the restriction of the new full vertical Weil divisor to components meeting E. No arbitrary equality of two divisor coefficient tables should be assumed.

## Immediate continuation (follow the critical path)

1. Prove the ORIGINAL scheme-stalk base-change principal ideal
```
  ker(O_X,x → O_(X_v,z))
     = (C.f.stalkMap x)(maximalIdeal O_(Spec O_K,v))
     = ((C.f.stalkMap x)(r_v))
```
for z over x; use genuine affine-local pullback and pinned ideal/sheaf localization. This is a base-geometry step independent of the older extra horizontal hKernel equality.
2. Show the local scheme `O_(X_v,η)` at a generic irreducible-component point has the appropriate unique minimal prime, hence `OriginalVerticalGenericMinimalOverBase C v` under the honest integral model.
3. Connect `E-visible` to `full` by restricting the full support to components containing an original meeting point, using the genuine specialization map and minimal-prime equivalence from Module E.
4. Reindex the actual finite H×X_v arithmetic local-length sum over these global components with the already glued intrinsic `m_y(X_v)`. Do not assume a numeric pairing equality.
5. Only after the finite Weil/Cartier comparison, discharge the parallel `hKernel` source candidate and return to principal divisor/product-formula invariance, Green/adjunction normalization, determinant and full Faltings RR/Hodge/Noether.

**Not established by this sweep:** unrestricted regularity/UFD of projective-flat surfaces, unconditional global Weil-Cartier correspondence, `hKernel` closure, Green metric, Faltings Riemann–Roch or Noether formula. The new files must not be reported as Lean-certified.
