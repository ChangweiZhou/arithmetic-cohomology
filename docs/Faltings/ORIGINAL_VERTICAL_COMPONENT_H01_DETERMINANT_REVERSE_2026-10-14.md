# Faltings gap-5 reverse iteration — original vertical H⁰/H¹ and determinant class

**Date:** October 14, 2026 (America/New_York)
**Branch:** `codex/faltings-branch`
**Starting commit:** `311311bcfa1aea3e0f67b1df76bfa73bd0480f58`

## 0. Acceptance gate — source-only

All eight new Lean modules in this round were authored and committed by
GitHub contents actions. **None has a Lean/Lake/kernel/CI acceptance receipt.**
Their eight matching `Verification/FaltingsOriginalVerticalComponent*Audit.lean`
files are unexecuted `#print axioms` probes. There is no local `lean`
or `lake` binary in the current execution container.

Do not mark these claims **R** (checked). Their status is **U** (uncompiled).
A source file with no `sorry` or `axiom` may still fail elaboration or
depend on previously uncompiled source. The earlier checked baseline is
unchanged. This note records genuine proof-candidate integration and the
precise residual theorem boundary, not a kernel-certified full RR.

## 1. Original geometry and deliberate distinctions

For `C : ProjectiveFlatRelativeCurve K` and a true vertical height-one
point `x` above finite prime `v`, retain

- `i := originalVerticalComponentImmersion C x v hx :
  C_v ⟶ C.X`;
- `I := i.ker`; `j := I.subschemeι : I.subscheme ⟶ C.X`;
- `e := originalVerticalComponent_nativeSubschemeIso C x v hx :
  C_v ≅ I.subscheme`, with **literal** `e.hom ≫ j = i`;
- `N` a genuine original line sheaf on `C.X`;
- `M := originalRegularModel_verticalPositiveTwist C ... N hN`;
- `Q_j := j_* j^* M`, `Q_i := i_* i^* M`.

The on-component Cartier source requires the explicit `[IsIntegral C.X]`,
local-regularity and stalk-dimension ≤2 hypotheses already stated in
earlier files; this iteration neither weakens nor invents replacements
for those hypotheses.

## 2. Original H⁰ and H¹, all-degree base-linear

`OriginalVerticalComponentSupportedCohomology.lean` applies the already
available

```
ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
```

to the **literal original** `i : C_v ⟶ C.X`, giving genuine
`O_K`-linear equivalences in **every** degree:

```
H^q(C.X, i_* L) ≃ H^q(C_v,L)
```

with the actual composite structure map `i ≫ C.f`.
Separate q=0 and q=1 declarations prevent accidental omission of H¹.
The same donor applies to the native `j` supported quotient.
The source also reuses

- `originalVerticalComponent_overBase`: the literal component
  projection factors through the actual scheme residue field k(v);
- `originalFinitePrime_schemeResidueFinite`: that residue field is
  finite, not a supplied abstract finite field or cardinality.

## 3. Correct [0,1] amplitude, without H¹=0

`OriginalVerticalComponentH2Vanishing.lean` derives, for an actual
line L on C_v,

```
H^q(C_v,L) = 0  (q >= 2).
```

Donors:
`originalVerticalComponentToFibre` is the genuine closed immersion
into the original projective curve fibre; `C_v` is proper over k(v)
(earlier actual geometry);
`SerreLambda.projectiveCurve_fiber_twoAffineCover` supplies the true
two affine opens of that original fibre;
`Archimedean.originalClosedImmersion_pushforward_isQuasicoherent`
proves quasicoherence of the actual fibre pushforward of L;
`SerreLambda.twoAffineCover_Hq_subsingleton` gives fibre H^q vanishing;
and `ClosedImmersion.closedImmersion_sheafH_equiv` transports back.

Thus this is NOT the false horizontal-type statement H¹(C_v,L)=0.
`OriginalVerticalComponentOriginalSupportedAmplitude.lean` transports
this bound to the literal original supported `Q_i`:
cohomological amplitude **[0,1]**.

## 4. Genuine finite supported H⁰ and H¹ without finite-flatness

`OriginalVerticalComponentSupportedFiniteness.lean` starts from the
existing exact native sheaf row

```
0 → twistDown(j,M) ≅ N → M → j_*j^*M → 0
```

and reuses

```
ProjectiveFiniteness.arithmeticCurve_Hq_finite
SheafCoh.finite_H_X₃_of_short_exact
TwistGeneration.module_baseAct_naturality
DRR.Divisor.closedImmersion_unit_epi
```

to derive actual `Module.Finite (O_K) (HR ... Q_j q)` in **all**
degrees, including q=0,1. The result does **not** assert H¹ vanishes,
and does not assume `RelEffCartierDivisor`.

## 5. The key over-X geometric bridge, not an abstract substitution

`OriginalVerticalComponentSupportedSheafIso.lean` uses the
existing `ClosedImmersion.pushforwardIsoRestrict` for scheme isos,
`Scheme.Modules.pullbackComp`/`pushforwardComp`,
`pullbackCongr`/`pushforwardCongr`, and the original
`e.hom ≫ j = i` to construct the actual sheaf isomorphism

```
Q_j = j_*j^*M ≅ i_*i^*M = Q_i
```

**on the same original surface**. This is enough to transport
the cohomology and the Picard determinant class, but by itself
does NOT yet prove the separate map-level square
`η_j M ≫ Q_iso.hom = η_i M`. That equality remains
an explicit normalization/canonical-projection subleaf.

`OriginalVerticalComponentOriginalSupportedH01.lean` applies the
already checked `PNCoh.HR_linearEquiv_of_iso` to this exact sheaf
iso and then the original `i` closed-immersion equivalence, deriving
finite O_K-cohomology of the **literal** C_v in all degrees. H¹
appears explicitly as a finite module and is not erased.

## 6. Original vertical determinant PICARD-CLASS identity (U)

`OriginalVerticalComponentDeterminantClass.lean` assembles

- finite H⁰/H¹ of both original line sheaves and supported Q_j,
- the genuine sheaf six-term long exact sequence,
- the existing full arithmetic-curve amplitude donor
  `SerreLambda.arithmetic_HR_subsingleton` for H²(X,N)=0,
  **without** assuming C.dimension=1 or a special P¹ embedding,
- `DRR.sheafLambdaClass_exact`, which retains Q_j H¹,
- `DRR.Divisor.curveLambda_congr` on the negative-twist iso.

The output is a source-level **Picard-class** identity

```
λ_X(M) = λ_X(N) * Det_O_K H⁰(Q_j) * (Det_O_K H¹(Q_j))⁻¹ .
```

`OriginalVerticalComponentOriginalDeterminantClass.lean` transports
the supported factor from native Q_j to literal Q_i via
`DRR.modDet_congr`, giving the intended original statement

```
λ_X(N(C_v)) = λ_X(N) * Det_O_K H⁰(C_v, i^*N(C_v))
                         * (Det_O_K H¹(C_v, i^*N(C_v)))⁻¹.
```

This is the **correct** proper vertical component determinant CLASS
statement and retains its genuine H¹. It is not a metrized
arithmetic-degree, logarithmic torsion Euler-length, numerical
intersection identity, or terminal Faltings RR theorem.

## 7. Precise next mathematical leaves (reverse gap 5)

1. **R certification:** compile each new module in dependency order,
   inspect the executed `#print axioms` and repair API/type errors.
   The new assertions cannot be promoted from U to R before that.
2. **Projection square:** prove the original *map* equality
   `η_j M ≫ Q_iso.hom = η_i M` for the actual restriction units,
   not merely the sheaf iso / class invariance already authored.
3. **Actual finite residue torsion:** identify how O_K acts through
   the scheme field k(v) on cohomology of the literal original
   component, prove annihilation/finite cardinality (or finite
   length) of its H⁰ and H¹, and derive the correct
   `log #H⁰ − log #H¹` with residue degree/log Norm normalization.
4. **Original component finite-field RR:** prove the actual
   `χ(C_v,L)=deg L+1−p_a(C_v)` (appropriately allowing
   reduced singular components if necessary), and original
   geometric adjunction/intersection formula.
5. **Metrized arithmetic RR:** identify the determinant norm on
   the genuine original insertion, check finite/infinite metric
   compatibility and derive the numerical vertical pairing
   increment `⟨C_v,2D+C_v−ω⟩/2`.
6. **Remaining global RR conditions:** horizontal Green
   same-insertion, archimedean scaling, arbitrary arithmetic
   divisor decomposition/principal relations. Theorem 3 RR,
   Noether, zeta/covering and separate 2021 analytic degeneration
   remain mathematically unproved.

Higher-level gap families 4 (Green/dual metric), 3 (Sym²),
2 (nonaffine quotient), 1 (arbitrary-open invariant equalizer)
are unchanged this round.

## Source and audit inventory

New files:
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentSupportedCohomology.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentH2Vanishing.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentSupportedFiniteness.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentDeterminantClass.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentSupportedSheafIso.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentOriginalSupportedH01.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentOriginalDeterminantClass.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentOriginalSupportedAmplitude.lean`
- and their eight narrow `Verification/FaltingsOriginalVerticalComponent...Audit.lean` probes.

No new branch, bulk merge, unrelated reuse implementation, or Lean
compilation was performed. The original finite residue field and
projective-fibre donors and the DRR six-term theorem are used via
their existing imports on the Faltings tree.
