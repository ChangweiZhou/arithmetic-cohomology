# Actual Ext fundamental class and local conormal comparison

The actual equation-change determinant law, localization of the Yoneda fundamental class, and quotient-linear comparison with the dual conormal determinant are now checked. The local comparison retains the sign derived from the existing equation resolution. Agreement of these comparison maps on geometric overlaps and restrictions, and the ensuing geometric gluing, remain unfinished. S6 and canonical integral SERRE-lambda are not complete.

## Actual equation changes

[ExtEquationChangeFundamentalClass.lean](../RequestProject/SerreLambda/ExtEquationChangeFundamentalClass.lean) constructs the actual quotient map for equation families `g = a f` and proves, in every codimension,

```lean
(Ext.mk₀ (equationQuotientMap f g a ha)).comp
  (equationExtTopGenerator f hf) (zero_add n)
  = a.det • equationExtTopGenerator g hg
```

The comparison is induced by the actual exterior powers of the coefficient matrix on the existing recursive `EquationTerm` complex. The differential square, augmentation square and top determinant action are proved. Both families are assumed regular; the matrix need not be invertible. The empty-family branch is the genuine degree-zero Ext construction. The equation-change report and ten-name audit record its separate checks.

## Actual localization

[EquationYonedaBaseChange.lean](../RequestProject/SerreLambda/EquationYonedaBaseChange.lean) proves preservation of the actual short-exact extension classes and iterated Yoneda products by the exact scalar-extension functor. Its `equationExtExtendScalars` definition is exactly `Ext.mapExactFunctor (ModuleCat.extendScalars ρ)`, with flatness supplying the required exactness instance.

For a flat ring map `ρ`, let `e_q` be the checked isomorphism from the scalar extension of the actual retained syzygy to the actual syzygy over the new ring, and let `b` identify the scalar extension of the ambient coefficient ring with the new ring. The final theorem is

```lean
((Ext.mk₀ e_0.inv).comp
    (equationExtExtendScalars ρ hρ (equationExtTopGenerator f hf))
    (zero_add n)).comp
  (Ext.mk₀ b.hom) (add_zero n)
  = equationExtTopGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
```

Its name is `equationExtTopGenerator_extendScalars`. It covers all codimensions, including zero. The only equation-family hypothesis is the original regularity proof; regularity after flat change is derived. The quotient and coefficient isomorphisms come from the actual resolution, as documented in [the localization construction](S6_EXT_LOCALIZATION_2026-10-04.md). The formerly missing exact-functor consumer in that earlier checkpoint is now proved.

## Actual quotient-linear conormal comparison

[ExtConormalComparison.lean](../RequestProject/SerreLambda/ExtConormalComparison.lean) proves

```lean
equationExtConormalEquiv f hf :
  Ext (equationSyzygy f 0) (ModuleCat.of B B) n
    ≃ₗ[B ⧸ familyIdeal f]
  Module.Dual (B ⧸ familyIdeal f)
    (⋀[B ⧸ familyIdeal f]^n (familyIdeal f).Cotangent)
```

Here the source quotient-ring action is the existing genuine descent of the ambient-ring Ext action through its proved annihilator. The target is the actual dual exterior power of the actual module `I/I²`. No local comparison isomorphism is supplied as a hypothesis.

The orientation is fixed by the actual exterior adapter. If `η_f` is the existing recursive Ext generator and `ξ_f` is the functional taking the increasing-order conormal wedge to one, then

```lean
equationExtConormalEquiv f hf η_f
  = (-1)^(n*(n-1)/2) • ξ_f
```

The theorem `equationExtConormalEquiv_topExtMap` additionally computes the comparison on every positive-codimension cochain representative: transport the actual top cochain through the inverse of the proved exterior adapter, evaluate the increasing-order coordinate wedge, reduce the resulting scalar to `B/I`, and multiply the actual normalized dual-conormal functional. This proves the comparison's connection to the actual cochain construction rather than selecting its orientation by convention.

These local algebra results assume a commutative ring and a regular finite equation family. Flatness is needed for the localization map. They require no field, no noetherian hypothesis, and no new flatness or projectivity hypothesis on the geometric sheaf.

## Verification

The two new implementation files passed focused Lean 4.28.0 checks with unchanged sources and recursive inputs:

- `ExtConormalComparison-20261004T040105`, completed 04:01:15 UTC.
- `EquationYonedaBaseChange-20261004T040306`, completed 04:03:16 UTC.

[ExtFundamentalClassLocalizationAudit.lean](../RequestProject/SerreLambda/ExtFundamentalClassLocalizationAudit.lean) passed at 04:04:19 UTC in `ExtFundamentalClassLocalizationAudit-20261004T040349`. It prints nine endpoint types, the actual body of the scalar-extension wrapper, and nine axiom closures. Every closure uses only `propext`, `Classical.choice`, and `Quot.sound`.

The audited names are `equationExtExtendScalars`, `equationResolutionRow_extClass_extendScalars`, `equationExtension_extendScalars`, `equationTopExtGenerator_extendScalars`, `equationExtTopGenerator_extendScalars`, `equationExtTopQuotientLinearEquiv`, `equationExtConormalEquiv`, `equationExtConormalEquiv_generator`, and `equationExtConormalEquiv_topExtMap`. The earlier equation-change and localization-construction audits cover ten and seven names respectively. No full repository build is claimed.

## Remaining geometric consumer

For two regular presentations of the same ideal, the actual conormal change-of-basis matrix must be identified with the quotient reduction of the coefficient matrix, with the correct transpose convention. The proved actual Ext determinant law must then show that the two concrete `equationExtConormalEquiv` maps agree after the genuine quotient identifications. The localization class equality must likewise be paired with the actual conormal restriction maps. These are the specific overlap and restriction squares needed to glue to the existing S5B normal determinant line.

After that gluing, the geometric identification of the actual dual resolution, the chosen-embedding Serre comparison, its integral trace/codifferent compatibility, and canonical determinant-line coherence still require their actual maps and checks. The already published S3B, Čech, torsion, finite-model and shifted-dual results remain the established input to that assembly.
