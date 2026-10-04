# Actual equation resolution under localization

As of 2026-10-04 03:49 UTC, the existing finite equation resolution has a checked scalar-extension comparison, including all retained syzygies, every short exact row, and the normalized terminal functional. These results supply the concrete localization input to the geometric Ext comparison. Transport of the Yoneda fundamental class by `Ext.mapExactFunctor` is a separate, unfinished consumer at this checkpoint. S6 is not complete.

## Checked construction

For commutative rings `B`, `S` and a ring map `ρ : B →+* S`, [ExtEquationLocalization.lean](../RequestProject/SerreLambda/ExtEquationLocalization.lean) constructs coefficient change on the original recursive `EquationTerm`. It preserves the existing equation order, commutes with the actual signed differential, and sends the original top generator to the corresponding generator over `S`. The scalar-extension equivalences are actual `ModuleCat.extendScalars` isomorphisms; their differential square is `equationTermExtendScalarsIso_d`. The term comparison and top-vector identity do not require flatness.

For `hρ : ρ.Flat`, [ExtEquationLocalizationRows.lean](../RequestProject/SerreLambda/ExtEquationLocalizationRows.lean) constructs

```lean
equationSyzygyExtendScalarsIso ρ hρ f q :
  (ModuleCat.extendScalars ρ).obj (equationSyzygy f q) ≅
    equationSyzygy (ρ ∘ f) q
```

The positive syzygies use the actual image factorization of the differential. Flatness preserves its inclusion monomorphism. Degree zero uses the cokernel property of the actual first retained row, including the actual equation quotient. The explicit projection and inclusion squares give

```lean
equationResolutionRowExtendScalarsIso ρ hρ f q :
  (equationResolutionRow f q).map (ModuleCat.extendScalars ρ) ≅
    equationResolutionRow (ρ ∘ f) q
```

No regularity hypothesis is needed for these image and quotient comparisons.

[ExtEquationLocalizationTop.lean](../RequestProject/SerreLambda/ExtEquationLocalizationTop.lean) proves `equationFamily_regular_of_flat`: the existing regular-equation-family hypothesis implies the corresponding hypothesis after flat coefficient change. It also proves the actual normalized terminal-functional square. Writing `F = ModuleCat.extendScalars ρ`, `e_q` for the syzygy isomorphism, `b` for the coefficient-ring isomorphism, and `φ_B`, `φ_S` for the existing normalized maps from the terminal syzygies,

```lean
F.map φ_B ≫ b.hom = e_(k+1).hom ≫ φ_S
```

This is `equationTopSyzygyFunctional_extendScalars`. Its displayed type permits both regularity proofs; the second is supplied by `equationFamily_regular_of_flat` in a concrete localization application.

## Verification

All three implementation files passed focused Lean 4.28.0 checks with unchanged source and recursive inputs. No full repository build is claimed.

| File | Passing run | Completed UTC |
| --- | --- | --- |
| ExtEquationLocalization | `ExtEquationLocalization-20261004T033529` | 03:35:39 |
| ExtEquationLocalizationRows | `ExtEquationLocalizationRows-20261004T034412` | 03:44:22 |
| ExtEquationLocalizationTop | `ExtEquationLocalizationTop-20261004T034604` | 03:46:15 |
| ExtEquationLocalizationAudit | `ExtEquationLocalizationAudit-20261004T034910` | 03:49:20 |

The [focused audit](../RequestProject/SerreLambda/ExtEquationLocalizationAudit.lean) prints seven complete endpoint types and checks their axiom closures: `equationTermCoeffMap_d`, `equationTermBaseChange_top_generator`, `equationTermExtendScalarsIso_d`, `equationResolutionRowExtendScalarsIso`, `equationFamily_regular_of_flat`, `equationTopCoordinate_extendScalars`, and `equationTopSyzygyFunctional_extendScalars`. Every closure contains only a subset of `propext`, `Classical.choice`, and `Quot.sound`.

## Exact remaining consumer

The desired next equality starts with the existing actual `equationExtTopGenerator f hf`, maps it by the exact functor `F`, and transports its two endpoints by the actual quotient and coefficient-ring isomorphisms:

```lean
((Ext.mk₀ e_0.inv).comp
    ((equationExtTopGenerator f hf).mapExactFunctor F) (zero_add n)).comp
  (Ext.mk₀ b.hom) (add_zero n)
  = equationExtTopGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
```

The missing link at this checkpoint is preservation of the actual short-exact extension class and its iterated Yoneda product by `Ext.mapExactFunctor`, including degree-zero and composition compatibility. The term, row and terminal-functional comparisons above do not assume that equality.

Equation-change determinant naturality is proved separately in `ExtEquationChangeFundamentalClass.lean`. Connecting the resulting actual local Ext groups to the existing dual-conormal determinant line must still retain the proved equation-order sign, commute with restrictions, and glue. The later geometric Serre assembly and canonical integral determinant-line coherence remain separate obligations.
