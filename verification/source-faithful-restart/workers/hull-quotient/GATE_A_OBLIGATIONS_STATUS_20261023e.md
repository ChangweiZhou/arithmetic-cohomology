# Gate A status, 2026-10-23 (e) — migration continuation

Gate A remains **OPEN**. Its closing theorem was not checked, because `E` and `hJoint` are still
explicit hypotheses of the unchanged `GateAJointAssembly.jointNativeAt_of`.

## 1. Recovered omitted modules

The old export left out two modules: `GateAGraphCharacter` and `GateADoubleCover`. Both are in
`verification/source-faithful-restart/workers/hull-quotient/`. They were rebuilt using only:

* the supplied dependent files (`GateADoubleOriginal`, `GateAPointFixed`, `GateAPointValue`,
  `GateAPointContainment`, `GateAJointAssembly`). These files are **unchanged**;
* the restored library APIs (`TemperedFundamentalGroups.Andre.TateObject`, `QuadraticLevel`,
  `Tempered.Galois`, `Iut.EtaleTheta.TemperedCovering`, `Iut.Anabelian.TemperedAndre`,
  `Iut.Anabelian.AdicCompletion`, and the project modules `QuadraticCoverFibres`,
  `ActualOriginalThetaQEvaluationIntegral`, `LocalSourceBindingNativeScheme`).

These are reconstructions. They are **not** byte-identical copies of the lost originals. Their names
and signatures were fixed by what the unchanged dependents use. One example is
`GateATateModel.tateParameter_eq_root_pow`, which is stated in the field `K_v`, the form the
dependents need. Another is `GateATateModel.original_pm_false`, which the dependents use without a
namespace prefix.

* `GateADoubleCover`: the doubled cover `Ÿ`. It follows the library construction
  `TateObjectDouble` line by line, except that the single Kummer equation `t² = x − e` is replaced by
  the two-chart, everywhere-étale level of `UnramifiedQuadraticCover`, given by `UQDoubleData` with
  `f, g, y'`, `y'² = f g`, and `f, g` coprime. It provides `level'`, `level₂`, `Yddot`, `deck₂`,
  `isDeckTorsor₂`, `t₀`, `basePoint₂`, `character₂`, `piYddot`, `isOpen_piYddot`,
  `piYddot_le_ker_character` and `relIndex_le_two`. It deliberately does not import
  `TateObjectDouble`, because that would make the names in the dependents ambiguous.
* `GateAGraphCharacter`: the graph character `C` on the original `Π_X`. It is built as follows:
  * `origData` is the library `TateObject.Data` on the original coordinate ring, obtained from a
    Tate form. The original Tate form is `originalTateForm`, with `π = z^ℓ = √q` and the unit
    `b₆ = a₆(q)/q`.
  * `presCharacter` is the deck character of the Tate `ℤ`-cover. `presCharacter_exists_ne_one`
    shows it is nontrivial, using the library Theorem B `TateObject.exists_character_ne_one'`.
  * The library gives the deck character's image only as `nℤ` with `n ≠ 0`; the case `n = 1` is not
    available. `graphCharacter` is therefore the deck character normalised by the canonical map
    `nℤ ≅ ℤ` (`Iut.EtaleTheta.subgroupEquivInt`). This does not change the kernel:
    `graphCharacter_ker` says `Π_Y = ker C` is exactly the kernel of the deck character of `X₀`.
    The sign (orientation) comes from that canonical map. No further source-specific orientation is
    claimed.

## 2. Checked builds

All modules were compiled from source with the targeted script `scripts/gate_a_build.py`, which
rejects `sorry` and refuses to certify failed or blocked targets. The following passed:
`GateADoubleCover`, `GateAGraphCharacter`, `GateADoubleOriginal`, `GateAPointFixed`,
`GateAPointValue`, `GateAPointContainment`, `GateAJointAssembly`.

Axioms reported by `#print axioms`, each limited to `propext`, `Classical.choice` and `Quot.sound`:
`graphCharacter`, `graphCharacter_ker`, `originalTateForm`, the `GateADoubleCover` results,
`doubledH`, `doubledSubgroup_le`, `doubledH_relIndex_le_two`, `jointNativeAt_of` and
`branches_exist_of`.

## 3. `E` and `hJoint`: what remains

The precise conditional result now checked is:

```
GateAJointAssembly.jointNativeAt_of h27 D htwo w hw z E hJoint :
  ActualOriginalThetaJointPacket.JointNativeAt h27 D htwo w hw z
```

Its remaining hypotheses are:

* `E : CompatibleCoverEtaSystem h27 D w (projA h27 D htwo w hw) (graphCharacter h27 D htwo w hw z) (doubledH h27 D htwo w hw z)`
* `hJoint : ∀ i : GaussianLabel D, HasNativeThetaEvaluationAt … (i.val + 1) (originalPointResidue …) (markedGamma …) (doubledPointLift …) … E (tauScalar h27 D w).val (tauScalar h27 D w).property`

No term was constructed for either one. In particular, the trivial cocycle system would inhabit
`CompatibleCoverEtaSystem`, but it was **not** used: it is the split substitute that is explicitly
excluded.

**First missing concrete theorem.** This is what discharges premise `E` through the existing
`GateAEtaObjects.ThetaRootObjects.etaSystem`. The missing step is an inhabitant of

```
GateAEtaObjects.ThetaRootObjects h27 D w (projA …) (graphCharacter …) (doubledH …)
```

whose objects `Z N : TempObj (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)` are the
actual theta-root covers `Ÿ_N` of EtTh Prop. 1.1. Each one consists of a finite étale algebraic level
together with a topological covering of the special-fibre graph, and its generic fibre must be
identified with the `N`-th roots of `Θ̈`.

The project already has the formal side:
* the formal root covers over the formal chain (`GateAOriginalCuspRootCover`);
* the coherent all-`N` tower (`GateALevelTower`, `GateALevelCoherence`);
* the `μ_N`, deck and shift laws (`GateAFullAction`);
* the marked constants (`GateAMarking`).

There is no comparison between these formal (`Spf`) covers and objects of the original `TempObj`
presentation, either in the project or in the restored libraries. That comparison is the first
concrete theorem still to be proved. It would provide the fields `Z`, `lvl`, `smul`, `free`,
`semilinear`, `t`, `orbit`, `lvl_smul` and `lvl_t`.

Even with it, identifying the resulting class with the source difference between the Prop. 1.1
action and the Lemma 1.2 action would still have to be proved. After that, `hJoint` for that `E`
remains.

## 4. Sorry-warning option removed

The root `lakefile.toml` setting, and the `heights` package setting, that switched off `sorry`
warnings have been removed. The full closure of `GateAJointAssembly` was then rebuilt with the
targeted script. `sorry` warnings were enabled and are rejected, and the result was "all targets
built".
