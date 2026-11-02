# Adversarial review: `ForwardJorgensonM0.lean` (branch `jorgenson/branch`, commit 375f33649)

Scope: `jorgenson_theorem_3_13_M0`, `_M0'`, `_M0_closure` and their hypothesis structures.
Method: read the file, its definitions (`GeometricSurface`, `Admissible`, `SymplecticMarking`,
`IsSpinCharacteristic`/`spinQuadratic`, `thetaCharNormSq`, `paperJ`, `CitedInputC3`, `C4`,
`GenusLawCurves`), and the paper (§1 Thm 1.2/Def 1.3, Prop 2.2, Thm 3.13 proof, Thm 6.3). Two
scratch files were compiled with `lake env lean` (no repo edits):
* `scratchpad/m0rev/Ax.lean`: `#print axioms` for all three M0 theorems, `P1Model.J_eq`,
  `TateModel.J_eq_zero` and `p1Surface_J_eq_a0`. Each uses only `propext`, `Classical.choice`
  and `Quot.sound`. There is no `sorry` and no axiom.
* `scratchpad/m0rev/Closure.lean`: `closureClause_of_m0`. It compiles (see Major 1).

## UPDATE (commit 4edb756d3): the `_noP1` versions and the hunt for whole-structure traps

### What changed
* I missed this in my first pass and listed `P1Normalization` as "provable". The other worker is
  right: `not_P1Normalization` (`ForwardJorgensonM0P1.lean:229`) refutes it, because `conformal`
  equates whole `AtlasMetric` records, off-target weights included.
* So `jorgenson_theorem_3_13_M0` and `_M0'` are vacuous.
* **`jorgenson_theorem_3_13_M0_closure` is vacuous too.** It takes `hN : P1Normalization`
  (`ForwardJorgensonM0.lean:945`) and goes through `pairSupply … hN`. There is no `_closure_noP1`
  version. **Fix:** add `jorgenson_theorem_3_13_M0_closure_noP1` (replace `pairSupply` by
  `pairSupplyNoP1`). Otherwise the closure variant should not be cited at all.
* The `_noP1` theorems (`ForwardJorgensonM0P1.lean:352, 359`) depend on `SupplyOfPairs`,
  `FayBaseData`, `LowGenusModels`, `CitedDeligne`, `CitedJoLu`, `CitedTheta` and
  `GluingC4`/`GluingGate`. The P¹ step is now proved: `P1NormalizationOnTargets` is inhabited and
  `P1Model.J_eq_uncond` holds.
* **Major 1 still holds for the noP1 setting.** Scratch file
  `scratchpad/m0rev/ClosureNoP1.lean` compiles against the new file. It proves `ClosureClause`
  from the `_noP1` hypotheses (no `hN`) with a non-geometric `q`. So `ClosureClause ⇔ C2` holds
  given the remaining hypotheses.

### Search for more off-target / whole-structure traps

I checked every equality between structures, and every universal quantifier over free fields,
in the remaining hypotheses.

| Location | Equality / quantifier | Trap? | Reason |
|---|---|---|---|
| `TateModel` (`M0.lean:180–185`): `X = fibreSurface tateBase τ … A Ω α β` | whole `GeometricSurface` record, **including `metric : AtlasMetric`** | **Fragile, but satisfiable** | See (T1) below |
| `LowGenusModels.tate21B₁`, `tate32B₀` (`:629–630`): `TateModel (base₁ …)` | `baseSurface S₁ Q₁ hcharts₁ A₁ … = fibreSurface …` | **Fragile, but satisfiable only by one specific choice of `A₁`** | (T1) |
| `LowGenusModels.tate21F₀` (`:627–628`) | `fibreSurface B₀ (τ m) S₀ Q₀ … A₀ … = fibreSurface tateBase τ tateP1Atlas tateP1Spin … A …` | no | same constructor on both sides: take `B₀ := tateBase`, `S₀ := tateP1Atlas`, `Q₀ := tateP1Spin`, `e := tateE1/2`; the remaining fields are proofs or the existential `A, Ω, α, β` |
| `P1Model` (`:203–206`), `LowGenusModels.p1B₀` | `base₀ = baseSurface tateP1Atlas tateP1Spin tateP1_hcharts A₀ Ω α β` | no | same constructor: take `S₀ := tateP1Atlas` and the existential `A₀ :=` the pair's `A₀` |
| `FibreMarkingInput.fay_a/fay_b/base_a/base_b` (`FibreMarkingAssembly.lean:109–112`) | `h ▸ (aE a).chain = N.oldA a` and `m.a i = toBaseLoop (aE i)`: whole `ChartChain` / `EmbeddedLoop` records, so curve values off `[0,1]` count | no, but it constrains the choice | `aE` is chosen per input, and `mB` is a field of `FayPairData`, so take `mB.a i := toBaseLoop (aE i)` with `aE.chain := N.oldA`. This forces the base marking's loops to be *literally* Fay's chains, consistent with `hΩ`. Only a problem if someone builds `mB` independently. |
| `MatchedMarkedDisks` (`CitedInputs.lean:229–237`) | pointwise on `closedBall 0 1` | no | on-target only (provided the marked charts' targets contain the closed unit disk) |
| `Admissible` (`M0.lean:107–114`) | `period = periodMatrix m`; `charα/β = ε/2` | no | finite-index data; nothing off-target |
| `CitedDeligne.c1/c2` over all `GeometricSurface`s, with free off-target metric weights and free off-overlap `SpinAtlas.change` | Could J depend on junk, making C1 false? | no | `surfacePaperJ_congr` (`TateGenusOneVanishing.lean:168`): J depends on the metric only on chart targets. `spinLineCoeff` truncates `Q.change` to the transition source (`SurfaceSpinAnalyticAtlas.lean:35`), and so does `spinCocycle`. |
| `FayPairData.hΩ`, `hb`, `hfc` | matrix and characteristic equalities on finite types | no | `hfc` still has the τ-sign-class constraint (minor m4) |

**(T1), checked by unfolding definitions.** `TateModel (base₁)` needs
`CitedInputs.baseAtlasMetric S₁ hcharts₁ A₁ = plumbingSpinAtlasMetric … A` as records, i.e. their
weights agree at every `z ∈ ℂ`, off the targets too.
* Left side: `(baseAtlasMetric …).weight i z = A₁.weight ⟨S₁.chart i, _⟩ z`
  (`CitedInputs.lean:121`).
* Right side: `(graftedMetric … A).rechart (differentialChart …)`, whose weight is
  `readWeight d i z`. That value is a junk-but-deterministic expression in `(d i).symm z`, the
  chosen cover index `k`, and `deriv ((d i).symm.trans (c k))` (`ConformalMetricRead.lean:20`).
  It depends on the index `i` **only through the chart `d i`**.
* Hence `A₁ := (graftedMetric … A).rechart baseMetricChart …` (the grafted metric read in every
  maximal-atlas chart of `Fiber tateBase τ₀`) gives weights that agree definitionally at every
  `z`. The remaining fields are proofs.
* So the hypothesis is satisfiable, but only for this precise `A₁`.
  * Any `A₁` that agrees on targets but was built differently (an independently written round or
    grafted metric) makes `tate21B₁` / `tate32B₀` **false**, the same failure as
    `P1Normalization`.
  * `MatchedMarkedDisks` must then be met by choosing the P¹ background `A₀` (pair 0) and the
    genus-2 base background (pair 1) to match on the disks. That is possible because those are
    free.
* **Fix (recommended, cheap):** weaken `TateModel` to equality of carrier, atlas and spin plus
  target-wise agreement of the metric weights, and move the J-equality onto `surfacePaperJ_congr`.
  `TateModel.J_eq_zero` only needs J. Doing the same for `P1Model` would make it robust as
  well.
* I did not build this witness in Lean. The claim rests on `rechart := A.readWeight d`
  (`ConformalMetricRechart.lean:61–64`) and the shape of `readWeight`.

### Revised status
* **Blocker:** `_M0`, `_M0'` and `_M0_closure` are vacuous (`hN`). `_M0_closure` has no noP1
  replacement (see the fix above).
* For `_noP1` / `_M0'_noP1`: I found **no further contradiction**. The remaining risks are:
  * (T1) fragility of `TateModel` and `LowGenusModels` (major; fix above);
  * Majors 2–4 below (C3 broader than its citation; C1 bundling invariances and the unverified
    q ↔ characteristic convention in genus ≥ 2; no inhabitant of the data structures).

  The `ClosureClause` issue (Major 1) applies once a `_closure_noP1` exists.
* In the table further down, the row "`P1Normalization` | provable" is **superseded**: it is
  unsatisfiable as stated, and its on-targets form is proved (`p1NormalizationOnTargets`).
  Minor m2 is likewise superseded.

## Verdict (original pass, before the update; read with the corrections above)

I found no blocker. The hypotheses do not contradict each other. None of them is circular in the
sense of restating the conclusion. In the intended model (the formal J equals the genuine
analytic invariant), each one is a true mathematical statement, with the caveats below. The
Lean proof from hypotheses to conclusion is sound, so a counter-model would require a false
hypothesis. I could not build one, and §"Vacuity analysis" argues that none exists.

The class covered is broad in genus ≥ 2 and thin in genus ≤ 1. Two items are not what they
claim to be:
* `ClosureClause` is C2 in disguise (proved in scratch).
* `CitedDeligne.c1/c2` silently carry several provable but unproved invariance statements, plus
  one convention (spin quadratic form ↔ θ-characteristic) that is not verified in genus ≥ 2.

## Vacuity analysis (task items 1 and 4)

### What `Admissible` pins down (`ForwardJorgensonM0.lean:107–114`)
* `period` and `charα/β` are not free. They are `periodMatrix m` and `ε/2` for the spin
  characteristic `ε = (q(aᵢ), q(bᵢ))` of `X.spin` with respect to some marking `m`, of rank
  `genus` (`GenusEqMarkingCard`).
* `SymplecticMarking` (`Theta/Core/Marking.lean:137–158`) is strong enough:
  * (γ) makes `[aᵢ],[bᵢ]` a ℤ-basis of the period lattice;
  * (α) and (β) then force the intersection matrix to be the standard J, with orientation (the
    hermitian form determines the antisymmetric pairing on `V ⊕ V̄`);
  * (β) also makes the A-periods injective, so with `card = genus` the normalized basis exists
    and `periodMatrix` is never the junk `0`. This is provable and not needed as a hypothesis.

  So markings are genuine symplectic bases.
* `metric` is a genuine conformal metric (`AtlasMetric.transform`, `ConformalAtlasMetric.lean:88`).
  `atlas` is a genuine finite holomorphic atlas, `spin` a genuine `L² ≅ K` cocycle, and `genus`
  is `finrank` of the holomorphic 1-forms (`Theta/Core/Sections.lean:180`). `h⁰(S) = 0` is
  required, which excludes odd spin structures.

### Does J depend only on the genus over `Admissible`? (C1/C2 truth)
Four free choices remain. In the intended model J is independent of each:

1. **Metric.** This is proved for conformal changes on a fixed atlas
   (`surfacePaperJ_metric_independent''`, `ZeroModeInvarianceTate.lean:31`, under `h⁰ = 0` and
   connectedness). That any two `AtlasMetric`s on one atlas are conformal is *not* proved in
   general. It is even assumed for P¹ (`P1Normalization.conformal`, `:222–225`). It is easy,
   since `W = log(A₀/M₀)` works.
2. **Atlas, and biholomorphic copies.** The infrastructure exists: `AtlasIndependencePartition`,
   `…Restrict` (`spectralInvariants_of_common_atlas`), `…Biholomorphic` (pullback),
   `…Transport` and `…Spectral`. No theorem assembles these at the `GeometricSurface` level
   ("biholomorphic, with isomorphic spin structures ⇒ same J"). Also unproved: two `SpinAtlas`es
   on one atlas whose cocycles differ by a locally constant ±1 coboundary give the same J.
3. **Marking.** Under `M ∈ Sp(2g,ℤ)`, `(det Im Ω)^{1/2} |θ[ε](0,Ω)|²` is invariant once the
   characteristic transforms by the affine law `ε ↦ Mε + diag(…)`. This is the same law that
   the intrinsic quadratic form `q` obeys, because `q(x+y) = q(x)+q(y)+x·y`. So the J of
   `(X, S, m)` does not depend on `m`. This is classical and unproved here.
4. **Spin structure: the specific question.** The paper's `S` is the Riemann-constant theta
   characteristic of the chosen marking (p. 6: "S corresponds to … the vector of Riemann
   constants"), which is characteristic `[0,0]`, and Thm 1.2 uses `θ(0,Ω)` with zero
   characteristic.
   * M0's class contains every even `S` with `h⁰ = 0`, paired with `θ[ε(S,m)]`.
   * This is **not a gap**. `Sp(2g,ℤ)` acts transitively on even characteristics, so for any
     even `S` there is a marking `m'` for which `S` is the Riemann-constant spin structure. Thm
     1.2 for `(X, m')`, plus item 3, gives the same constant. Equivalently, Faltings's
     `‖θ‖(L)` at the 2-torsion point `S − Δ` is `(det Im Ω)^{1/2}|θ[ε](0)|²`.
   * So the theorem holds for every even `S` with `h⁰(S) = 0`. J does **not** differ between
     even spin structures, *provided* the characteristic attached to `S` is the right one.
   * **Convention check (genus 1, done by hand).**
     * On `ℂ/(ℤ+τℤ)` the Riemann-constant `S` is the 2-torsion point `(1+τ)/2`, where `θ₃`
       vanishes. Its flat multipliers are `(−1,−1)`: antiperiodic along both cycles.
     * For `S' = S ⊗ η` with `AJ(η) = β + τα`, the multipliers are `s_a = −e^{−2πiα}` and
       `s_b = −e^{2πiβ}`.
     * `spinQuadratic` (`Statements.lean:94–110`) is 1 iff the lift of `(hγ')^{-1/2}` is
       periodic. On the flat torus that means `s = +1`. Hence `α = q(a)/2` and `β = q(b)/2`,
       exactly the `Admissible` / `IsSpinCharacteristic` convention.
     * The bounding circle gives `q = 0`, as in Johnson's convention.
     * `genusOneSpinCharacteristic` (`PaperJNormalization.lean:329`) agrees:
       `.diagonal ↦ (0,0)` (NS–NS), `.x ↦ (0,½)` (B-periodic).

     For genus ≥ 2 the identification "Riemann-constant spin structure ⇔ `q(aᵢ)=q(bᵢ)=0`" is
     the classical statement, but nothing in the repo checks it (see Major 3). If it were wrong,
     C1 would be false and M0 vacuous.

Conclusion on item 4: no pair of biholomorphic `GeometricSurface`s with isomorphic spin
structures, or with different even spin structures, has different J in the intended model. C1
is therefore true, but it is *more* than "Deligne 11.3/11.4 + Thm 1.2". It also bundles items
1–4, and the paper itself states only the Riemann-constant `S`.

### C2
Genus-2 constancy is mathematically true: Mumford's isomorphism and the Deligne–Bost/Gillet–Soulé
constant hold for all g. Only the *citation* (Deligne 11.4) excludes it. So it is consistent.

### C3/C4 as stated
`CitedInputC3` (`ForwardJorgensonCitedInputs.lean:365–385`) and `TargetC4` quantify over
**arbitrary** smooth backgrounds with matched collars, in compact-endpoint form. Jorgenson–Lundelius
and Thm 3.11/3.12 concern metrics that are hyperbolic near the cusps, with cusped endpoints. The
compact-endpoint form also needs the cusp-erasing and r-independence step, which the file itself
notes the paper never states for S (`:310–315`, review M2).

A BFK/Mayer–Vietoris sketch suggests the compact-endpoint relation is true for grafted smooth
metrics:
* the neck Dirichlet determinants cancel between members;
* the long-annulus DN map tends to the disk DN map mode by mode;
* the neck area tends to the disk area.

So C3/C4 look true but not citation-faithful (Major 2).

### Satisfiability of the data structures
`SupplyOfPairs`, `FayBaseData` and `LowGenusModels` are concrete, but the repo has **no witness
for even one pair**, in particular for pair 0 with its low-genus models (Major 4). Specific
constraints:
* `LowGenusModels.tate21B₁ / tate32B₀` (`:629–630`) require *literal equality of
  `GeometricSurface` records*. The base carrier type `X₁` must be `Fiber tateBase τ₀`, the atlas
  must be `plumbingDifferentialAtlas`, the spin atlas `plumbingSpinAtlas`, and
  `baseAtlasMetric S₁ hcharts₁ A₁` the grafted metric. This is possible, but heavy and unbuilt.
* The genus-1 bases and fibres must be both `Admissible` (characteristic = `q/2`) and
  `TateModel` (θ-norm = that of `tateCharA/B`). No lemma relates `spinQuadratic` on the Tate
  fibre and Tate marking to `tateSpinKind` (grep: no file mentions both). If they disagreed,
  `LowGenusModels` together with `FayBaseData` would be unsatisfiable.
* `FayPairData.I₁ : ∀ m, FibreMarkingInput …` (`:523`) asks for a full fibre marking at
  *every* index, including early ones where `N.parameter m` might be too large for the
  construction. Only `∀ᶠ` is used downstream.
* `hfc₁` (`:524`) needs the fixed field `fibreβ₁` to equal the node B-value `q(B_{g+1})` of the
  m-th fibre for all large m. That value depends on τ (`tateDelta`), so τ must be chosen along a
  ray or a constant sign class. This is satisfiable, but it is a hidden constraint.

## Is the conclusion meaningful? (task item 2)

* **Genus ≥ 2: broad.**
  * Covered: every compact connected Riemann surface given by any finite holomorphic atlas, with
    any conformal metric, any even spin structure with `h⁰ = 0` and its correct characteristic,
    and any marking. This contains the paper's case (Riemann-constant `S`, any metric) whenever
    `θ(0,Ω) ≠ 0`.
  * Missing: surfaces and spin structures with `h⁰(S) > 0`, which the paper covers through
    (1.14). This is minor, because every X still appears with some even `S` that has `h⁰ = 0`.
* **Genus 1: thin.**
  * Covered: only `TateModel`s (`:180–185`), i.e. literal plumbed P¹'s `Fiber tateBase τ`
    carrying grafted metrics.
  * Missing: Thm 3.13 at g = 1 is `a(1) = 0` for every genus-1 surface (paper §8). M0 does not
    state it for a general torus or metric.
* **Genus 0:** only the round two-chart `p1Surface`. This is fine, since Def 1.3 *is* the
  normalization.
* **a(0) is the paper's value.** `jorgensonA0 = −24ζ'(−1) + 1 − 2 log 2 − 2 log 2π`
  (`WentworthConstants_Defs.lean:50`), which is the paper's statement after Thm 6.3. It is
  proved to equal the formal J(P¹) unconditionally (`p1Surface_J_eq_a0`). Combined with the
  unconditional `J(Tate) = 0`, this checks the normalization of the formal J well. An error
  affine in g would be invisible to the pair relations, but it is pinned by these two values.

## Cited vs to-be-proved (task item 3)

| Hypothesis | Status | Concrete? (B1) | Comment |
|---|---|---|---|
| `SupplyOfPairs`, `FayBaseData` | data to construct | yes | no witness exists; see satisfiability notes |
| `LowGenusModels` | data to construct | yes (record equalities) | unbuilt; needs a q ↔ `tateSpinKind` lemma |
| `CitedDeligne.c1` | cited | yes | also bundles provable items 1–4 and G7 (Major 3) |
| `CitedDeligne.c2` | flagged | yes | true; not covered by the cited 11.4 |
| `CitedJoLu.c3` | cited | yes | stated more generally than the citation (Major 2) |
| `CitedTheta` (C5) | cited, classical | yes | `SpinThetaVanishing` also encodes the q ↔ char convention |
| `P1Normalization` | **provable** | yes | `atlas` follows from `spectralInvariants_of_common_atlas`; `conformal` is a ratio of weights |
| `GluingC4` / `GluingGate.hdd` | target (main theorem) | yes | honest |
| `ClosureClause` | presented as "geometric R-a" | **no**: its `q` is an abstract `OneNodePair` | equivalent to C2 (Major 1) |

## Issues, prioritized

### Blocker
None found.

### Major

**M1. `ClosureClause` is C2 in disguise. `_M0_closure` does not remove C2.**
* Evidence:
  * `ForwardJorgensonM0.lean:935–940` quantifies `∃ q : GenusLawCurves.OneNodePair admGenus admJ 3 2`.
    That type is the abstract pair of `GenusLawCurves.lean:152–171`, and its `limit` is a
    *field*, so `q` need not come from any plumbing.
  * Scratch `m0rev/Closure.lean`, `closureClause_of_m0`, **compiles**: from M0's own hypotheses
    (with C2) it builds `q` with the constant genus-3 family `F₁ := fun _ => (supplyPair 2).B₁`,
    `F₀ := (supplyPair 0).F₁` and `B₁ := X`, and checks `limit` from the known values.
  * Together with `c2_of_closure` this gives, under the other hypotheses, `ClosureClause ⇔ C2`.
  * The docstring "Its geometric producer is `IteratedPlumbing.closurePair_hclose`" is also
    wrong in scope. `closurePair_hclose` (`IteratedPlumbingBase.lean:678`) gives
    `q.B₁ = pp.F₁ n₀`, a *fibre* of the supplied family, not an arbitrary admissible genus-2 X.
    For a general X, matched collars cannot hold with X's own metric (curvature mismatch). A
    geometric producer would need metric independence to swap the metric first.
* Fix:
  1. Restate the clause through concrete pairs: `∃ (G : GeometricPairData …) (D : FayPairData G) …,
     q = admPair G D … ∧ (q.B₁).1 = X.1 …`. Alternatively, restrict `Adm₂` to the fibres of the
     supplied (2,1) family and use `genusTwo_of_closure` with its fibre clause, which is what
     `closurePair_hclose` actually supports. Then C1 + C1′ gives J on those fibres. Extending to
     every genus-2 X still needs either C2 or "every genus-2 X is (up to J) such a fibre", i.e.
     metric and atlas independence plus a moduli argument.
  2. Until then, document `_M0_closure` as "C2 replaced by an equivalent clause".

**M2. C3/C4 are stated more generally than what is cited.** `CitedInputC3`
(`ForwardJorgensonCitedInputs.lean:365–385`) is universal over all smooth matched backgrounds in
compact-endpoint form. JoLu and the paper (Thm 3.11/3.12) treat metrics hyperbolic near the
cusps with cusped endpoints, and compact-endpoint needs cusp erasing (review M2). The statement
is plausibly true (BFK sketch above), but "cited" overstates the support. Fix: either
1. label C3 "cited + extension (cusp erasing / smooth grafted metrics)" and add the
   decomposition `theorem311Compact_of_cusped` analogue with the extension as a separate named
   Prop, or
2. restrict C3's quantifier to the pairs actually used (`∀ n, (S.geom n).pair.C3`, as is done
   for C4), so a too-strong universal is never assumed.

**M3. `CitedDeligne.c1/c2` carry unlisted content, including one unverified convention.** Over
`Admissible` surfaces (`:587–591`), C1 asserts at once:
* (a) metric independence across non-conformally-presented metrics;
* (b) atlas and biholomorphism invariance at the `GeometricSurface` level, and spin-atlas
  isomorphism invariance;
* (c) marking independence (theta transformation formula with characteristics);
* (d) independence of the even spin structure;
* (e) the q ↔ characteristic identification (G7);
* (f) Deligne constancy.

Only (f) and Thm 1.2 are the citation. (a)–(c) are provable with existing infrastructure. (d)
and (e) are classical, but if (e) failed in genus ≥ 2 (it is checked only in genus 1, by hand
above), C1 would be false and M0 vacuous. Fix:
1. Prove `GeometricSurface`-level invariance lemmas (a), (b), and ideally (c).
2. State C1 as "Deligne/Thm 1.2 for one marking per surface with zero characteristic" plus a
   separately named, flagged `SpinCharacteristicConvention` (Riemann-constant spin structure ⇔
   `q ≡ 0` on the marking).
3. Add a regression lemma in genus 1: on the Tate fibre with the Tate marking,
   `IsSpinCharacteristic … ⟨tate values⟩`.

**M4. No inhabitant of the data structures.** `SupplyOfPairs`, `FayBaseData`, `CitedTheta` and
`LowGenusModels` are all concrete, but nothing shows that they can be jointly satisfied, even
for pair 0. The B1 rule's anti-vacuity guarantee is "fields are concrete". It is not "the
structure is inhabited", and the record equalities in `LowGenusModels` (`:626–631`) are exactly
where silent unsatisfiability could hide, notably Tate spin kind vs `spinQuadratic`. Fix: build
the (2,1) pair, i.e. `GeometricPairData 0`, `FayPairData`, `tate21B₁`, `tate21F₀` and `p1B₀`,
or at least state its existence as a separately named target and track it. Add the q ↔
`tateSpinKind` lemma.

### Minor

* **m1.** Genus-1 coverage is limited to `TateModel` (`:863–864`). The paper's a(1) = 0 is for
  all genus-1 surfaces. Once the M3(a,b) invariance lemmas exist, add general genus 1 using the
  flat-torus normalization, or document the restriction in the theorem's docstring.
* **m2.** `P1Normalization.atlas` and `P1Normalization.conformal` (`:218–225`) are provable,
  from `spectralInvariants_of_common_atlas` with `p1Atlas ⊂ tateP1Atlas` and from
  `W = log(A₀/M₀)` respectively. Prove them instead of assuming them.
* **m3.** `FayPairData.I₁/I₀ : ∀ m` (`:523, :540`) should be `∀ᶠ m in atTop` (only eventual
  use). This avoids an unsatisfiable demand at small m.
* **m4.** `hfc₁/hfc₀` (`:524, :541`) fix one fibre characteristic for all large m, while the
  node B-value of q depends on τ (`tateDelta`). Document that τ must stay in one sign class, or
  let the fibre characteristic depend on m (only θ-norm equality is used).
* **m5.** `h⁰(S) > 0` surfaces (paper (1.14), Thm 1.2 extension "[Sa] pp. 463–464") are
  excluded. This is harmless for the genus law, but worth one sentence in the docstring.
* **m6.** The header comment, line 52 ("admissibility of … (eventually) of the fibres"), and the
  `ClosureClause` docstring (`:931–934`) overstate the content. Align them with M1.

## Answer summary to the four questions
1. The hypotheses are jointly consistent and true in the intended model, given the caveats above.
   No contradiction or circularity was found, and there is no counter-model. `ClosureClause` is
   equivalent to C2 (scratch proof). The theorem is true for every even spin structure with
   `h⁰ = 0` when the characteristic is `q/2`. That convention matches the analytic
   characteristic in genus 1 and is unverified in genus ≥ 2.
2. Genus ≥ 2: essentially all surfaces, all metrics and all even `h⁰ = 0` spin structures
   (broader than the paper's Riemann-constant `S`, and still true). Genus 1: only Tate models.
   a(0) is the paper's value, and the formal J(P¹) is proved to equal it.
3. See the table. The data structures are to be built and have no witness. `P1Normalization`
   is provable. C1 bundles provable invariances. C3 is broader than its citation. C4 is the
   honest target.
4. Metric independence is proved only for conformal changes on one atlas. Atlas, biholomorphism,
   spin-atlas and marking invariance are *assumed inside C1*, not proved, though they are true
   (the θ-norm with the q-characteristic is `Sp(2g,ℤ)`-invariant). In the intended model there
   is no pair of biholomorphic `GeometricSurface`s with different J.
