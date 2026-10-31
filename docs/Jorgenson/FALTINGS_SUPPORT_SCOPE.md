# Faltings support scope (requests from `claude/gifted-allen-66nogn`)

Date: 2026-10-31. Source commit on the Faltings branch: **`c0a1f9ef0`**
(`origin/claude/gifted-allen-66nogn`, "Bergman identity proved …; RiemannVanishingMult hypothesis").
Our base: `jorgenson/branch` @ `87479d735` (working tree, uncommitted vendoring).
Toolchain and `lake-manifest.json` are byte-identical on both branches (Lean/Mathlib v4.28.0).

Each target below is a Faltings Prop that they will close by `exact`. So we must prove it against their
**verbatim** statement. All statements quoted here are copied from `c0a1f9ef0`.

## 0. Vendoring summary (what is in our worktree now)

The histories are unrelated (no merge base). The import-closure method is described below.

* Full closure on their branch: walk `import` / `public import` lines recursively with `git show`.
  Script: `/tmp/fsc/closure.py`.
* Hybrid closure (the one we use): a file that exists in our tree uses **our** imports, and a missing
  file uses theirs. Script: `/tmp/fsc/hybrid.py`.

| target | full closure on their branch | identical / differs / missing here | hybrid: files to vendor |
|---|---|---|---|
| 1 `Theta/Surface/FaltingsThetaPic.lean` | 376 | 283 / 27 / 66 | 54 (with target 2) |
| 1′ `Theta/Surface/FaltingsThetaVanishing.lean` (new in `c0a1f9ef0`) | +1 | — | +1 |
| 2 `Faltings/Elliptic/FibreTorusMeasure.lean` | 341 | 293 / 26 / 22 | (in the 54) |
| all of their `RequestProject/Theta/**` | — | — | +13 (audits, L2Forms, HodgeDecomposition, WeylLemma, ThetaCurvature*, …) |
| `Faltings/Elliptic/{TorusGreenNormalization,FibreTorusGreen}` (item 6) | — | — | +9 |
| 3 `rr/FaltingsArakelovAdmissibleOmega{Residue,Bergman}.lean` | 938 / 946 | 517 / 133 / 288 | 184 — **not vendored** (see below) |

**What "differs" means.** The 27 differing files in the closures of targets 1 and 2 include
`SheafCohomology/{CechCriterion,Flasque,H0Sections,H1Criterion,…}`, `Geometry/P1*`,
`RelativeCanonical/{LineCoordinates,ModuleRankFrames,PullbackLocalFrames}`, `Curves/{FiniteAffineCover,H1Coker}`,
`TwistGeneration/CoordinateBasicOpen` and `Archimedean/{AlgebraicFibres,ChartL2CompactMultiplier,…Dolbeault,…}`.
In every one, their version is an **import-minimisation refactor**: declarations moved into new `*Core.lean`
files, imports narrowed, a trailing newline, and one proof rewritten (`chartL2CompactMultiplier`
no longer goes through `holderL`). We found no change to any statement that targets 1 and 2 depend on.

**Why we kept our versions.** Replacing those files is not cheap:

* 1828 of our 5038 files sit downstream of them.
* Their narrowed imports can break our importers that rely on transitive imports.
* Their `*Core` files duplicate declaration names when imported next to our un-split originals (FRR_COORDINATION.md §5, "Problem 1").

We therefore kept **our** versions of all 27 differing files. Only files missing from our tree were vendored,
verbatim (`git show c0a1f9ef0:<path> > <path>`). The hybrid closure shows that targets 1, 1′, 2, item 6 and all
of their Theta files compile on top of our infrastructure. No `*Core` file is needed.

**One file replaced:** `RequestProject/Theta/AuditM8a.lean`. Theirs is a strict superset (10 extra imports and
more `#print axioms` lines), and no file of ours imports it.

**Vendored (all new files, from `c0a1f9ef0`), 98 files.** All are verbatim except for the two proof-only patches listed in §7.

* `RequestProject/Theta/**`: the 51 new Theta files (Analytic/{JacobianMaps,PlanarStokes,SegmentFunction,
  SegmentPompeiu,ThetaCurvature,ThetaCurvaturePullback,WeylLemma}, Surface/{AbelJacobi*,ChainJacobian,Chord*,
  Cup*,Dolbeault*,FaltingsThetaPic,FaltingsThetaVanishing,HarmonicConstant,HodgeDecomposition,L2Forms,Loop*,
  Marking*,PoincareDualObstruction,ResearchProps,Stokes,WedgeIntegral}, Audit{MT5D,Theta6,Theta6b,Theta7}).
* `RequestProject/Archimedean/`: ComplexFibreAnalyticRRLocal, ComplexFibreArakelovAreaDensity{,Finite},
  ComplexFibreArakelovGenusTheta, ComplexFibreBergmanPartitionIndependence, ComplexFibreCanonicalUnitPartition,
  ComplexFibreHolomorphicFormScalarConjugation, ComplexFibreIntrinsicHolomorphicFormPairing,
  ComplexFibreNonnegativeBergmanDensity, ComplexFibreScalarFormPartitionIndependence,
  ComplexFibreUnitCorrectedHolomorphicForms.
* `RequestProject/Analysis/LaplacianHolomorphicComp.lean`.
* `RequestProject/Faltings/Elliptic/`: FibreGreenChartLaplacian, FibreTorusMeasure, ModularEigen,
  ModularEigenMeasure, FibreTorusGreen, ModularDelta, ModularEta, ModularThetaNorm, ModularThetaNull,
  TorusGreen, TorusGreenAverage, TorusGreenNormalization, TorusGreenUnique.
* For item 6a, `RequestProject/Archimedean/`: ComplexFibreAnalyticRR{,Audit,Canonical,Construct,ConstructFunction,
  Defs,Dolbeault,Effective,General,Jump,Laurent,Maps,NoDoubleJump,Normalize,Omega,Principal,PrincipalKer,Residue},
  ComplexFibreMittagLeffler{,Core,Form}. Their hybrid closure needs only these 21 files.

The lists are in `/tmp/fsc/vendor.txt` and `/tmp/fsc/vendor_rr.txt`, plus the 13 Elliptic files and FaltingsThetaVanishing.

**Target 3 was not vendored.** Its hybrid closure needs 184 more files, 118 of them in `rr/`. It also needs about 35
`*Core.lean` files (`RelativeCanonical/*Core`, `TwistGeneration/*Core`, `SheafCohomology/SheafActionCohomologyCore`, …)
that re-declare names our un-split originals already declare. That is the "already declared" collision.
Porting it would mean either replacing the deep infrastructure (the 1828-file rebuild) or editing their files.
Neither counts as "cheap". It would also need a new `[[lean_lib]] FaltingsRR` (srcDir `rr`) in our lakefile.
Target 3 has since been **dropped** by the Faltings session (see item 3).

Build status: see §7.

---

## 1. `RiemannClassical` / `thetaNormPic` (and new: `RiemannVanishingMult`)

File: `RequestProject/Theta/Surface/FaltingsThetaPic.lean` (vendored).

Context:

```lean
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]
namespace NondegChainMarking
def ajSum (m : NondegChainMarking S κ) (p₀ : M) {n : ℕ} (P : Fin n → M) : Jac m.periodMatrix := …
```

```lean
structure RiemannClassical (m : NondegChainMarking S κ) (p₀ : M) : Prop where
  /-- **Riemann's theorem** `Θ = W_{g−1} + κ`. -/
  riemann_theorem : ∃ c : Jac m.periodMatrix, ∀ e, e ∈ thetaDivisor m.periodMatrix ↔
    ∃ P : Fin (genus S - 1) → M, e = m.ajSum p₀ P + c
  /-- **The stabiliser of `Θ` is trivial.** -/
  theta_stabilizer : ∀ t : Jac m.periodMatrix,
    (∀ e, e ∈ thetaDivisor m.periodMatrix ↔ e + t ∈ thetaDivisor m.periodMatrix) → t = 0
  /-- **Jacobi inversion**: every point of `Jac` is `AJ(P₁) + … + AJ(P_g)`. -/
  jacobi_inversion : ∀ e : Jac m.periodMatrix, ∃ P : Fin (genus S) → M, m.ajSum p₀ P = e
```

`thetaNormPic h P Q := thetaNormJac m.periodMatrix (picToJac h P Q)` is a definition derived from
`h : RiemannClassical m p₀`. Nothing in it needs proving. Their consumers use it on `X_σ` through
`xSigmaMarking hConnected` (a `NondegChainMarking` of `complexFibrePartitionHolAtlas C σ hSmooth P`).

New in `c0a1f9ef0`: `RequestProject/Theta/Surface/FaltingsThetaVanishing.lean` (vendored):

```lean
def IsAJLiftChain (m : NondegChainMarking S κ) (p₀ : M) (i : S.ι) (U : Set ℂ) (L : ℂ → κ → ℂ) :
    Prop :=
  IsOpen U ∧ U ⊆ (S.chart i).target ∧ DifferentiableOn ℂ L U ∧
    ∀ z ∈ U, Jac.mk _ (L z) = m.abelJacobi p₀ ((S.chart i).symm z)

def thetaPullbackOrderChain (m : NondegChainMarking S κ) (p₀ : M) (e : κ → ℂ) (p : M) : ℕ∞ :=
  sInf {n | ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S p) U L ∧
    S.chart (atlasChartIdx S p) p ∈ U ∧
    analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
      (S.chart (atlasChartIdx S p) p) = n}

open scoped Classical in
def RiemannVanishingMult {m : NondegChainMarking S κ} {p₀ : M} (h : RiemannClassical m p₀) :
    Prop :=
  ∀ e : κ → ℂ, (∃ p, m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix) →
    ∃ D : Fin (genus S) → M, m.ajSum p₀ D = Jac.mk _ e - riemannConstant h ∧
      ∀ p, m.thetaPullbackOrderChain p₀ e p = ((Finset.univ.filter fun j => D j = p).card : ℕ∞)
```

**Closure:** fully vendored. It compiles on our infrastructure; see §7.

**What we have.**

* Nothing that proves Riemann's theorem, Jacobi inversion or Riemann vanishing for a general compact surface.
* Our own degeneration pipeline also takes the fibre Riemann vanishing as a hypothesis:
  * `hVF` in `RequestProject/Jorgenson/Degeneration/FibreMarkingAssembly.lean:268`;
  * `SpinThetaVanishing` in `RequestProject/Jorgenson/ForwardJorgensonM0v2.lean`.
* So this is a **shared open input**, not something we can hand over.
* Usable pieces: their own Abel–Jacobi package (vendored `Surface/AbelJacobi*.lean`, `ChainJacobian.lean`,
  `Analytic/ThetaDivisor`, `ThetaCurvature*`) and analytic RR on `X_σ` for `g ≥ 1`
  (`ComplexFibreAnalyticRRGeneral.lean`, theirs, not vendored here).
* On model surfaces (flat torus and Tate fibre, `g = 1`) we have explicit markings and the Liouville lemma:
  * `torus_holForm_eq_smul` (`Jorgenson/Degeneration/PairZeroTorusForms.lean:179`);
  * `tFib_holForm_eq_smul` (`PairZeroFibreMarking0AnalyticForms.lean:344`);
  * `torusMarking` (`PairZeroTorusMarking.lean:61`).
* These give `g = 1` instances only if `S` is one of those model atlases, not `X_σ`.

**Update (2026-10-31, Riemann lane).** There is now a formalization plan,
`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`. It is polygon-free and stated on the abstract atlas, so X_σ is one
instance. It needs no Riemann–Roch and no Abel (⇐), and is estimated at 13–27k lines.

Layer R1/R2 is built. The files are `RequestProject/Theta/Support/{RiemannLift,RiemannGoodSet,RiemannLogDeriv,RiemannCorr}.lean`:

* lifts, lift-independent and chart-independent vanishing orders;
* `continuous_abelJacobi`;
* the identity theorem on `M` (`thetaPullbackOrderChain_ne_top`) and `finite_thetaZeros`;
* `goodSet` is open, dense and connected;
* periodicity of the corrected log-derivative of θ.

The audit is `AxRiemann1.lean`: 58 declarations, standard axioms only.

**Update (phase 2).** Layers R2, R3, R5 and R6 are built: 124 more declarations, standard axioms only
(`AxRiemann2.lean`). The new results are:

* complex Stokes on the atlas;
* the planar argument principle in cutoff form;
* **`sum_thetaPullbackOrderChain_eq_genus`**: θ(AJ(·) − e) ≢ 0 has exactly g zeros counted with order;
* `zeroDivisor` together with `card_zeroDivisor_eq`, which gives the multiplicity clause of `RiemannVanishingMult`.

Still open: R4/R7 (AJ(D_e) = e − κ₀), and then R8–R12. See RIEMANN_THEOREM_PLAN.md §5.

**Update (phase 3): item 1 is DONE.** Layers R4, R7, R8, R9a, R9, R10, R11 and R12 are built, in eight
new files `RequestProject/Theta/Support/Riemann{ZeroSumConst,ZeroSumMix,ParamInt,ZeroSumLift,Reduced,ThetaSubW,WSubTheta,Assembly}.lean`.
There is no `sorry` and no `axiom`; the audit `AxRiemann3.lean` shows the standard three axioms only.
The deliverables, in `RiemannAssembly.lean`, are stated verbatim on the frozen targets:

```lean
theorem NondegChainMarking.riemannClassical (m : NondegChainMarking S κ) (p₀ : M)
    (hg : 0 < genus S) : m.RiemannClassical p₀
theorem NondegChainMarking.riemannVanishingMult {m : NondegChainMarking S κ} {p₀ : M}
    (h : m.RiemannClassical p₀) : RiemannVanishingMult h
theorem NondegChainMarking.riemannConstant_eq_riemannConst₀ {m} {p₀} (h : m.RiemannClassical p₀) :
    riemannConstant h = m.riemannConst₀ p₀
theorem xSigma_riemannClassical [hConnected : PreconnectedSpace (ComplexRationalPoint C σ)]
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    (m : NondegChainMarking (complexFibrePartitionHolAtlas C σ hSmooth P) κ)
    (p₀ : ComplexRationalPoint C σ) (hg : 0 < genus (complexFibrePartitionHolAtlas C σ hSmooth P)) :
    m.RiemannClassical p₀
theorem xSigma_riemannVanishingMult [hConnected : PreconnectedSpace (ComplexRationalPoint C σ)] … 
    (h : m.RiemannClassical p₀) : NondegChainMarking.RiemannVanishingMult h
```

The general theorems hold on any compact, Hausdorff, preconnected `M` with a finite holomorphic atlas.
The `RiemannVanishingMult` statement needs no genus hypothesis, because `h` forces `0 < genus S`.

**Scope flag:** `RiemannClassical` is false in genus 0 (`not_riemannClassical_of_genus_eq_zero`). The
deliverable is therefore `riemannClassical (hg : 0 < genus S)`.

**Proof route.** Classical, all for arbitrary `M`:

1. Riemann vanishing (zero count `g` of `θ(AJ − e)` by the boundary integral of `d log θ` around the
   cut-open polygon, plus the `Σ AJ(zeros)` identity).
2. Jacobi inversion from the vanishing theorem.
3. `Θ = W_{g−1} + κ`.
4. Trivial stabiliser.

Steps 1–4 need the canonical polygon (a fundamental domain cut along a symplectic marking). That rests on
L6 / T6 (item 5) and Stokes on a cut surface. Their `Surface/Stokes.lean` and `WedgeIntegral.lean` are a start.

**Effort:** large, about 25–60k lines, comparable to their D01 estimate (50–130k for the whole theta package).
This is not a short-term deliverable from us.

## 2. `FaltingsEllipticFibreUniformization` (E01 uniformization half, M20d)

File: `RequestProject/Faltings/Elliptic/FibreTorusMeasure.lean:212` (vendored).

```lean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

structure FaltingsEllipticFibreUniformization
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) where
  τ : ℂ
  im_pos : 0 < τ.im
  coord : ℂ → ComplexRationalPoint C σ
  coord_continuous : Continuous coord
  coord_surjective : Function.Surjective coord
  coord_eq_iff : ∀ z w, coord z = coord w ↔ ∃ j k : ℤ, z - w = j + k * τ
  chart_analytic : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (u : ℂ), coord u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source →
    AnalyticAt ℂ (fun v => complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i (coord v)) u
  density : ℝ
  density_pos : 0 < density
  flat : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (u : ℂ), coord u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source →
    A.weight i (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
        (coord u)) *
      ‖deriv (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (coord v)) u‖ ^ 2 = density
```

It is data (a `structure`, not a Prop). What they need is a construction, for a genus-1 `X_σ` and
`A = μ_Ar` (the Arakelov density; `flat` is false for a non-flat `A`). The precise hypotheses to agree with
them are `hConnected` and genus 1 (`complexFibreAnalyticGenus C σ hSmooth = 1`).

**Closure:** fully vendored (22 missing files → 4 needed in the hybrid closure). It compiles; see §7.

**What we have.** Only on *model* tori, not on `X_σ`:

* `torus_holForm_eq_smul`, `tFib_holForm_eq_smul` (a Liouville argument: `f/dW` is constant);
* `torusMarking`, `torusMarking_periodMatrix`, `torus_genus = 1` (`PairZeroTorusMarking.lean`);
* the Tate fibre homeomorphism `tateHomeomorph τ : Fiber ≃ ℂ/(ℤ+τℤ)`;
* the flat-torus area and coordinate files (`ForwardFlatTorusAreaCoordinates`, `…CellMeasure`, `…PeriodCell`, `…ComplexQuotient`).

The Liouville proof pattern carries over verbatim once a nonvanishing form on `X_σ` exists.

**Construction route on `X_σ` (g = 1):**

* (a) `ω₀ ≠ 0` holomorphic and **nowhere zero**. Use `deg K = 2g − 2 = 0` from their analytic RR
  (`complexFibreAnalyticRiemannRoch_of_genus_pos`, giving `complexFibreRRCanonicalDivisor` of degree 0, hence 0).
* (b) Periods of `ω₀` form a lattice `Λ`. Use their `nonempty_nondegChainMarking_xSigma` and `isSiegel`
  at g = 1, then normalise to `⟨1, τ⟩`.
* (c) `AJ : X_σ → ℂ/Λ` is a local biholomorphism, since `ω₀` has no zeros (their `abelJacobi_contMDiff`).
  It is a covering map by compactness. It has degree 1 because a degree-≥2 cover would give
  `h⁰(p) ≥ 2`, contradicting RR at g = 1 (`h⁰(p) = 1`).
* (d) `coord := AJ⁻¹ ∘ (ℂ → ℂ/Λ)`. Then `chart_analytic` and `coord_eq_iff` follow.
* (e) `flat`: `μ_Ar = (i/2)·ω₀∧ω̄₀ / ‖ω₀‖²` at g = 1. This needs their Bergman density (`ComplexFibreArakelovAreaDensity`).
  With `|d(φ∘coord)/du| = |ω₀ coefficient|⁻¹` this gives `density = 1/Im τ`.

**Effort:** 6–12k lines; their roadmap says 6–16k. We could contribute (c)–(d) and the Liouville / flat-coordinate
lemmas. (a) and (e) sit on their analytic RR and Bergman files, which are not in our tree.

## 3. `ArakelovGreenMixedKernelRepresentation` — **DROPPED**

The Faltings session reports it proved: `arakelovGreenBergmanIdentity_holds`,
`rr/FaltingsArakelovAdmissibleOmegaFinal2.lean` (present at `c0a1f9ef0`). For the record, the statement was
(`rr/FaltingsArakelovAdmissibleOmegaBergman.lean:71`):

```lean
def ArakelovGreenMixedKernelRepresentation : Prop :=
  ∀ (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ),
    ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H →
    ∀ w ∈ N, ∃ θ : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P,
      (∀ z ∈ N, θ.val (complexFibreCanonicalUnitFrameChart C₀ σ x) z =
        arakelovMixedWirtinger (fun p => (H p : ℂ)) (z, w)) ∧
      ∀ ω : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P,
        ⟪ω, θ⟫_ℂ = ((Real.pi / 2 : ℝ) : ℂ) *
          star (ω.val (complexFibreCanonicalUnitFrameChart C₀ σ x) w)
```

Closure status: 946 files, of which 184 would need vendoring, including colliding `*Core` files. Not vendored. No further action.

## 4. D05: δ under a separating-node degeneration

`FRR_ROADMAP_NOETHER.md:240`:

> | D05 | 402–403 | behaviour of δ(X) under a separating-node degeneration (the paper only sketches it) | missing | — | first pin the exact claim from p.403 …; then use the local smoothing xy = t with the normalized Green correction | D04, N13 · 10–30k · Θ |

**There is no Lean statement on their branch** (`git grep` for D05, `SeparatingNode` and `separating` across `*.lean` at
`c0a1f9ef0`). The nearest objects are in `RequestProject/Faltings/Degenerating/MetricDefectBridge_Defs.lean`
(not vendored, Mathlib-only). That file is about Faltings 2021 ("degenerating curves", Thm 7), not the 1984 p.403 claim:

```lean
public structure SeparatingNodeData (g g₁ g₂ : ℕ) where
  hg : g₁ + g₂ = g
  hgpos : 0 < g
  se : ℝ
  se_pos : 0 < se
public def separatingNodePrincipal {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂) : ℝ :=
  4 * N.se * g₁ * g₂ / g
```

In that file, Theorem 7 itself is a named analytic input (`FaltingsDegenerationData`).

**What we have.** The Jorgenson degeneration programme on our branch is the **non-separating** case:

* `Jorgenson/Degeneration/PlumbingFamily.lean` ("The non-separating plumbing family");
* `ForwardActualPlumbing.lean` (non-separating theta-norm expansion);
* the Fay one-node period asymptotics `FayCrossingAsymptotics.lean`, `ForwardTateThetaOneNode.lean`;
* the hyperbolic collar and neck analysis (`Degeneration/*`, 683 files);
* the spectral Arakelov Green function `ForwardArakelovGreen.lean` (on an abstract `LaplaceSpectrum`);
* the Wentworth / Deligne-constant δ files `Archimedean/{WentworthConstants*,DeligneConstant*}.lean`.

The separating case (Jorgenson 1990, Thm 3.4 / Wentworth: `δ ~ −(4 g₁ g₂ / g)·log|t|`) is **not** formalised here.
We do have reusable pieces: two-component plumbing gluing, Fay's period asymptotics (with a separating node,
the period matrix tends to a block-diagonal limit at order `t`), and the collar Green-function analysis.

**Recommendation:** Faltings should first fix the statement. We propose either:

* a named Prop over a family `X_t` built by plumbing two marked surfaces, or
* the abstract `SeparatingNodeData` form, with the δ-asymptotic as the conclusion.

**Effort:** 10–30k (their estimate). We agree, given our non-separating infrastructure.

## 5. `PrimitiveEmbeddable` (L6, needed for T6 `exists_symplecticMarking_xSigma`)

`RequestProject/Theta/Surface/MarkingExistenceReduction.lean:78` (vendored):

```lean
def IsPrimitiveLoopPeriod (φ : holForms S →ₗ[ℂ] ℂ) : Prop :=
  φ ∈ loopPeriods S ∧ φ ≠ 0 ∧ ∀ (n : ℤ) (ψ : holForms S →ₗ[ℂ] ℂ), ψ ∈ loopPeriods S →
    φ = n • ψ → IsUnit n

/-- **L6**: every primitive loop period is the period functional of an embedded C¹ loop. -/
def PrimitiveEmbeddable : Prop :=
  ∀ φ, IsPrimitiveLoopPeriod S φ → EmbeddedRealisable S φ
-- MarkingExistenceChain.lean:122
def EmbeddedRealisable (φ : holForms S →ₗ[ℂ] ℂ) : Prop :=
  ∃ γ : EmbeddedLoop S, chainIntegral S γ.toChartLoop = φ
```

Consumer: `exists_symplecticMarking_xSigma (… ) (h6 : PrimitiveEmbeddable (complexFibrePartitionHolAtlas C σ hSmooth P))`
(`CupUnimodular.lean:137`).

**Closure:** vendored; it compiles.

**What we have.** Explicit `EmbeddedLoop`s and full `SymplecticMarking`s on our model surfaces:

* plumbing fibres: `FibreMarkingAssembly.marking`, `FibreMarkingCoreLoop`, `PairZeroFibreMarking1Embed/Loop/Arc`;
* the torus: `torusMarking`.

These are not L6 for `X_σ`: we realise *specific* classes on *specific* surfaces. The techniques do transfer:

* smoothing corners of chart chains into C¹ embedded loops (`PairZeroFibreMarking1Arc`, `…Embed`);
* injectivity bookkeeping on `Fin × [0,1)`.

**Proof route.** As in their THETA_PACKAGE_PLAN L6:

1. Take the level-set multicurve of a harmonic function for the dual functional.
2. Band surgery joins it into one circle (primitivity).
3. Smooth it into a chart-chain `EmbeddedLoop`.

This needs Sard / regular values for a smooth function on a surface and transversality, which Mathlib does not have.

**Effort:** 3–8k lines with high risk (their estimate). An alternative is to avoid L6: obtain T6 from
"a symplectic basis of `H₁(X,ℤ)` realised by embedded loops" via a triangulation / CW structure. That is no cheaper.
Our marking-loop lemmas could save about 0.5–1k lines of the smoothing step.

## 6. Smaller items

### 6a. Analytic RR at g = 0

Their statement (`RequestProject/Archimedean/ComplexFibreAnalyticRRDefs.lean:196,204`; not vendored, see below):

```lean
def ComplexFibreAnalyticRiemannRochAt (D : ComplexFibreAnalyticDivisor C σ) : Prop :=
  FiniteDimensional ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) ∧
  FiniteDimensional ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) ∧
  (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) : ℤ) -
      Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) =
    complexFibreAnalyticDivisorDeg D - complexFibreAnalyticGenus C σ hSmooth + 1

def ComplexFibreAnalyticRiemannRoch : Prop :=
  ∀ D : ComplexFibreAnalyticDivisor C σ, ComplexFibreAnalyticRiemannRochAt C σ hSmooth D
```

* Proved for `g ≥ 1`: `complexFibreAnalyticRiemannRoch_of_genus_pos` (`ComplexFibreAnalyticRRGeneral.lean:54`;
  "The case `g = 0` is not treated here").
* Effective `D` is done for all `g`: `complexFibreAnalyticRiemannRochAt_of_nonneg`.
* The wanted g = 0 statement is presumably
  `(hg : complexFibreAnalyticGenus C σ hSmooth = 0) → ComplexFibreAnalyticRiemannRoch C σ hSmooth`.

**Closure:** their `ComplexFibreAnalyticRR*.lean` and Mittag-Leffler files are **vendored (21 files) and build**.
They needed no colliding `*Core` files. `complexFibreAnalyticRiemannRoch_of_genus_pos` uses only standard axioms here (`ComplexFibreAnalyticRRAudit`).

**Route.** The `g ≥ 1` proof uses a holomorphic `ω₀ ≠ 0` for `K`. For g = 0:

1. RR at `D = p` (effective case) gives `h⁰(p) = 2`, so `f` has a single simple pole at `p`.
2. Use the meromorphic form `ω₀ = df` with `div ω₀ = −2p` as `K` (deg −2).
3. Rerun the `χ(E) = h⁰(E) − h⁰(K − E)` argument with a meromorphic `K`.
   The jump bound (`complexFibreAnalyticL_jump_le`) and no-double-jump (`complexFibreRR_no_double_jump`) are genus-free.
4. Alternatively, `deg D < 0 ⇒ h⁰(D) = 0` (argument principle) together with the antitone `χ − deg` gives the two bounds directly.

**Our assets:** none specific (our RR work is the `LineAtlas` / AtlasPort line, not `X_σ`).
**Effort:** 1.5–4k lines. A good candidate for us to take.

### 6b. `HodgeDecompositionExistsSmooth`

`RequestProject/Theta/Surface/DolbeaultReduction.lean:300` (vendored):

```lean
def HodgeDecompositionExistsSmooth : Prop :=
  ∀ α : SmoothRealForm S, α.IsClosedForm → ∃ (f : holForms S) (φ : M → ℝ),
    ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z - reMulCLM (f.1 i z)) z
```

**Already proved on `X_σ` by them:** `hodgeDecompositionExistsSmooth_xSigma (hConnected)`
(`Surface/DolbeaultXSigma.lean:267`, vendored, so it builds here). It stays open for an abstract `FiniteHolAtlas`.

* Our branch has the AtlasPort Dolbeault and Laplacian ports for abstract atlases
  (`Jorgenson/Surface/AtlasPort/**`, `SurfaceSmoothAdjointDomain`, `PlumbingSpinHodgeEnergy`).
* Those would give it for our plumbing / torus model atlases if anyone needs it there. Their D01 needs only `X_σ`.

**Action:** confirm with Faltings whether any consumer still needs the abstract form. If not, this item is closed.

### 6c. `FaltingsEllipticPrintedGreenExpansion`

`RequestProject/Faltings/Elliptic/TorusGreenNormalization.lean:208` (vendored):

```lean
def FaltingsEllipticPrintedGreenExpansion (τ : ℂ) : Prop :=
  ∀ z : ℂ, (∀ j k : ℤ, z ≠ j + k * τ) →
    Tendsto (fun M : ℕ => -∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        ∑' n : ℤ, if m = 0 ∧ n = 0 then (0 : ℂ) else
          (τ.im : ℂ) * cexp (-(2 * π * I * ((m : ℂ) * ((z.re - z.im * τ.re / τ.im : ℝ) : ℂ) +
            (n : ℂ) * ((z.im / τ.im : ℝ) : ℂ)))) /
            (2 * π * ((‖(n : ℂ) - (m : ℂ) * τ‖ ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (faltingsEllipticTorusGreen τ z : ℂ))
```

Here `faltingsEllipticTorusGreen τ z = log ‖θ‖(τ, z + (1+τ)/2) − log ‖η‖(τ)`.

**What we have.** Our genus-one Kronecker-limit programme covers exactly these lattice sums:

* `ForwardEllipticShiftedCotangentRow` (the row `Σ_n 1/((n+a)²+b²)` by the cotangent partial fraction);
* `ForwardEllipticGeneralKroneckerRows` (the m-th row at `s = 1` is `2π/(m b)·Re(q^m/(1−q^m))`);
* `ForwardEllipticComplexLambert*`, `ForwardEllipticCotangentNome`, `ForwardEllipticOriginalRowEta*`;
* the flat-torus Fourier basis / Fubini files.

Caveat: several of these headers say "Uncompiled source", so check their build state before relying on them.

**Route.**

1. For fixed `m ≠ 0`, the inner sum over `n` is a shifted Poisson / cotangent row.
   With phase `e^{−2πi n y/b}` it equals `(b/2|m|b)·e^{…}` times a geometric series in `q^{|m|}`.
2. Summing over `|m| ≤ M` gives the log of the product expansion of `|θ|` and `|η|`, i.e. `log|1 − q^m e^{2πiz}|` terms.
3. Add the `m = 0` row (a Bernoulli polynomial in `y/b`) to get `πb·B₂(y/b)`.

This matches `log ‖θ‖ − log ‖η‖` through Jacobi's triple product, which Mathlib has as `jacobiTheta₂` facts.
Conditional convergence is only in `m`, and the symmetric partial sums are what is stated.

**Effort:** 2–5k lines. This is a good match for our Kronecker-row files: **recommended first deliverable from us**.
Note that Faltings does not need it for their chain: it is recorded "not proved here", with `c = −log‖η‖` obtained directly.

---

## 7. Build status (this worktree, after vendoring)

`lake build` of all 98 vendored modules plus `Theta.AuditM8a` gives **Build completed successfully (8485 jobs)**.

* No `sorry`.
* Every `#print axioms` in the vendored audits (AuditM8a, AuditMT5D, AuditTheta6/6b/7, MarkingExistenceAudit,
  ComplexFibreAnalyticRRAudit) reports only `[propext, Classical.choice, Quot.sound]`.

Built:

* targets 1 and 1′: `Theta.Surface.FaltingsThetaPic` (`RiemannClassical`, `thetaNormPic`), `Theta.Surface.FaltingsThetaVanishing` (`RiemannVanishingMult`);
* their dependencies `CupUnimodular` and `ChainJacobian`;
* target 2: `Faltings.Elliptic.FibreTorusMeasure`;
* item 6c: `Faltings.Elliptic.TorusGreenNormalization`;
* item 6a: `Archimedean.ComplexFibreAnalyticRRGeneral`.

**Two vendored files needed a proof-only patch.** Neither touches a statement. Both failures come from the same
environment difference, not from the toolchain: our un-minimised infrastructure has **wider transitive Mathlib imports**.
In particular, our `Archimedean/ChartL2CompactMultiplier.lean` still imports `Mathlib.MeasureTheory.Function.Holder`;
theirs dropped it. That import brings `CStarModule` simp lemmas and extra instance search paths into scope.

1. `RequestProject/Archimedean/ComplexFibreNonnegativeBergmanDensity.lean:41`:
   `simp [v, sum_inner, inner_smul_left]` → `simp [v, sum_inner, inner_smul_left, mul_comm]`.
   The `CStarModule.inner_sum_left` / `inner_op_smul_left` simp lemmas leave the goal as `⟪b a, x⟫ * f (b a)` instead of `f (b a) * ⟪b a, x⟫`.
2. `RequestProject/Theta/Surface/LoopIntersection.lean:94`: added
   `set_option synthInstance.maxHeartbeats 200000 in` before `theorem innerDual_bijective`.
   Without it, `Module.Finite ℝ (holForms S →ₗ[ℂ] ℂ)` hits a typeclass timeout at the default 20000 heartbeats.

The clean alternative would remove both patches: replace our `ChartL2CompactMultiplier.lean` with theirs (the narrowed
imports and a different, non-`holderL` definition body). That file has 270 downstream files on our branch, including
the active `Gluing/CollarDtN*` and `Degeneration/PairZeroFibreMarking1*` files. It was therefore **not** done while
other workers are active. It should be revisited in a quiet window, together with the other 26 import-minimised files.

Not vendored: target 3 (dropped). `MetricDefectBridge_*` (D05 context) is Mathlib-only and trivially vendorable if wanted.

## 8. Suggested priority for us

1. **6c** `FaltingsEllipticPrintedGreenExpansion`: closest to our existing Kronecker-row work; self-contained.
2. **6a** analytic RR at g = 0: small, and their genus-free jump lemmas do most of the work. Their RR files are already vendored and built.
3. **2** uniformization data at g = 1: medium. It uses (6a)-style RR at g = 1 and our torus Liouville pattern.
4. **5** L6: large. (**1**, Riemann's theorem / vanishing, is done; see the phase 3 update in §1.)
5. **4** D05: needs a pinned statement from Faltings first.
