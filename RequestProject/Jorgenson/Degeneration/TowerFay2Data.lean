module

public import RequestProject.Jorgenson.Degeneration.MarkingLiftLattice
public import RequestProject.Jorgenson.Degeneration.LiftBilinearChosen

/-!
# Redesigned tower data `TowerFay2`: compatible old loops and embedded crossing arcs

`MarkingLift` (the eventual zero-characteristic fibre markings of a level) cannot hold from the
data `TowerFay L` (see `MarkingLift.lean`): it needs

* (i) **compatibility**: old embedded loops of the marking `mB` whose chains are *literally* the
  Fay chains of the seed data (`OldLoops`, necessary by `compatible_of_markingLift`);
* (ii) **a new B-loop datum**: an embedded C¹ exterior arc between the marked cut points, joining
  the neck C¹ (radial directions at both cut points), with the crossing periods of the seed data
  and with spin value `0` of its neck closures.

This file defines the data:

* `chainImage C`: the point set of a chart chain;
* `ArcGeom S R r`: an embedded C¹ chain in the exterior of `R` from the second to the first cut
  point (radius `r`), with radial junction directions and avoiding the two radial cut segments
  `[0, r)` of the marked charts; `ArcDatum D`: arc geometry at `D.r` with the periods of
  `D.P.crossing.chain` on every exterior differential;
* `Closes A τ bNew`: `bNew` is a neck closure of `A` on the plumbing fibre at `τ`: the pushed arc
  followed by a monotone C¹ reparametrization of Codex's neck crossing `neckCrossing τ r`;
* `ArcSpinEven Q A`: for all Codex parameters `τ = parameterValue k`, `k` large, every neck
  closure has spin value `0` for Codex's plumbed spin structure of `Q`;
* `ArcPackage L T`: arcs for the base pair and every reserved pair, spin even, with the avoidance
  and cut-surface conditions which keep them liftable along the tower;
* **`TowerFay2 L`**: `TowerFay L` together with old loops of `mB` for the base pair *and* for every
  reserved pair (compatibility), and an `ArcPackage`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift

attribute [local instance] fiberChartedSpace

/-! ### Images of chains -/

section Image

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **The point set of a chart chain.** -/
def chainImage {n : ℕ} (C : ChartChain S n) : Set M :=
  ⋃ k, (fun t => (S.chart (C.index k)).symm (C.curve k t)) '' Icc (0 : ℝ) 1

/-- The point set of a loop. -/
abbrev loopImage (γ : ArithCoh.Theta.EmbeddedLoop S) : Set M := chainImage γ.chain

end Image

/-! ### Arc data -/

section Arc

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι} {Ω : Matrix ι ι ℂ}

/-- **The geometry of an embedded C¹ crossing arc** of the marked pair `R` at cut radius `r`: a
chain of the exterior atlas from the second cut point to the first with

* nonvanishing velocity, C¹ joins, injectivity (each join counted once; the endpoint is not hit
  earlier);
* radial junction directions: outward (real positive) at the start in the coordinate `R.second`,
  inward (real negative) at the end in the coordinate `R.first` — the directions of Codex's neck
  crossing at its two ends;
* it avoids the radial cut segments `R.first.symm [0, r)` and `R.second.symm [0, r)` (which carry
  the neck crossing in the limit `τ → 0`). -/
structure ArcGeom (S : FiniteHolAtlas X) (R : BaseCharts X) (r : ℝ) (hr : 1 / 4 < r)
    (hr1 : r < 1) where
  n : ℕ
  chain : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n
  start_eq : chain.start = secondCutPoint R r hr hr1
  finish_eq : chain.finish = firstCutPoint R r hr hr1
  regular : ∀ k, ∀ t ∈ uIcc (0 : ℝ) 1, deriv (chain.curve k) t ≠ 0
  velocity_join : ∀ k : Fin n,
    deriv (transition (openAtlas S R.exterior R.exterior_nonempty).chart (chain.index k.castSucc)
        (chain.index k.succ)) (chain.curve k.castSucc 1) * deriv (chain.curve k.castSucc) 1 =
      deriv (chain.curve k.succ) 0
  injective : ∀ (k l : Fin (n + 1)) (s t : ℝ), s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
    ((openAtlas S R.exterior R.exterior_nonempty).chart (chain.index k)).symm (chain.curve k s) =
      ((openAtlas S R.exterior R.exterior_nonempty).chart (chain.index l)).symm
        (chain.curve l t) → k = l ∧ s = t
  finish_ne : ∀ (k : Fin (n + 1)) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
    ((openAtlas S R.exterior R.exterior_nonempty).chart (chain.index k)).symm (chain.curve k s) ≠
      chain.finish
  start_dir : ∃ v : ℝ, 0 < v ∧ HasDerivWithinAt
    (fun t => R.second ((((openAtlas S R.exterior R.exterior_nonempty).chart (chain.index 0)).symm
      (chain.curve 0 t) : R.exterior) : X)) (v : ℂ) (Ici 0) 0
  finish_dir : ∃ v : ℝ, 0 < v ∧ HasDerivWithinAt
    (fun t => R.first ((((openAtlas S R.exterior R.exterior_nonempty).chart
      (chain.index (Fin.last n))).symm (chain.curve (Fin.last n) t) : R.exterior) : X))
      (-(v : ℂ)) (Iic 1) 1
  avoid_first : ∀ x : ℝ, 0 ≤ x → x < r →
    R.first.symm x ∉ chainImage (toBaseChain S R.exterior R.exterior_nonempty chain)
  avoid_second : ∀ x : ℝ, 0 ≤ x → x < r →
    R.second.symm x ∉ chainImage (toBaseChain S R.exterior R.exterior_nonempty chain)

/-- The point set of an arc (in the surface). -/
abbrev ArcGeom.image {S : FiniteHolAtlas X} {R : BaseCharts X} {r : ℝ} {hr : 1 / 4 < r}
    {hr1 : r < 1} (A : ArcGeom S R r hr hr1) : Set X :=
  chainImage (toBaseChain S R.exterior R.exterior_nonempty A.chain)

/-- The arc as Codex's `CrossingArc`. -/
def ArcGeom.crossing {S : FiniteHolAtlas X} {R : BaseCharts X} {r : ℝ} {hr : 1 / 4 < r}
    {hr1 : r < 1} (A : ArcGeom S R r hr hr1) : CrossingArc R S r hr hr1 :=
  ⟨A.n, A.chain, A.start_eq, A.finish_eq⟩

/-- **An embedded C¹ crossing arc for seed data `D`**: arc geometry at the cut radius `D.r` with
the periods of Codex's crossing chain `D.P.crossing.chain` on every exterior differential. -/
structure ArcDatum (D : SeedFay S R r₁ r₂ Ω) extends ArcGeom S R D.r D.hr D.hr1 where
  periods : ∀ ω : Differential (openAtlas S R.exterior R.exterior_nonempty) ℂ,
    chain.integral ω = D.P.crossing.chain.integral ω

/-- The point set of an arc datum. -/
abbrev ArcDatum.image {D : SeedFay S R r₁ r₂ Ω} (A : ArcDatum D) : Set X := A.toArcGeom.image

variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)

/-- The plumbing fibre atlas of `S` at the pair `R` and parameter `τ`. -/
abbrev pairFib (τ : Parameter) : FiniteHolAtlas (Fiber R τ) :=
  plumbingDifferentialAtlas R τ S hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂)

/-- **`bNew` is a neck closure of the arc `A` on the fibre at `τ`**: its first `A.n + 1` segments
are the pushed segments of `A` (exterior charts), and its last segment is Codex's neck crossing
`neckCrossing τ r` (neck chart) composed with a C¹ strictly monotone reparametrization of
`[0, 1]`. -/
def Closes {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1) (τ : Parameter)
    (bNew : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ)) : Prop :=
  ∃ h : bNew.len = A.n + 1,
    (∀ k : Fin (A.n + 1),
      bNew.chain.index (Fin.cast (congrArg (· + 1) h.symm) k.castSucc) =
          Sum.inl (A.chain.index k) ∧
        bNew.chain.curve (Fin.cast (congrArg (· + 1) h.symm) k.castSucc) = A.chain.curve k) ∧
    bNew.chain.index (Fin.cast (congrArg (· + 1) h.symm) (Fin.last (A.n + 1))) = Sum.inr () ∧
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ φ 1 = 1 ∧ ContDiff ℝ 1 φ ∧ StrictMonoOn φ (Icc 0 1) ∧
      bNew.chain.curve (Fin.cast (congrArg (· + 1) h.symm) (Fin.last (A.n + 1))) =
        fun t => neckCrossing τ r (φ t)

/-- **Spin evenness of an arc**: for all Codex parameters `τ` of value `parameterValue k`, `k`
large (these are the parameters of every normalized seed collection), every neck closure of `A`
on the fibre at `τ` has spin value `0` for Codex's plumbed spin structure of `Q`. -/
def ArcSpinEven (Q : SpinAtlas S) {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
    (A : ArcGeom S R r hr hr1) : Prop :=
  ∀ᶠ k in atTop, ∀ τ : Parameter, τ.value = parameterValue k →
    ∀ bNew : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ),
      Closes hcharts hr₁ hr₂ A τ bNew →
        ArithCoh.Theta.spinQuadratic _
          (spinCocycle (plumbingSpinAtlas R τ S Q r₁ r₂ hr₁ hr₂ hcharts))
          (spinData_spinCocycle (plumbingSpinAtlas R τ S Q r₁ r₂ hr₁ hr₂ hcharts))
          bNew.toImmersedLoop = 0

end Arc

/-! ### The redesigned Fay data of a level -/

variable {g d : ℕ}

/-- The marked charts' domains of a pair, as one set. -/
abbrev pairSources {X : Type} [TopologicalSpace X] (R : BaseCharts X) : Set X :=
  R.first.source ∪ R.second.source

/-- **The arc data of a level with Fay data `T`**: embedded C¹ crossing arcs for `T.base` and for
every `T.res k`, all spin even for `L.Q`; the base arc stays in the exterior of every reserved
pair; the reserved arcs avoid the marked chart domains of the base pair and of the other reserved
pairs; every arc is disjoint from the loops of `T.mB` (cut-surface condition), and the arcs are
pairwise disjoint. -/
structure ArcPackage (L : TowerLevel g d) (T : TowerFay L) where
  arcB : ArcDatum T.base
  arcR : ∀ k, ArcDatum (T.res k)
  arcB_spin : ArcSpinEven L.hcharts L.he₁ L.he₂ L.Q arcB.toArcGeom
  arcR_spin : ∀ k, ArcSpinEven L.hcharts (L.res k).hr₁ (L.res k).hr₂ L.Q (arcR k).toArcGeom
  arcB_avoid : ∀ k, arcB.image ⊆ ((L.res k).R.exterior : Set L.X)
  arcR_avoidB : ∀ k, Disjoint (arcR k).image (pairSources L.B)
  arcR_avoid : ∀ k l, k ≠ l → Disjoint (arcR k).image (pairSources (L.res l).R)
  arcB_cut : ∀ i, Disjoint arcB.image (loopImage (T.mB.a i)) ∧
    Disjoint arcB.image (loopImage (T.mB.b i))
  arcR_cut : ∀ k i, Disjoint (arcR k).image (loopImage (T.mB.a i)) ∧
    Disjoint (arcR k).image (loopImage (T.mB.b i))
  arcs_disjoint : (∀ k, Disjoint arcB.image (arcR k).image) ∧
    ∀ k l, k ≠ l → Disjoint (arcR k).image (arcR l).image

/-- **The redesigned Fay data of a tower level.** Besides `TowerFay L`:

* `oldB`, `oldR k`: the loops of the marking `mB` are exterior embedded loops for the base pair
  and for every reserved pair, with chains literally the Fay chains of `base`, `res k`
  (compatibility);
* `arcs`: the arc data (`ArcPackage`). -/
structure _root_.ArithCoh.Jorgenson.Degeneration.PairTower.TowerFay2 (L : TowerLevel g d)
    extends TowerFay L where
  oldB : OldLoops toTowerFay.base.N toTowerFay.base.P toTowerFay.mB
  oldR : ∀ k, OldLoops (toTowerFay.res k).N (toTowerFay.res k).P toTowerFay.mB
  arcs : ArcPackage L toTowerFay

/-- **`TowerFay2` data is compatible** (in the sense of `MarkingLift`). -/
theorem towerFay2_compatible {L : TowerLevel g d} (T : TowerFay2 L) : T.toTowerFay.Compatible :=
  ⟨T.oldB⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2
