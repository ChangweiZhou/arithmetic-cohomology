module

public import RequestProject.Jorgenson.Surface.AtlasPlumbingPolyakov
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAnalyticData

/-!
# Cited inputs C3 and C4 as named Props about concrete objects

This file implements Phase 0, item 4 of `docs/Jorgenson/ROADMAP_REVIEW.md` (reviews M2 and
M3), following the joint decisions of `docs/Jorgenson/ROADMAP.md`. Every statement below is a
`def … : Prop`. Nothing here is assumed: no axiom, and no `sorry`.

## The concrete objects

The one-node degenerating family is Codex's plumbing `Fiber B τ` of a compact base `X` at the
two marked disks of `B : BaseCharts X`. It carries the grafted metric built from one fixed
background metric `A` on `X`.

- If `X` is connected, the limit nodal curve is irreducible with one non-separating node.
- Its normalization is `X` itself.
- The grafted metric is exactly the hyperbolic collar model in the middle of the neck, so it
  is "hyperbolic near the developing node".

**The compact endpoint `(X′, µ′)` is the base `X` with its background metric `A`**, read on the
finite atlas `S` (`baseAtlasMetric`).

- The scalar structure constant c = log det*Δ − log vol is `plumbingStructureConst` on the
  fibre and `baseStructureConst` on the base. Both use the AtlasPort scalar Laplacian, built
  by the same construction as `plumbingZetaDeterminant` (`Surface/AtlasPlumbing.lean`).
- The spin log-determinant is `plumbingSpinLogDet` on the fibre and `baseSpinLogDet` on the
  base. Both use the AtlasPort line Laplacian of the spin line, with the area density and the
  metric A^{-1/2} on S induced by the same `A`.

**Same rate and isometric collars (Def 3.7; Thm 3.11's hypothesis).** The two families use the
same plumbing parameters `τ n`, and their background metrics agree on the two marked unit
disks (`MatchedMarkedDisks`). Then the two neck metrics are identical, chart for chart. So the
pinching geodesics have equal lengths, and the cusped limits have isometric cusp
neighbourhoods.

## Why A is a legitimate compact endpoint

- The paper's µ′ is the compact metric obtained by erasing the cusps (Def 3.9, Prop 3.10). It
  agrees with the cusped limit metric outside the cusp discs.
- The cusped limit agrees with `A` outside the marked unit disks, and inside them the two
  pair members are isometric.
- So µ′ᵢ and `Aᵢ` differ by conformal factors supported in matched disks. The anomaly of
  c = log det*Δ − log vol (Polyakov, `plumbing_polyakov_scalar`) and of log det Δ_S (h⁰ = 0) is a
  local integral, so it is the same on both pair members and cancels in the differences used
  below.
- This is why C3 is stated for c, not for log det*Δ: log vol is not local.

## Normalization

The AtlasPort operators are ∂̄*∂̄, which is ¼ of the paper's Δ (review M8). The volume is the
integral of the area density. Both constants cancel in every statement here:

- log det(kΔ) = log det Δ + ζ(0) log k;
- ζ_O(0) = (1−g)/3 − 1 and, with h⁰ = 0, ζ_S(0) = (g−1)/6 depend only on the genus;
- each pair member drops its genus by exactly 1 at the node.

So the shifts on the two sides of each limit are equal. (This is the reason, not a proof; the
genus formulas for ζ(0) are not formalized here.)

## Contents

- **C3** (`Theorem311Compact`, `CitedInputC3`). JoLu Thm 3.11 in the compact-endpoint form that
  the proof of Thm 3.13 actually uses:
  c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, µ′₁) − c(X′₀, µ′₀).
  This is a cited input (Lundelius, JoLu1, JoLu2). Caveat (review M3): the printed Thm 3.11
  keeps sev terms, and the paper never derives the sev cancellation this form needs, namely
  sev(X_ℓ) → sev(cusped limit), including small eigenvalues tending to ¼ from below. The
  compact-endpoint form therefore also cites that continuity.
- **C4** (`Theorem312Compact`, `TargetC4`). Thm 3.12 for S in compact-endpoint form. This is
  the paper's own result and the main analytic target, so it is a target to discharge, not a
  citation. It splits as:
  - `Theorem312Cusped relCusp`: the ℓ → 0 limit is the cusped relative S-log-determinant
    (Thm 4.1; `ZetaContinuity.theorem_3_12` with the cusped endpoint);
  - `SCuspErasing relCusp`: that equals the compact difference (Thm 4.2 plus
    r-independence; review M2). `SCuspErasingLimit` and `SCuspErasingRIndependence` give it
    (`sCuspErasing_of_limit_of_rIndependence`).

  **Missing concrete object.** No operator on a cusped surface exists on this branch:
  AtlasPort is compact-only (`[CompactSpace 𝔐]`), and `Degeneration/` has cusp geometry only.
  So the cusped relative S-log-determinant (Def 4.6) of the limit pair is a parameter
  `relCusp : ℝ`, and the cusp-erasing family r ↦ relative S-log-det(µ^{(r)}) is a parameter
  `relDetR : ℝ → ℝ`.

  With these free, the split is vacuous: `theorem312Compact_iff_exists_cusped` shows that
  `Theorem312Compact` ↔ ∃ relCusp, `Theorem312Cusped relCusp` ∧ `SCuspErasing relCusp`.
  Under the anti-vacuity rule (joint decision 3), C4 may be discharged through the split only
  once `relCusp` and `relDetR` are definitions built from a concrete cusped S-operator.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry

namespace ArithCoh.Jorgenson.CitedInputs

/-! ### The compact endpoint: the base with its background metric -/

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (S : FiniteHolAtlas X) (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The fixed background metric `A` of the base (the compact metric µ′ of the normalization),
read on the finite atlas `S`. This is the same `A` from which the grafted fibre metric is
built. -/
def baseAtlasMetric : AtlasMetric S.chart :=
  A.reindex (fun i => ⟨S.chart i, hcharts i⟩) S.cover

omit [T2Space X] [IsManifold complexModel ∞ X] [CompactSpace X] in
theorem baseAtlasMetric_weight (i : S.ι) (z : ℂ) :
    (baseAtlasMetric S hcharts A).weight i z = A.weight ⟨S.chart i, hcharts i⟩ z := rfl

/-- The scalar line atlas of the base on its finite atlas `S`. -/
def baseLineAtlas : LineAtlas X :=
  scalarLineAtlas S.chart (baseAtlasMetric S hcharts A).cover
    (baseAtlasMetric S hcharts A).holomorphic

/-- A finite smooth partition of unity subordinate to the base charts. -/
def basePartition : ComplexFibreFiniteFramePartition (baseLineAtlas S hcharts A) :=
  scalarFramePartition S.chart (baseAtlasMetric S hcharts A).cover
    (baseAtlasMetric S hcharts A).holomorphic

/-- The area density of the background metric `A` on the base. -/
def baseArea : ComplexFibreSmoothAreaDensity (baseLineAtlas S hcharts A) :=
  atlasMetricAreaDensity (baseAtlasMetric S hcharts A)

/-- The unit metric on the trivial line of the base. -/
def baseUnitMetric : ComplexFibreSmoothLineCoefficientMetric (baseLineAtlas S hcharts A) :=
  scalarUnitLineMetric S.chart (baseAtlasMetric S hcharts A).cover
    (baseAtlasMetric S hcharts A).holomorphic

/-- **c(X′, µ′)**: the scalar structure constant log det*Δ − log vol of the base `X` with its
background metric `A` (AtlasPort normalization). -/
def baseStructureConst : ℝ :=
  Lemma62Surface.structureConst (baseLineAtlas S hcharts A) (basePartition S hcharts A)
    (baseArea S hcharts A) (baseUnitMetric S hcharts A)

variable (P : SpinAtlas S)

/-- The eigenvalues of the spin Laplacian of the base: the AtlasPort line Laplacian of the spin
line of `P`, with the area density of `A` and the induced metric `A^{-1/2}` on S. -/
abbrev baseSpinEigenvalue :=
  complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas P)
    (spinAnalyticPartition P) (spinAnalyticArea P (baseAtlasMetric S hcharts A))
    (spinAnalyticMetric P (baseAtlasMetric S hcharts A))

/-- **log det Δ_{S,µ′}(X′)**: the spin log-determinant of the base with its background
metric. -/
def baseSpinLogDet : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas P) (spinAnalyticPartition P)
    (spinAnalyticArea P (baseAtlasMetric S hcharts A))
    (spinAnalyticMetric P (baseAtlasMetric S hcharts A)))

/-- **h⁰(X′, S) = 0**, in spectral form: the spin Laplacian of the base has no zero
eigenvalue. Its kernel is the holomorphic sections of S. -/
def BaseSpinNoHarmonic : Prop :=
  IsEmpty (HeatZetaBridge.ZeroIndex (baseSpinEigenvalue S hcharts A P))

end Base

/-! ### The degenerating fibres -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- **c(X_ℓ, µ_ℓ)**: the scalar structure constant log det*Δ − log vol of the plumbing fibre
with the grafted metric, from the same Laplacian as `plumbingZetaDeterminant`. -/
def plumbingStructureConst : ℝ :=
  Lemma62Surface.structureConst (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
    (plumbingPartition B τ S hcharts hfirst hsecond A)
    (plumbingArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

theorem plumbingStructureConst_eq :
    plumbingStructureConst B τ S hcharts hfirst hsecond A =
      Real.log (plumbingZetaDeterminant B τ S hcharts hfirst hsecond A) -
        Real.log (complexFibrePartitionHeatAreaIntegral
          (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)).re := rfl

variable (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first)
  (he₂ : S.chart e₂ = B.second)

/-- **log det Δ_{S,µ_ℓ}(X_ℓ)**: the spin log-determinant of the plumbing fibre. It uses
Codex's plumbing spin line, built from the base spin data `P`, with the grafted area density and
its induced metric on S. -/
def plumbingSpinLogDet : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))

end Fibre

/-! ### Same-rate grafted pairs -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]

/-- **Isometric collars.** The two background metrics agree on the two marked unit disks, in
the marked coordinates. With equal plumbing parameters this makes the two neck metrics
identical (`finitePlumbingMetric_neck_weight`), so the two families degenerate at the same
rate (Def 3.7) with isometric collars, as Thm 3.11 assumes. The cusped limits then have
isometric cusp neighbourhoods. -/
def MatchedMarkedDisks (B₁ : BaseCharts X₁) (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
    (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
    (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
    (B₀ : BaseCharts X₀) (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (A₀ : AtlasMetric (baseMetricChart (X := X₀))) : Prop :=
  ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    A₁.weight ⟨B₁.first, hfirst₁⟩ z = A₀.weight ⟨B₀.first, hfirst₀⟩ z ∧
      A₁.weight ⟨B₁.second, hsecond₁⟩ z = A₀.weight ⟨B₀.second, hsecond₀⟩ z

variable (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
  (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
  (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (τ : ℕ → Parameter)

/-- **C3: Theorem 3.11, compact-endpoint form** (review M3), for the same-rate grafted pair
plumbed with the common parameters `τ n`:

  c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, µ′₁) − c(X′₀, µ′₀),

where X_{ℓ,i} = `Fiber Bᵢ (τ n)` with the grafted metric, and (X′ᵢ, µ′ᵢ) = (Xᵢ, Aᵢ). The paper
prints this with sev terms and the indexing misprints recorded in `PAPER_STATUS.md`. This form
also cites the sev cancellation, which the paper does not derive. -/
def Theorem311Compact : Prop :=
  Tendsto (fun n => plumbingStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
      plumbingStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀) atTop
    (𝓝 (baseStructureConst S₁ hcharts₁ A₁ - baseStructureConst S₀ hcharts₀ A₀))

variable (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)

/-- **C4, compact-endpoint form: Theorem 3.12 for S as used in Thm 3.13.** For the same-rate
grafted pair with spin data `Pᵢ` on the bases:

  log det Δ_S(X_{ℓ,1}) − log det Δ_S(X_{ℓ,0}) → log det Δ_{S,µ′₁}(X′₁) − log det Δ_{S,µ′₀}(X′₀).

This is the paper's own theorem and the main analytic target, so it is a statement to be
discharged, not a cited input. Its hypotheses (`TargetC4`) are irreducibility, matched marked
disks, τ → 0, and h⁰(X′ᵢ, S) = 0. -/
def Theorem312Compact : Prop :=
  Tendsto (fun n => plumbingSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
      plumbingSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀) atTop
    (𝓝 (baseSpinLogDet S₁ hcharts₁ A₁ P₁ - baseSpinLogDet S₀ hcharts₀ A₀ P₀))

/-- **C4, ℓ → 0 step: Theorem 3.12 for S with the cusped endpoint** (Thm 4.1; review M2). The
relative spin log-determinants converge to `relCusp`, the cusped relative S-log-determinant
log det*Δ_{µ₁,X₁;µ₀,X₀}[S] of Def 4.6 for the cusped limit pair.

**Missing concrete object:** there is no S-operator on a cusped surface yet (AtlasPort is
compact-only), so `relCusp` is a free real. See `theorem312Compact_iff_exists_cusped` for the
resulting vacuity. -/
def Theorem312Cusped (relCusp : ℝ) : Prop :=
  Tendsto (fun n => plumbingSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
      plumbingSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀) atTop (𝓝 relCusp)

/-- **Determinant-level cusp erasing for S** (Thm 4.2 together with r-independence; review M2).
The cusped relative S-log-determinant equals the difference of the compact spin
log-determinants of the normalizations with the compact metrics. The paper (p. 31) uses this
without stating it for S. `relCusp` is a free real; see `Theorem312Cusped`. -/
def SCuspErasing (relCusp : ℝ) : Prop :=
  relCusp = baseSpinLogDet S₁ hcharts₁ A₁ P₁ - baseSpinLogDet S₀ hcharts₀ A₀ P₀

/-- **Theorem 4.2 at determinant level for S.** The relative S-log-determinant of the
cusp-erasing metric family µ^{(r)} (Def 3.9) on the cusped limit pair tends, as r → 0⁺, to the
compact difference.

**Missing concrete object:** `relDetR r` is the relative S-log-determinant for µ^{(r)}, a free
function until a cusped S-operator exists. -/
def SCuspErasingLimit (relDetR : ℝ → ℝ) : Prop :=
  Tendsto relDetR (𝓝[>] 0)
    (𝓝 (baseSpinLogDet S₁ hcharts₁ A₁ P₁ - baseSpinLogDet S₀ hcharts₀ A₀ P₀))

/-- **r-independence for S** (review M2): the S-analogue of Prop 3.10's "for every r", which the
paper never states for S. For all small r, the relative S-log-determinant of the cusp-erasing
family µ^{(r)} equals that of the cusped metrics. The review's proof sketch is to modify both
compact families identically inside the isometric collars, use compact spin Polyakov
(locality), and let ℓ → 0 for each profile. -/
def SCuspErasingRIndependence (relCusp : ℝ) (relDetR : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) r₀, relDetR r = relCusp

omit [IsManifold complexModel ∞ X₁] [IsManifold complexModel ∞ X₀] in
/-- Theorem 4.2 plus r-independence gives determinant-level cusp erasing for S. -/
theorem sCuspErasing_of_limit_of_rIndependence {relCusp : ℝ} {relDetR : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hlim : SCuspErasingLimit S₁ hcharts₁ A₁ S₀ hcharts₀ A₀ P₁ P₀ relDetR)
    (hind : SCuspErasingRIndependence relCusp relDetR r₀) :
    SCuspErasing S₁ hcharts₁ A₁ S₀ hcharts₀ A₀ P₁ P₀ relCusp := by
  have hev : relDetR =ᶠ[𝓝[>] (0 : ℝ)] fun _ => relCusp := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr using hind r hr
  have hconst : Tendsto relDetR (𝓝[>] (0 : ℝ)) (𝓝 relCusp) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique hconst hlim

/-- The cusped ℓ → 0 limit together with cusp erasing gives the compact-endpoint form. -/
theorem theorem312Compact_of_cusped {relCusp : ℝ}
    (hcusp : Theorem312Cusped B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ relCusp)
    (herase : SCuspErasing S₁ hcharts₁ A₁ S₀ hcharts₀ A₀ P₁ P₀ relCusp) :
    Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
  unfold Theorem312Cusped at hcusp
  unfold SCuspErasing at herase
  unfold Theorem312Compact
  rwa [herase] at hcusp

/-- **Vacuity of the split while `relCusp` is free.** The compact-endpoint form is equivalent
to the existence of *some* real satisfying both the cusped limit and cusp erasing. So the split
carries content only once `relCusp` is a definition from a concrete cusped S-operator
(anti-vacuity rule, joint decision 3). -/
theorem theorem312Compact_iff_exists_cusped :
    Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
        P₀ e₁₀ e₂₀ he₁₀ he₂₀ ↔
      ∃ relCusp, Theorem312Cusped B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
          P₀ e₁₀ e₂₀ he₁₀ he₂₀ relCusp ∧
        SCuspErasing S₁ hcharts₁ A₁ S₀ hcharts₀ A₀ P₁ P₀ relCusp :=
  ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hc, he⟩ => theorem312Compact_of_cusped _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ hc he⟩

end Pair

/-! ### The universal statements -/

/-- **Cited input C3** (Jorgenson–Lundelius relative O-theory, Thm 3.11 in compact-endpoint
form). Take irreducible one-node grafted families: connected bases, plumbed at their two marked
disks. If they degenerate at the same rate (common `τ n → 0`) with isometric collars
(`MatchedMarkedDisks`), then c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, µ′₁) − c(X′₀, µ′₀). This is a
`Prop` to be assumed by name; it is not an axiom. -/
def CitedInputC3 : Prop :=
  ∀ (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
    [IsManifold complexModel ∞ X₁] [CompactSpace X₁] [ConnectedSpace X₁]
    (X₀ : Type) [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
    [IsManifold complexModel ∞ X₀] [CompactSpace X₀] [ConnectedSpace X₀]
    (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
    (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
    (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
    (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
    (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
    (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
    (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
    (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
    (τ : ℕ → Parameter),
    MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀ →
    Tendsto (fun n => (τ n).value) atTop (𝓝 0) →
    Theorem311Compact B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀ hfirst₀ hsecond₀ A₀ τ

/-- **Target C4** (Thm 3.12 for S, compact-endpoint form), to be discharged; it is not a cited
input. The setting is the same as `CitedInputC3`, with spin data `Pᵢ` on the bases whose
marked charts are atlas charts `S.chart e = B.first`, `S.chart e' = B.second`. The extra
hypothesis is h⁰(X′ᵢ, S) = 0 (`BaseSpinNoHarmonic`). -/
def TargetC4 : Prop :=
  ∀ (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
    [IsManifold complexModel ∞ X₁] [CompactSpace X₁] [ConnectedSpace X₁]
    (X₀ : Type) [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
    [IsManifold complexModel ∞ X₀] [CompactSpace X₀] [ConnectedSpace X₀]
    (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
    (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
    (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
    (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
    (he₂₁ : S₁.chart e₂₁ = B₁.second)
    (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
    (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
    (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
    (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
    (he₂₀ : S₀.chart e₂₀ = B₀.second)
    (τ : ℕ → Parameter),
    MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀ →
    Tendsto (fun n => (τ n).value) atTop (𝓝 0) →
    BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁ →
    BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀ →
    Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀

end ArithCoh.Jorgenson.CitedInputs
