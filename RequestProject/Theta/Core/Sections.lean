module

public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains
public import RequestProject.Jorgenson.Surface.AtlasPort.Core

/-!
# T0 `Sections.lean`: junk-free holomorphic sections of line cocycles on a `FiniteHolAtlas`

## Vendored interface (byte-identical copies from `origin/jorgenson/branch` at commit
`8d3760cf7fdd46379347272ee126de1cbab99e35`; owned by the Jorgenson session, never edit here)

| path | git blob |
|---|---|
| `RequestProject/Jorgenson/Surface/HolAtlasCore.lean` (sha256 `cd2c2b1924b36fa9…`) | `b871d5562c04bad0c5700374b9e92047c0d8f480` |
| `RequestProject/Jorgenson/Degeneration/ConformalAtlasMetric.lean` | `b3d00abe295181c218cf8d7e0d3c2be763458996` |
| `RequestProject/Jorgenson/Degeneration/SurfaceDifferentials.lean` | `4d8aa28d6f7a81f356d3439991a26e308285838e` |
| `RequestProject/Jorgenson/Degeneration/SurfacePeriodBounds.lean` | `8ed8a55ee6b2240b2c161a30e5bbc4aa5c4ff591` |
| `RequestProject/Jorgenson/Degeneration/SurfaceChartChains.lean` | `f0910d1432aa2bcc11c03503de9f097b09c3f812` |
| `RequestProject/Jorgenson/Surface/AtlasPort/Core.lean` | `5589b605473f1b4d0590e6dfc7847a5e6798710c` |

`AtlasPort/Core.lean` imports six files already in our tree, checked byte-identical to the
same commit: `RequestProject/Archimedean/{ChartFrameDbarCovariance, ChartComplementaryWirtingerCovariance,
ChartWirtingerCovariance, ChartForms, ChartWirtinger, TestFunctionDerivative}.lean`.
All of these import only Mathlib and each other.

## Contents

* `LineCocycle S`: a holomorphic line cocycle on the atlas, field shapes as in `LineAtlas`
  (convention: `i`-coordinate `= coeff i j · (j`-coordinate `∘ transition)`).
* `canonicalCocycle S`: the canonical bundle `K`, `coeff i j = deriv (transition i j)` on the
  overlap and `0` off it.
* `LineCocycle.sections c`: the **junk-free** holomorphic sections: `tᵢ` is holomorphic
  (`DifferentiableOn ℂ`, i.e. in `ker ∂̄`) on `(chart i).target`, vanishes off it, and
  `tᵢ = coeff i j · (tⱼ ∘ transition)` on overlaps. `LineCocycle.h0 = finrank`.
* `holForms S = (canonicalCocycle S).sections`, `genus S = finrank (holForms S)`.
* `holForms_eq_inf`: `holForms S` is exactly Jorgenson's `differentialSpace S ℂ` cut down by the
  zero-off-target condition (`junkFreeSpace`), which their `differentialSpace` does not yet impose.
* `LineAtlas.holSections`, `LineAtlas.h0` (same shape, any `LineAtlas`), and the bridge
  `LineCocycle.toLineAtlas` with `LineCocycle.h0_toLineAtlas`.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Differentials
  ArithCoh.Archimedean.AtlasPort

universe u v

/-! ### Generic section spaces for a family of charts and a coefficient cocycle -/

section Generic

variable {M : Type u} [TopologicalSpace M] {ι : Type v}

/-- Functions vanishing outside the chart targets (the junk-free condition). -/
def junkFreeSpace (chart : ι → OpenPartialHomeomorph M ℂ) : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {t | ∀ i z, z ∉ (chart i).target → t i z = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i z hz
    simp only [Pi.add_apply, ha i z hz, hb i z hz, add_zero]
  smul_mem' := by
    intro c a ha i z hz
    simp only [Pi.smul_apply, ha i z hz, smul_zero]

/-- Junk-free holomorphic sections of the line cocycle `coeff` on the charts `chart`:
`tᵢ` is complex differentiable on `(chart i).target` (`∂̄ tᵢ = 0` there), vanishes off it, and
`tᵢ z = coeff i j z * tⱼ (transition i j z)` on the overlap. -/
def lineSectionSpace (chart : ι → OpenPartialHomeomorph M ℂ) (coeff : ι → ι → ℂ → ℂ) :
    Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {t | (∀ i, DifferentiableOn ℂ (t i) (chart i).target) ∧
    (∀ i z, z ∉ (chart i).target → t i z = 0) ∧
    ∀ i j z, z ∈ (transition chart i j).source →
      t i z = coeff i j z * t j (transition chart i j z)}
  zero_mem' := by
    refine ⟨fun i => differentiableOn_const 0, fun _ _ _ => rfl, fun i j z _ => ?_⟩
    simp
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i => (ha.1 i).add (hb.1 i), fun i z hz => ?_, fun i j z hz => ?_⟩
    · simp only [Pi.add_apply, ha.2.1 i z hz, hb.2.1 i z hz, add_zero]
    · simp only [Pi.add_apply]
      rw [ha.2.2 i j z hz, hb.2.2 i j z hz, mul_add]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i => (ha.1 i).const_smul c, fun i z hz => ?_, fun i j z hz => ?_⟩
    · simp only [Pi.smul_apply, ha.2.1 i z hz, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [ha.2.2 i j z hz, mul_left_comm]

theorem lineSectionSpace_le_junkFreeSpace (chart : ι → OpenPartialHomeomorph M ℂ)
    (coeff : ι → ι → ℂ → ℂ) : lineSectionSpace chart coeff ≤ junkFreeSpace chart :=
  fun _ ht => ht.2.1

/-- On the open chart targets, holomorphy may equivalently be stated as `AnalyticOnNhd`. -/
theorem mem_lineSectionSpace_iff_analyticOnNhd (chart : ι → OpenPartialHomeomorph M ℂ)
    (coeff : ι → ι → ℂ → ℂ) (t : ι → ℂ → ℂ) :
    t ∈ lineSectionSpace chart coeff ↔
      (∀ i, AnalyticOnNhd ℂ (t i) (chart i).target) ∧
      (∀ i z, z ∉ (chart i).target → t i z = 0) ∧
      ∀ i j z, z ∈ (transition chart i j).source →
        t i z = coeff i j z * t j (transition chart i j z) := by
  change ((∀ i, DifferentiableOn ℂ (t i) (chart i).target) ∧ _) ↔ _
  simp only [Complex.analyticOnNhd_iff_differentiableOn (chart _).open_target]

/-- A holomorphic transition (member of `complexGroupoid`) is analytic on its source. -/
theorem analyticOnNhd_of_mem_complexGroupoid {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ complexGroupoid) : AnalyticOnNhd ℂ e e.source :=
  ((groupoid_contDiff he).differentiableOn (by simp)).analyticOnNhd e.open_source

end Generic

/-! ### Line cocycles on a `FiniteHolAtlas` -/

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- A holomorphic line cocycle on the atlas `S`. The field shapes are those of
`ArithCoh.Archimedean.AtlasPort.LineAtlas` (with `transition S.chart i j`, which unfolds to
`(S.chart i).symm.trans (S.chart j)`). Convention: `i`-coordinate `= coeff i j · j`-coordinate. -/
structure LineCocycle where
  coeff : S.ι → S.ι → ℂ → ℂ
  coeff_zero : ∀ i j z, z ∉ (transition S.chart i j).source → coeff i j z = 0
  coeff_analytic : ∀ i j, AnalyticOnNhd ℂ (coeff i j) (transition S.chart i j).source
  coeff_self : ∀ i z, z ∈ (S.chart i).target → coeff i i z = 1
  coeff_comp : ∀ i j k z, z ∈ (transition S.chart i j).source →
    (S.chart i).symm z ∈ (S.chart k).source →
      coeff i j z * coeff j k (transition S.chart i j z) = coeff i k z

variable {S} in
/-- The junk-free holomorphic sections of a line cocycle. -/
def LineCocycle.sections (c : LineCocycle S) : Submodule ℂ (S.ι → ℂ → ℂ) :=
  lineSectionSpace S.chart c.coeff

variable {S} in
/-- Analytic `h⁰` of a line cocycle: the dimension of its holomorphic (`ker ∂̄`) sections. -/
def LineCocycle.h0 (c : LineCocycle S) : ℕ := Module.finrank ℂ c.sections

open scoped Classical in
/-- The canonical cocycle `K`: `coeff i j z = deriv (transition i j) z` on the overlap,
`0` off it. Sections of `K` are holomorphic differentials `aᵢ dz`. -/
def canonicalCocycle : LineCocycle S where
  coeff i j z := if z ∈ (transition S.chart i j).source then deriv (transition S.chart i j) z else 0
  coeff_zero i j z hz := if_neg hz
  coeff_analytic i j z hz := by
    have hd : AnalyticAt ℂ (deriv (transition S.chart i j)) z :=
      (analyticOnNhd_of_mem_complexGroupoid (S.holo i j)).deriv z hz
    refine hd.congr ?_
    filter_upwards [(transition S.chart i j).open_source.mem_nhds hz] with w hw
    rw [if_pos hw]
  coeff_self i z hz := by
    have hz' : z ∈ (transition S.chart i i).source := ⟨hz, (S.chart i).map_target hz⟩
    rw [if_pos hz']
    exact transition_deriv_self S.chart i hz
  coeff_comp i j k z hij hk := by
    have hik : z ∈ (transition S.chart i k).source := ⟨hij.1, hk⟩
    have hpj : (S.chart i).symm z ∈ (S.chart j).source := hij.2
    have hjk : transition S.chart i j z ∈ (transition S.chart j k).source := by
      refine ⟨(S.chart j).map_source hpj, ?_⟩
      change (S.chart j).symm ((S.chart j) ((S.chart i).symm z)) ∈ (S.chart k).source
      rw [(S.chart j).left_inv hpj]
      exact hk
    rw [if_pos hij, if_pos hjk, if_pos hik,
      transition_deriv_cocycle S.chart S.holo i j k hij hik, mul_comm]

theorem canonicalCocycle_coeff_of_mem {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    (canonicalCocycle S).coeff i j z = deriv (transition S.chart i j) z := by
  simp [canonicalCocycle, hz]

/-- Holomorphic one-forms on the atlas: junk-free sections of the canonical cocycle. -/
abbrev holForms : Submodule ℂ (S.ι → ℂ → ℂ) := (canonicalCocycle S).sections

/-- The (analytic) genus: the dimension of the space of holomorphic one-forms. -/
def genus : ℕ := Module.finrank ℂ (holForms S)

theorem genus_eq_finrank : genus S = Module.finrank ℂ (holForms S) := rfl

theorem genus_eq_h0_canonical : genus S = (canonicalCocycle S).h0 := rfl

theorem mem_holForms_iff (t : S.ι → ℂ → ℂ) :
    t ∈ holForms S ↔ (∀ i, DifferentiableOn ℂ (t i) (S.chart i).target) ∧
      (∀ i z, z ∉ (S.chart i).target → t i z = 0) ∧
      ∀ i j z, z ∈ (transition S.chart i j).source →
        t i z = (canonicalCocycle S).coeff i j z * t j (transition S.chart i j z) := Iff.rfl

theorem holForms_eq_zero_off_target (w : holForms S) (i : S.ι) {z : ℂ}
    (hz : z ∉ (S.chart i).target) : w.1 i z = 0 :=
  w.2.2.1 i z hz

/-- `holForms S` is Jorgenson's `differentialSpace S ℂ` cut down by the junk-free condition. -/
theorem holForms_eq_inf : holForms S = differentialSpace S ℂ ⊓ junkFreeSpace S.chart := by
  ext t
  have key : ∀ i j z, z ∈ (transition S.chart i j).source →
      ((canonicalCocycle S).coeff i j z * t j (transition S.chart i j z) =
        deriv (transition S.chart i j) z • t j (transition S.chart i j z)) := by
    intro i j z hz
    rw [canonicalCocycle_coeff_of_mem S hz, smul_eq_mul]
  constructor
  · rintro ⟨hd, hj, ht⟩
    exact ⟨⟨hd, fun i j z hz => (ht i j z hz).trans (key i j z hz)⟩, hj⟩
  · rintro ⟨⟨hd, ht⟩, hj⟩
    exact ⟨hd, hj, fun i j z hz => (ht i j z hz).trans (key i j z hz).symm⟩

theorem holForms_le_differentialSpace : holForms S ≤ differentialSpace S ℂ := by
  rw [holForms_eq_inf]
  exact inf_le_left

/-- A holomorphic form as one of Jorgenson's differentials (same coefficients). -/
def holFormToDifferential : holForms S →ₗ[ℂ] Differential S ℂ :=
  Submodule.inclusion (holForms_le_differentialSpace S)

@[simp] theorem coefficient_holFormToDifferential (w : holForms S) (i : S.ι) (z : ℂ) :
    coefficient (holFormToDifferential S w) i z = w.1 i z := rfl

open scoped Classical in
/-- The junk-free representative of one of Jorgenson's differentials: its coefficients cut down
by the indicator of the chart targets. -/
def differentialToHolForm : Differential S ℂ →ₗ[ℂ] holForms S where
  toFun w := ⟨fun i z => if z ∈ (S.chart i).target then coefficient w i z else 0, by
    refine ⟨fun i => (coefficient_holomorphic w i).congr fun z hz => if_pos hz,
      fun i z hz => if_neg hz, fun i j z hz => ?_⟩
    have hzj : transition S.chart i j z ∈ (S.chart j).target := (S.chart j).map_source hz.2
    simp only
    rw [if_pos (show z ∈ (S.chart i).target from hz.1), if_pos hzj,
      canonicalCocycle_coeff_of_mem S hz, ← smul_eq_mul]
    exact coefficient_transform w i j hz⟩
  map_add' w v := by
    ext i z
    simp only [Submodule.coe_add, Pi.add_apply, coefficient_add]
    split_ifs <;> simp
  map_smul' c w := by
    refine Subtype.ext (funext fun i => funext fun z => ?_)
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp

theorem differentialToHolForm_apply_of_mem (w : Differential S ℂ) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) : (differentialToHolForm S w).1 i z = coefficient w i z := by
  simp [differentialToHolForm, hz]

/-- On the chart targets nothing is lost: the holomorphic form of a holomorphic form is itself. -/
theorem differentialToHolForm_holFormToDifferential (w : holForms S) :
    differentialToHolForm S (holFormToDifferential S w) = w := by
  classical
  ext i z
  by_cases hz : z ∈ (S.chart i).target
  · exact differentialToHolForm_apply_of_mem S _ hz
  · simp [differentialToHolForm, hz, holForms_eq_zero_off_target S w i hz]

theorem transition_analyticOnNhd (i j : S.ι) :
    AnalyticOnNhd ℂ ((S.chart i).symm.trans (S.chart j))
      ((S.chart i).symm.trans (S.chart j)).source :=
  analyticOnNhd_of_mem_complexGroupoid (S.holo i j)

/-! ### Line atlases (`M : Type`) -/

section LineAtlasSections

variable {N : Type} [TopologicalSpace N]

/-- Junk-free holomorphic sections of a `LineAtlas`, of the same shape as
`LineCocycle.sections`. -/
def _root_.ArithCoh.Archimedean.AtlasPort.LineAtlas.holSections (L : LineAtlas N) :
    Submodule ℂ (L.ι → ℂ → ℂ) :=
  lineSectionSpace L.chart L.coeff

/-- Analytic `h⁰` of a `LineAtlas`. -/
def _root_.ArithCoh.Archimedean.AtlasPort.LineAtlas.h0 (L : LineAtlas N) : ℕ :=
  Module.finrank ℂ L.holSections

end LineAtlasSections

section Bridge

variable {N : Type} [TopologicalSpace N] {T : FiniteHolAtlas.{0} N}

/-- The bridge `FiniteHolAtlas` + cocycle → `LineAtlas` (needs `M : Type`, compact, T2). -/
def LineCocycle.toLineAtlas [CompactSpace N] [T2Space N] (c : LineCocycle T) : LineAtlas N where
  ι := T.ι
  chart := T.chart
  cover := T.cover
  transition_analytic := transition_analyticOnNhd T
  coeff := c.coeff
  coeff_zero := c.coeff_zero
  coeff_analytic := c.coeff_analytic
  coeff_self := c.coeff_self
  coeff_comp := c.coeff_comp
  compact := inferInstance
  t2 := inferInstance

variable [CompactSpace N] [T2Space N] (c : LineCocycle T)

@[simp] theorem LineCocycle.toLineAtlas_ι : c.toLineAtlas.ι = T.ι := rfl

@[simp] theorem LineCocycle.toLineAtlas_chart : c.toLineAtlas.chart = T.chart := rfl

@[simp] theorem LineCocycle.toLineAtlas_coeff : c.toLineAtlas.coeff = c.coeff := rfl

theorem LineCocycle.holSections_toLineAtlas : c.toLineAtlas.holSections = c.sections := rfl

theorem LineCocycle.h0_toLineAtlas : c.toLineAtlas.h0 = c.h0 := rfl

/-- The canonical `LineAtlas` of a compact Hausdorff atlas, with `h⁰ = genus`. -/
theorem genus_eq_h0_toLineAtlas : genus T = (canonicalCocycle T).toLineAtlas.h0 := rfl

end Bridge

end ArithCoh.Theta
