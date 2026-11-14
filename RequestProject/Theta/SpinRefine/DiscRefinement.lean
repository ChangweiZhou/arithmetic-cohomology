module

public import RequestProject.Theta.Core.Statements

/-!
# Finite refinement of a holomorphic atlas by disc charts

For a finite holomorphic atlas `S` on a compact space, `DiscRefinement S` is a finite atlas whose
charts are old charts `S.chart (parent a)` cut down to discs `ball (center a) (radius a)` inside
their targets (`chart_target`: the new chart targets are exactly these discs, hence simply
connected). Existence: `exists_discRefinement` (compactness of `M`, finite subcover of the
chart-preimages of discs). A line cocycle and a spin witness restrict to the refinement
(`restrictCocycle`, `IsSpinWitness.restrict`); the coordinates are unchanged, so transitions are
literally the old ones (`transition_apply`).

Only the shared layer is used (`Theta/Core/Statements` and its imports).
-/

@[expose] public noncomputable section

open Set Metric Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Theta.SpinRefine

variable {M : Type} [TopologicalSpace M]

/-- A spin isomorphism `h` for the line cocycle `c` (the witness inside `SpinData S c`). -/
def IsSpinWitness (S : FiniteHolAtlas M) (c : LineCocycle S) (h : S.ι → ℂ → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (h i) (S.chart i).target ∧ ∀ z ∈ (S.chart i).target, h i z ≠ 0) ∧
    ∀ i j z, z ∈ (transition S.chart i j).source →
      h i z * c.coeff i j z ^ 2 = (canonicalCocycle S).coeff i j z * h j (transition S.chart i j z)

theorem spinData_iff (S : FiniteHolAtlas M) (c : LineCocycle S) :
    SpinData S c ↔ ∃ h, IsSpinWitness S c h := Iff.rfl

/-- A finite refinement of `S` by disc charts. -/
structure DiscRefinement (S : FiniteHolAtlas M) where
  ι : Type
  fintype : Fintype ι
  parent : ι → S.ι
  center : ι → ℂ
  radius : ι → ℝ
  ball_subset : ∀ a, ball (center a) (radius a) ⊆ (S.chart (parent a)).target
  cover : ∀ p : M, ∃ a, p ∈ (S.chart (parent a)).source ∧
    S.chart (parent a) p ∈ ball (center a) (radius a)

/-- **Finite disc refinements exist** on a compact space. -/
theorem exists_discRefinement [CompactSpace M] (S : FiniteHolAtlas M) :
    Nonempty (DiscRefinement S) := by
  have hr : ∀ x : M, ∃ r > 0, ball (S.chart (S.cover x).choose x) r ⊆
      (S.chart (S.cover x).choose).target := fun x =>
    Metric.isOpen_iff.mp (S.chart _).open_target _ ((S.chart _).map_source (S.cover x).choose_spec)
  choose r hr0 hrb using hr
  let U : M → Set M := fun x => (S.chart (S.cover x).choose).source ∩
    S.chart (S.cover x).choose ⁻¹' ball (S.chart (S.cover x).choose x) (r x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (S.chart _).isOpen_inter_preimage isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, (S.cover x).choose_spec, mem_ball_self (hr0 x)⟩)
  refine ⟨⟨t, inferInstance, fun x => (S.cover x.1).choose,
    fun x => S.chart (S.cover x.1).choose x.1, fun x => r x.1, fun x => hrb x.1, fun p => ?_⟩⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (ht (mem_univ p))
  exact ⟨⟨x, hx⟩, hpx.1, hpx.2⟩

namespace DiscRefinement

variable {S : FiniteHolAtlas M} (R : DiscRefinement S)

/-- The disc chart: `S.chart (parent a)` restricted to the preimage of the disc. -/
def chart (a : R.ι) : OpenPartialHomeomorph M ℂ :=
  (S.chart (R.parent a)).trans (OpenPartialHomeomorph.ofSet (ball (R.center a) (R.radius a))
    isOpen_ball)

theorem chart_apply (a : R.ι) (x : M) : R.chart a x = S.chart (R.parent a) x := rfl

theorem chart_symm_apply (a : R.ι) (z : ℂ) :
    (R.chart a).symm z = (S.chart (R.parent a)).symm z := rfl

theorem mem_chart_target {a : R.ι} {z : ℂ} :
    z ∈ (R.chart a).target ↔ z ∈ ball (R.center a) (R.radius a) ∧
      z ∈ (S.chart (R.parent a)).target := Iff.rfl

/-- **The chart targets are discs.** -/
theorem chart_target (a : R.ι) : (R.chart a).target = ball (R.center a) (R.radius a) :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, R.ball_subset a h⟩⟩

theorem chart_target_subset (a : R.ι) :
    (R.chart a).target ⊆ (S.chart (R.parent a)).target := fun _ h => h.2

/-- Transitions of the refinement are the old transitions (same coordinates). -/
theorem transition_apply (a b : R.ι) :
    ⇑(transition R.chart a b) = ⇑(transition S.chart (R.parent a) (R.parent b)) := rfl

theorem transition_source_subset (a b : R.ι) :
    (transition R.chart a b).source ⊆ (transition S.chart (R.parent a) (R.parent b)).source :=
  fun _ hz => ⟨hz.1.2, hz.2.1⟩

theorem ofSet_mem_complexGroupoid {s : Set ℂ} (hs : IsOpen s) :
    OpenPartialHomeomorph.ofSet s hs ∈ complexGroupoid :=
  StructureGroupoid.le_iff.mp ((closedUnderRestriction_iff_id_le _).mp inferInstance) _
    (idRestrGroupoid_mem hs)

theorem transition_mem (a b : R.ι) : transition R.chart a b ∈ complexGroupoid := by
  have he : transition R.chart a b =
      (OpenPartialHomeomorph.ofSet (ball (R.center a) (R.radius a)) isOpen_ball).trans
      ((transition S.chart (R.parent a) (R.parent b)).trans
        (OpenPartialHomeomorph.ofSet (ball (R.center b) (R.radius b)) isOpen_ball)) := by
    simp only [transition, chart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.trans_assoc]
  rw [he]
  exact complexGroupoid.trans (ofSet_mem_complexGroupoid _)
    (complexGroupoid.trans (S.holo _ _) (ofSet_mem_complexGroupoid _))

/-- The refined finite holomorphic atlas. -/
def atlas : FiniteHolAtlas M where
  ι := R.ι
  fintype := R.fintype
  chart := R.chart
  cover p := (R.cover p).imp fun _ h => h
  holo := R.transition_mem

/-! ### Restricting a line cocycle and a spin witness -/

open scoped Classical in
/-- The restriction of `c` to the refinement. -/
def restrictCocycle (c : LineCocycle S) : LineCocycle R.atlas where
  coeff a b z :=
    if z ∈ (transition R.chart a b).source then c.coeff (R.parent a) (R.parent b) z else 0
  coeff_zero a b z hz := if_neg hz
  coeff_analytic a b := by
    refine ((c.coeff_analytic _ _).mono (R.transition_source_subset a b)).congr
      (transition R.chart a b).open_source fun z hz => ?_
    exact (if_pos hz).symm
  coeff_self a z hz := by
    have hz' : z ∈ (transition R.chart a a).source := ⟨hz, (R.chart a).map_target hz⟩
    rw [if_pos hz']
    exact c.coeff_self _ z hz.2
  coeff_comp a b k z hab hk := by
    have hab' : z ∈ (transition R.chart a b).source := hab
    have hbk : transition R.chart a b z ∈ (transition R.chart b k).source := by
      have hb2 : (R.chart a).symm z ∈ (R.chart b).source := hab'.2
      refine ⟨(R.chart b).map_source hb2, ?_⟩
      change (R.chart b).symm ((R.chart b) ((R.chart a).symm z)) ∈ (R.chart k).source
      rw [(R.chart b).left_inv hb2]
      exact hk
    have hak : z ∈ (transition R.chart a k).source := ⟨hab.1, hk⟩
    change (if z ∈ (transition R.chart a b).source then _ else _) *
      (if transition R.chart a b z ∈ (transition R.chart b k).source then _ else _) =
      (if z ∈ (transition R.chart a k).source then _ else _)
    rw [if_pos hab', if_pos hbk, if_pos hak]
    exact c.coeff_comp _ _ _ z (R.transition_source_subset a b hab') hk.1

theorem restrictCocycle_coeff_of_mem (c : LineCocycle S) {a b : R.ι} {z : ℂ}
    (hz : z ∈ (transition R.chart a b).source) :
    (R.restrictCocycle c).coeff a b z = c.coeff (R.parent a) (R.parent b) z := if_pos hz

/-- A chartwise function restricted to the refinement. -/
def restrictFun (h : S.ι → ℂ → ℂ) : R.ι → ℂ → ℂ := fun a => h (R.parent a)

theorem IsSpinWitness.restrict {c : LineCocycle S} {h : S.ι → ℂ → ℂ} (hw : IsSpinWitness S c h) :
    IsSpinWitness R.atlas (R.restrictCocycle c) (R.restrictFun h) := by
  refine ⟨fun a => ⟨(hw.1 (R.parent a)).1.mono (R.chart_target_subset a),
    fun z hz => (hw.1 (R.parent a)).2 z (R.chart_target_subset a hz)⟩, fun a b z hz => ?_⟩
  have hz' : z ∈ (transition R.chart a b).source := hz
  have hS := R.transition_source_subset a b hz'
  change h (R.parent a) z * (R.restrictCocycle c).coeff a b z ^ 2 =
    (canonicalCocycle R.atlas).coeff a b z * h (R.parent b) (transition R.chart a b z)
  rw [R.restrictCocycle_coeff_of_mem c hz', canonicalCocycle_coeff_of_mem R.atlas hz,
    hw.2 _ _ z hS, canonicalCocycle_coeff_of_mem S hS]
  rfl

end DiscRefinement

end ArithCoh.Theta.SpinRefine
