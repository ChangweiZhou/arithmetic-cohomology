module

public import RequestProject.Theta.SpinRefine.DiscRefinement

/-!
# Restriction to a disc refinement does not change `h⁰`

For a disc refinement `R` of `S` and a line cocycle `c` on `S`, restriction of sections
`t ↦ (a ↦ t_{parent a}|_{target a})` is a linear isomorphism
`c.sections ≃ₗ (R.restrictCocycle c).sections` (`restrictSectionsEquiv`): injective since the
refined charts cover `M`, surjective by gluing (`extend`, well defined by the cocycle identity,
`extend_eq_of_mem`). Hence `restrictCocycle_h0 : (R.restrictCocycle c).h0 = c.h0`.
-/

@[expose] public noncomputable section

open Set Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} (R : DiscRefinement S)
  (c : LineCocycle S)

open scoped Classical

/-- Restriction of a chartwise function to the refined chart targets. -/
def restrictLin : (S.ι → ℂ → ℂ) →ₗ[ℂ] (R.ι → ℂ → ℂ) where
  toFun t a z := if z ∈ (R.chart a).target then t (R.parent a) z else 0
  map_add' t u := by ext a z; by_cases h : z ∈ (R.chart a).target <;> simp [h]
  map_smul' r t := by ext a z; by_cases h : z ∈ (R.chart a).target <;> simp [h]

theorem restrictLin_mem {t : S.ι → ℂ → ℂ} (ht : t ∈ c.sections) :
    R.restrictLin t ∈ (R.restrictCocycle c).sections := by
  refine ⟨fun a => ((ht.1 _).mono (R.chart_target_subset a)).congr fun z hz => if_pos hz,
    fun a z hz => if_neg hz, fun a b z hz => ?_⟩
  have hz' : z ∈ (transition R.chart a b).source := hz
  have hT : transition R.chart a b z ∈ (R.chart b).target := (R.chart b).map_source hz'.2
  change (if z ∈ (R.chart a).target then _ else _) = _ *
    (if transition R.chart a b z ∈ (R.chart b).target then _ else _)
  have hz1 : z ∈ (R.chart a).target := hz'.1
  rw [if_pos hz1, if_pos hT, R.restrictCocycle_coeff_of_mem c hz']
  exact ht.2.2 _ _ z (R.transition_source_subset a b hz')

variable {R c}

/-- The candidate value of the glued section at `z` in chart `i`, through the refined chart `a`. -/
def via (t' : R.ι → ℂ → ℂ) (i : S.ι) (a : R.ι) (z : ℂ) : ℂ :=
  c.coeff i (R.parent a) z * t' a (transition S.chart i (R.parent a) z)

theorem via_eq {t' : R.ι → ℂ → ℂ} (ht' : t' ∈ (R.restrictCocycle c).sections) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) {a b : R.ι} (ha : (S.chart i).symm z ∈ (R.chart a).source)
    (hb : (S.chart i).symm z ∈ (R.chart b).source) : via (c := c) t' i a z = via (c := c) t' i b z := by
  set w := transition S.chart i (R.parent a) z
  have hwa : w ∈ (R.chart a).target := ⟨ha.2, (S.chart _).map_source ha.1⟩
  have hsw : (R.chart a).symm w = (S.chart i).symm z := (S.chart _).left_inv ha.1
  have hw : w ∈ (transition R.chart a b).source :=
    ⟨hwa, by show (R.chart a).symm w ∈ (R.chart b).source; rw [hsw]; exact hb⟩
  have hTT : transition R.atlas.chart a b w = transition S.chart i (R.parent b) z := by
    change S.chart (R.parent b) ((R.chart a).symm w) = _; rw [hsw]; rfl
  have rel : t' a w = _ := ht'.2.2 a b w hw
  have key := c.coeff_comp i (R.parent a) (R.parent b) z ⟨hz, ha.1⟩ hb.1
  unfold via
  rw [rel, R.restrictCocycle_coeff_of_mem c hw, hTT, ← key]
  ring

theorem exists_chart (i : S.ι) (z : ℂ) : ∃ a, (S.chart i).symm z ∈ (R.chart a).source :=
  R.atlas.cover _

/-- The glued section. -/
def extend (t' : R.ι → ℂ → ℂ) : S.ι → ℂ → ℂ := fun i z =>
  if z ∈ (S.chart i).target then via (c := c) t' i (R.exists_chart i z).choose z else 0

theorem extend_eq_of_mem {t' : R.ι → ℂ → ℂ} (ht' : t' ∈ (R.restrictCocycle c).sections)
    {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) {a : R.ι}
    (ha : (S.chart i).symm z ∈ (R.chart a).source) : extend (c := c) t' i z = via (c := c) t' i a z := by
  unfold extend; rw [if_pos hz]; exact via_eq ht' hz (R.exists_chart i z).choose_spec ha

theorem extend_mem {t' : R.ι → ℂ → ℂ} (ht' : t' ∈ (R.restrictCocycle c).sections) :
    extend (c := c) t' ∈ c.sections := by
  refine ⟨fun i z hz => ?_, fun i z hz => if_neg hz, fun i j z hz => ?_⟩
  · obtain ⟨a, ha⟩ := R.exists_chart i z
    set V := (S.chart i).target ∩ (S.chart i).symm ⁻¹' (R.chart a).source
    have hV : IsOpen V := (S.chart i).symm.isOpen_inter_preimage (R.chart a).open_source
    have hVs : V ⊆ (transition S.chart i (R.parent a)).source := fun y hy => ⟨hy.1, hy.2.1⟩
    have hmaps : MapsTo (transition S.chart i (R.parent a)) V (R.chart a).target :=
      fun y hy => ⟨hy.2.2, (S.chart _).map_source hy.2.1⟩
    have hd : DifferentiableOn ℂ (via (c := c) t' i a) V :=
      ((c.coeff_analytic _ _).differentiableOn.mono hVs).mul ((ht'.1 a).comp
        ((transition_analyticOnNhd S _ _).differentiableOn.mono hVs) hmaps)
    have hd' : DifferentiableOn ℂ (extend (c := c) t' i) V :=
      hd.congr fun y hy => extend_eq_of_mem ht' hy.1 hy.2
    exact (hd' z ⟨hz, ha⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds ⟨hz, ha⟩)) |>.differentiableAt
      (hV.mem_nhds ⟨hz, ha⟩) |>.differentiableWithinAt
  · obtain ⟨a, ha⟩ := R.exists_chart i z
    have hTz : transition S.chart i j z ∈ (S.chart j).target := (S.chart j).map_source hz.2
    have hsT : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
      (S.chart j).left_inv hz.2
    have ha' : (S.chart j).symm (transition S.chart i j z) ∈ (R.chart a).source := by
      rw [hsT]; exact ha
    rw [extend_eq_of_mem ht' hz.1 ha, extend_eq_of_mem ht' hTz ha']
    have hTT : transition S.chart j (R.parent a) (transition S.chart i j z) =
        transition S.chart i (R.parent a) z := by
      change S.chart _ ((S.chart j).symm (transition S.chart i j z)) = _; rw [hsT]; rfl
    have key := c.coeff_comp i j (R.parent a) z hz ha.1
    unfold via
    rw [hTT, ← key]
    ring

theorem restrictLin_extend {t' : R.ι → ℂ → ℂ} (ht' : t' ∈ (R.restrictCocycle c).sections) :
    R.restrictLin (extend (c := c) t') = t' := by
  funext a z
  change (if z ∈ (R.chart a).target then _ else _) = _
  split_ifs with hz
  · have ha : (S.chart (R.parent a)).symm z ∈ (R.chart a).source := (R.chart a).map_target hz
    rw [extend_eq_of_mem ht' hz.2 ha]
    unfold via
    rw [c.coeff_self _ z hz.2, one_mul]
    congr 1
    exact (S.chart _).right_inv hz.2
  · exact (ht'.2.1 a z hz).symm

theorem eq_zero_of_restrictLin {t : S.ι → ℂ → ℂ} (ht : t ∈ c.sections)
    (h0 : R.restrictLin t = 0) : t = 0 := by
  funext i z
  by_cases hz : z ∈ (S.chart i).target
  · obtain ⟨a, ha⟩ := R.exists_chart i z
    have hza : z ∈ (transition S.chart i (R.parent a)).source := ⟨hz, ha.1⟩
    have hw : transition S.chart i (R.parent a) z ∈ (R.chart a).target :=
      ⟨ha.2, (S.chart _).map_source ha.1⟩
    have h1 := congrFun (congrFun h0 a) (transition S.chart i (R.parent a) z)
    change (if _ ∈ (R.chart a).target then _ else _) = 0 at h1
    rw [if_pos hw] at h1
    rw [ht.2.2 i _ z hza, h1, mul_zero]; rfl
  · exact ht.2.1 i z hz

variable (R c)

/-- **Restriction of sections is an isomorphism.** -/
def restrictSectionsEquiv : c.sections ≃ₗ[ℂ] (R.restrictCocycle c).sections :=
  LinearEquiv.ofBijective (R.restrictLin.restrict fun _ ht => R.restrictLin_mem c ht)
    ⟨fun t u htu => by
      have h := congrArg Subtype.val htu
      have hsub : R.restrictLin (t.1 - u.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr h
      exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_restrictLin (sub_mem t.2 u.2) hsub)),
     fun t' => ⟨⟨extend (c := c) t'.1, extend_mem t'.2⟩, Subtype.ext (restrictLin_extend t'.2)⟩⟩

/-- **`h⁰` is unchanged by restriction to a disc refinement.** -/
theorem restrictCocycle_h0 : (R.restrictCocycle c).h0 = c.h0 :=
  (LinearEquiv.finrank_eq (R.restrictSectionsEquiv c)).symm

end ArithCoh.Theta.SpinRefine.DiscRefinement
