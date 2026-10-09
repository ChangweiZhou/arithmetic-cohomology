import RequestProject.Parshin.IterationTwentySix.EpsilonCone

/-! Positive-length superadditivity extends to contracted zero-length edges
by an explicit positive approximating sequence and continuity on the cone. -/
set_option autoImplicit false
noncomputable section
open Filter
namespace ArithCoh.Parshin.IterationTwentySix
variable {E : Type*} [Fintype E] [DecidableEq E]

def positiveApproximation (x : E → ℝ) (n : ℕ) : E → ℝ :=
  fun e => x e + 1 / ((n:ℝ)+1)

theorem positiveApproximation_pos {x : E → ℝ} (hx : x ∈ nonnegativeCone) (n : ℕ) (e : E) :
    0 < positiveApproximation x n e := by
  unfold positiveApproximation
  have hp : 0 < 1 / ((n:ℝ)+1) := by positivity
  exact add_pos_of_nonneg_of_pos (hx e) hp

theorem positiveApproximation_tendsto (x : E → ℝ) :
    Tendsto (positiveApproximation x) atTop (nhds x) := by
  apply tendsto_pi_nhds.mpr
  intro e
  have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (nhds (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [positiveApproximation] using tendsto_const_nhds.add h

theorem superadditive_closed_cone (F : (E → ℝ) → ℝ)
    (hcont : ContinuousOn F nonnegativeCone)
    (hs : ∀ a b, (∀ e, 0<a e) → (∀ e, 0<b e) → F a+F b ≤ F (a+b))
    {a b : E → ℝ} (ha : a ∈ nonnegativeCone) (hb : b ∈ nonnegativeCone) :
    F a+F b ≤ F (a+b) := by
  have hap : Tendsto (positiveApproximation a) atTop (nhdsWithin a nonnegativeCone) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨positiveApproximation_tendsto a, Eventually.of_forall
      (fun n e => (positiveApproximation_pos ha n e).le)⟩
  have hbp : Tendsto (positiveApproximation b) atTop (nhdsWithin b nonnegativeCone) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨positiveApproximation_tendsto b, Eventually.of_forall
      (fun n e => (positiveApproximation_pos hb n e).le)⟩
  have hab : a+b ∈ nonnegativeCone := fun e => add_nonneg (ha e) (hb e)
  have hsum : Tendsto (fun n => positiveApproximation a n+positiveApproximation b n)
      atTop (nhdsWithin (a+b) nonnegativeCone) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(positiveApproximation_tendsto a).add (positiveApproximation_tendsto b),
      Eventually.of_forall (fun n e => (add_pos (positiveApproximation_pos ha n e)
        (positiveApproximation_pos hb n e)).le)⟩
  exact le_of_tendsto_of_tendsto' (((hcont a ha).tendsto.comp hap).add ((hcont b hb).tendsto.comp hbp))
    ((hcont (a+b) hab).tendsto.comp hsum)
    (fun n => hs _ _ (positiveApproximation_pos ha n) (positiveApproximation_pos hb n))

/-- A complete transport of positive-length superadditivity through actual
zero-edge limits, homogeneity and the single-edge contraction values. -/
theorem genus_three_bound_from_positive_lengths (F : (E → ℝ) → ℝ)
    (bridge : E → Prop) [DecidablePred bridge]
    (hcont : ContinuousOn F nonnegativeCone)
    (hs : ∀ a b, (∀ e, 0<a e) → (∀ e, 0<b e) → F a+F b ≤ F (a+b))
    (hh : ∀ t x, 0 ≤ t → x ∈ nonnegativeCone → F (t • x)=t*F x)
    (hAxis : ∀ e, F (edgeVector e 1)=if bridge e then (5/3:ℝ) else 2/9)
    {l : E → ℝ} (hl : l ∈ nonnegativeCone) : genusThreeBaseline bridge l ≤ F l := by
  have hz := hh 0 0 (by norm_num) (by intro e; simp)
  simp only [zero_smul,zero_mul] at hz
  exact genus_three_edge_bound F bridge hz
    (fun a b ha hb => superadditive_closed_cone F hcont hs ha hb) hh hAxis hl

end ArithCoh.Parshin.IterationTwentySix
