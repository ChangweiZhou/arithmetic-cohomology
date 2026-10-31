module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaSlitGreenN

/-!
# Boundary integrals of functions cut along a horizontal line

For `pw c Φ₁ Φ₂` (`Φ₁` below `im = c`, `Φ₂` above), given continuity of `Φ₁` on the lower edges
(`BdryLo`) and of `Φ₂` on the upper edges (`BdryUp`):

* `rectBdry_pw_add`: additivity;
* `rectBdry_pw_prims`: if `P₁`, `P₂` are primitives of `Φ₁`, `Φ₂` along the lower, resp. upper
  edges, `rectBdry (pw c Φ₁ Φ₂) = (P₁ − P₂)(x₁ + ci) − (P₁ − P₂)(x₀ + ci)`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-- The lower edges (bottom edge and the lower halves of the vertical edges) lie in `K`. -/
def BdryLo (K : Set ℂ) (x₀ x₁ y₀ c : ℝ) : Prop :=
  (∀ x ∈ [[x₀, x₁]], (x : ℂ) + y₀ * I ∈ K) ∧
    ∀ y ∈ [[y₀, c]], (x₀ : ℂ) + y * I ∈ K ∧ (x₁ : ℂ) + y * I ∈ K

/-- The upper edges lie in `K`. -/
def BdryUp (K : Set ℂ) (x₀ x₁ c y₁ : ℝ) : Prop :=
  (∀ x ∈ [[x₀, x₁]], (x : ℂ) + y₁ * I ∈ K) ∧
    ∀ y ∈ [[c, y₁]], (x₀ : ℂ) + y * I ∈ K ∧ (x₁ : ℂ) + y * I ∈ K

section PW

variable {x₀ x₁ y₀ c y₁ : ℝ} (h0 : y₀ ≤ c) (h1 : c < y₁)

include h0 h1 in
theorem vert_pw_split {Φ₁ Φ₂ : ℂ → ℂ} {K₁ K₂ : Set ℂ} (x : ℝ) (hc1 : ContinuousOn Φ₁ K₁)
    (hc2 : ContinuousOn Φ₂ K₂) (hK1 : ∀ y ∈ [[y₀, c]], (x : ℂ) + y * I ∈ K₁)
    (hK2 : ∀ y ∈ [[c, y₁]], (x : ℂ) + y * I ∈ K₂) :
    IntervalIntegrable (fun y : ℝ => pw c Φ₁ Φ₂ (x + y * I)) volume y₀ y₁ ∧
    (∫ y : ℝ in y₀..y₁, pw c Φ₁ Φ₂ (x + y * I)) =
      (∫ y : ℝ in y₀..c, Φ₁ (x + y * I)) + ∫ y : ℝ in c..y₁, Φ₂ (x + y * I) := by
  have i1 : IntervalIntegrable (fun y : ℝ => pw c Φ₁ Φ₂ (x + y * I)) volume y₀ c :=
    (continuousOn_vert hc1 hK1).intervalIntegrable.congr (fun y hy => by
      rw [uIoc_of_le h0] at hy
      simp only [pw, im_add_mul_I, if_pos hy.2])
  have i2 : IntervalIntegrable (fun y : ℝ => pw c Φ₁ Φ₂ (x + y * I)) volume c y₁ :=
    (continuousOn_vert hc2 hK2).intervalIntegrable.congr (fun y hy => by
      rw [uIoc_of_le h1.le] at hy
      simp only [pw, im_add_mul_I, if_neg (not_le.mpr hy.1)])
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2]
  congr 1
  · refine integral_congr fun y hy => ?_
    rw [uIcc_of_le h0] at hy
    simp only [pw, im_add_mul_I, if_pos hy.2]
  · refine integral_congr_ae (ae_of_all _ fun y hy => ?_)
    rw [uIoc_of_le h1.le] at hy
    simp only [pw, im_add_mul_I, if_neg (not_le.mpr hy.1)]

include h0 h1 in
theorem rectBdry_pw_eq {Φ₁ Φ₂ : ℂ → ℂ} {K₁ K₂ : Set ℂ} (hc1 : ContinuousOn Φ₁ K₁)
    (hc2 : ContinuousOn Φ₂ K₂) (hK1 : BdryLo K₁ x₀ x₁ y₀ c) (hK2 : BdryUp K₂ x₀ x₁ c y₁) :
    rectBdry (pw c Φ₁ Φ₂) x₀ x₁ y₀ y₁ =
      (∫ x : ℝ in x₀..x₁, Φ₁ (x + y₀ * I)) - (∫ x : ℝ in x₀..x₁, Φ₂ (x + y₁ * I)) +
        I * ((∫ y : ℝ in y₀..c, Φ₁ (x₁ + y * I)) + ∫ y : ℝ in c..y₁, Φ₂ (x₁ + y * I)) -
        I * ((∫ y : ℝ in y₀..c, Φ₁ (x₀ + y * I)) + ∫ y : ℝ in c..y₁, Φ₂ (x₀ + y * I)) := by
  unfold rectBdry
  rw [(vert_pw_split h0 h1 x₁ hc1 hc2 (fun y hy => (hK1.2 y hy).2) (fun y hy => (hK2.2 y hy).2)).2,
    (vert_pw_split h0 h1 x₀ hc1 hc2 (fun y hy => (hK1.2 y hy).1) (fun y hy => (hK2.2 y hy).1)).2]
  congr 3
  · exact integral_congr fun x _ => by simp only [pw, im_add_mul_I, if_pos h0]
  · exact integral_congr fun x _ => by simp only [pw, im_add_mul_I, if_neg (not_le.mpr h1)]

include h0 h1 in
/-- **Additivity** of boundary integrals of cut functions. -/
theorem rectBdry_pw_add {A B C D : ℂ → ℂ} {K₁ K₂ : Set ℂ} (hA : ContinuousOn A K₁)
    (hB : ContinuousOn B K₁) (hC : ContinuousOn C K₂) (hD : ContinuousOn D K₂)
    (hK1 : BdryLo K₁ x₀ x₁ y₀ c) (hK2 : BdryUp K₂ x₀ x₁ c y₁) :
    rectBdry (pw c (fun z => A z + B z) (fun z => C z + D z)) x₀ x₁ y₀ y₁ =
      rectBdry (pw c A C) x₀ x₁ y₀ y₁ + rectBdry (pw c B D) x₀ x₁ y₀ y₁ := by
  rw [rectBdry_pw_eq (Φ₁ := fun z => A z + B z) (Φ₂ := fun z => C z + D z) h0 h1 (hA.add hB)
    (hC.add hD) hK1 hK2, rectBdry_pw_eq h0 h1 hA hC hK1 hK2,
    rectBdry_pw_eq h0 h1 hB hD hK1 hK2]
  have hor : ∀ {Φ : ℂ → ℂ} {K : Set ℂ} (y : ℝ), ContinuousOn Φ K →
      (∀ x ∈ [[x₀, x₁]], (x : ℂ) + y * I ∈ K) →
      IntervalIntegrable (fun x : ℝ => Φ (x + y * I)) volume x₀ x₁ :=
    fun y hΦ hK => (continuousOn_horiz hΦ hK).intervalIntegrable
  have ver : ∀ {Φ : ℂ → ℂ} {K : Set ℂ} (x a b : ℝ), ContinuousOn Φ K →
      (∀ y ∈ [[a, b]], (x : ℂ) + y * I ∈ K) →
      IntervalIntegrable (fun y : ℝ => Φ (x + y * I)) volume a b :=
    fun x a b hΦ hK => (continuousOn_vert hΦ hK).intervalIntegrable
  rw [integral_add (hor y₀ hA hK1.1) (hor y₀ hB hK1.1), integral_add (hor y₁ hC hK2.1) (hor y₁ hD hK2.1),
    integral_add (ver x₁ y₀ c hA fun y hy => (hK1.2 y hy).2) (ver x₁ y₀ c hB fun y hy => (hK1.2 y hy).2),
    integral_add (ver x₁ c y₁ hC fun y hy => (hK2.2 y hy).2) (ver x₁ c y₁ hD fun y hy => (hK2.2 y hy).2),
    integral_add (ver x₀ y₀ c hA fun y hy => (hK1.2 y hy).1) (ver x₀ y₀ c hB fun y hy => (hK1.2 y hy).1),
    integral_add (ver x₀ c y₁ hC fun y hy => (hK2.2 y hy).1) (ver x₀ c y₁ hD fun y hy => (hK2.2 y hy).1)]
  ring

theorem rectBdry_pw_const_mul (A C : ℂ → ℂ) (k : ℂ) :
    rectBdry (pw c (fun z => k * A z) (fun z => k * C z)) x₀ x₁ y₀ y₁ =
      k * rectBdry (pw c A C) x₀ x₁ y₀ y₁ := by
  rw [← rectBdry_const_mul]
  congr 1
  funext z
  unfold pw
  split_ifs <;> rfl

include h0 h1 in
/-- **FTC for cut functions**: with primitives `P₁` along the lower edges and `P₂` along the upper
edges, `rectBdry (pw c Φ₁ Φ₂) = (P₁ − P₂)(x₁ + ci) − (P₁ − P₂)(x₀ + ci)`. -/
theorem rectBdry_pw_prims {Φ₁ Φ₂ P₁ P₂ : ℂ → ℂ} {K₁ K₂ : Set ℂ} (hc1 : ContinuousOn Φ₁ K₁)
    (hc2 : ContinuousOn Φ₂ K₂) (hK1 : BdryLo K₁ x₀ x₁ y₀ c) (hK2 : BdryUp K₂ x₀ x₁ c y₁)
    (hP1 : ∀ W ∈ K₁, HasDerivAt P₁ (Φ₁ W) W) (hP2 : ∀ W ∈ K₂, HasDerivAt P₂ (Φ₂ W) W) :
    rectBdry (pw c Φ₁ Φ₂) x₀ x₁ y₀ y₁ =
      (P₁ (x₁ + c * I) - P₂ (x₁ + c * I)) - (P₁ (x₀ + c * I) - P₂ (x₀ + c * I)) := by
  rw [rectBdry_pw_eq h0 h1 hc1 hc2 hK1 hK2]
  have b := horiz_ftc (G := P₁) (Φ := Φ₁) (a := x₀) (b := x₁) (y := y₀)
    (fun x hx => hP1 _ (hK1.1 x hx)) (continuousOn_horiz hc1 hK1.1)
  have t := horiz_ftc (G := P₂) (Φ := Φ₂) (a := x₀) (b := x₁) (y := y₁)
    (fun x hx => hP2 _ (hK2.1 x hx)) (continuousOn_horiz hc2 hK2.1)
  have r1 := vert_ftc (G := P₁) (Φ := Φ₁) (a := y₀) (b := c) (x := x₁)
    (fun y hy => hP1 _ (hK1.2 y hy).2) (continuousOn_vert hc1 fun y hy => (hK1.2 y hy).2)
  have r2 := vert_ftc (G := P₂) (Φ := Φ₂) (a := c) (b := y₁) (x := x₁)
    (fun y hy => hP2 _ (hK2.2 y hy).2) (continuousOn_vert hc2 fun y hy => (hK2.2 y hy).2)
  have l1 := vert_ftc (G := P₁) (Φ := Φ₁) (a := y₀) (b := c) (x := x₀)
    (fun y hy => hP1 _ (hK1.2 y hy).1) (continuousOn_vert hc1 fun y hy => (hK1.2 y hy).1)
  have l2 := vert_ftc (G := P₂) (Φ := Φ₂) (a := c) (b := y₁) (x := x₀)
    (fun y hy => hP2 _ (hK2.2 y hy).1) (continuousOn_vert hc2 fun y hy => (hK2.2 y hy).1)
  rw [b, t, mul_add, mul_add, r1, r2, l1, l2]
  ring

end PW

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
