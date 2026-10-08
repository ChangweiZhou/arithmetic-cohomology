module

public import RequestProject.Archimedean.ChartCauchySquareBoundary
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Four-rectangle decomposition of a square annulus

Boundary integrals cancel on the shared edges. Area integrals are genuine
iterated interval integrals, identified with product set integrals by Fubini.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set
open scoped Topology

namespace ArithCoh.Archimedean

/-- Counterclockwise integral along the boundary of a rectangle. -/
def rectBoundaryIntegral (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) -
    (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) -
    I * (∫ y : ℝ in c..d, f (a + y * I))

@[simp] theorem rectBoundaryIntegral_square (r : ℝ) (f : ℂ → ℂ) :
    rectBoundaryIntegral (-r) r (-r) r f = squareBoundaryIntegral r f := rfl

/-- Joining rectangles side by side cancels their common vertical edge. -/
theorem rectBoundaryIntegral_add_horizontal (a b c d e : ℝ) (f : ℂ → ℂ)
    (h₁ : IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b)
    (h₂ : IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume b c)
    (h₃ : IntervalIntegrable (fun x : ℝ => f (x + e * I)) volume a b)
    (h₄ : IntervalIntegrable (fun x : ℝ => f (x + e * I)) volume b c) :
    rectBoundaryIntegral a b d e f + rectBoundaryIntegral b c d e f =
      rectBoundaryIntegral a c d e f := by
  unfold rectBoundaryIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄]
  ring

/-- Joining rectangles vertically cancels their common horizontal edge. -/
theorem rectBoundaryIntegral_add_vertical (a b c d e : ℝ) (f : ℂ → ℂ)
    (h₁ : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d)
    (h₂ : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume d e)
    (h₃ : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d)
    (h₄ : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume d e) :
    rectBoundaryIntegral a b c d f + rectBoundaryIntegral a b d e f =
      rectBoundaryIntegral a b c e f := by
  unfold rectBoundaryIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄]
  ring

/-- A continuous function on the punctured plane is integrable on a horizontal
line segment whose height is nonzero. -/
theorem intervalIntegrable_horizontal_of_continuousOn_punctured
    {f : ℂ → ℂ} (hf : ContinuousOn f ({0}ᶜ : Set ℂ))
    {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b := by
  have hline : Continuous (fun x : ℝ => f (x + c * I)) :=
    hf.comp_continuous (by fun_prop) (by
      intro x
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      exact hc (by simpa using congrArg Complex.im h))
  exact hline.intervalIntegrable a b

/-- A continuous function on the punctured plane is integrable on a vertical
line segment whose real coordinate is nonzero. -/
theorem intervalIntegrable_vertical_of_continuousOn_punctured
    {f : ℂ → ℂ} (hf : ContinuousOn f ({0}ᶜ : Set ℂ))
    {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => f (c + y * I)) volume a b := by
  have hline : Continuous (fun y : ℝ => f (c + y * I)) :=
    hf.comp_continuous (by fun_prop) (by
      intro y
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      exact hc (by simpa using congrArg Complex.re h))
  exact hline.intervalIntegrable a b

/-- The four surrounding rectangles have boundary equal to the outer square
minus the inner square. The identity is valid for any two nonzero radii. -/
theorem squareAnnulus_boundary_assembly {r R : ℝ} {f : ℂ → ℂ}
    (hr : r ≠ 0) (hR : R ≠ 0)
    (hf : ContinuousOn f ({0}ᶜ : Set ℂ)) :
    rectBoundaryIntegral (-R) (-r) (-R) R f +
      rectBoundaryIntegral r R (-R) R f +
      rectBoundaryIntegral (-r) r (-R) (-r) f +
      rectBoundaryIntegral (-r) r r R f =
        squareBoundaryIntegral R f - squareBoundaryIntegral r f := by
  have hh {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :=
    intervalIntegrable_horizontal_of_continuousOn_punctured hf hc a b
  have hv {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :=
    intervalIntegrable_vertical_of_continuousOn_punctured hf hc a b
  have h₁ := rectBoundaryIntegral_add_horizontal (-R) (-r) R (-R) R f
    (hh (neg_ne_zero.mpr hR) _ _) (hh (neg_ne_zero.mpr hR) _ _)
    (hh hR _ _) (hh hR _ _)
  have h₂ := rectBoundaryIntegral_add_horizontal (-r) r R (-R) R f
    (hh (neg_ne_zero.mpr hR) _ _) (hh (neg_ne_zero.mpr hR) _ _)
    (hh hR _ _) (hh hR _ _)
  have h₃ := rectBoundaryIntegral_add_vertical (-r) r (-R) (-r) R f
    (hv hr _ _) (hv hr _ _)
    (hv (neg_ne_zero.mpr hr) _ _) (hv (neg_ne_zero.mpr hr) _ _)
  have h₄ := rectBoundaryIntegral_add_vertical (-r) r (-r) r R f
    (hv hr _ _) (hv hr _ _)
    (hv (neg_ne_zero.mpr hr) _ _) (hv (neg_ne_zero.mpr hr) _ _)
  change _ = rectBoundaryIntegral (-R) R (-R) R f -
    rectBoundaryIntegral (-r) r (-r) r f
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  ring

/-- Area integral, with horizontal coordinate integrated last. -/
def rectAreaIntegral (a b c d : ℝ) (g : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x : ℝ in a..b, ∫ y : ℝ in c..d, g (x, y)

/-- A fixed complex multiplier can be pulled outside both area integrals. -/
theorem rectAreaIntegral_const_mul (a b c d : ℝ) (g : ℝ × ℝ → ℂ) (k : ℂ) :
    rectAreaIntegral a b c d (fun p => k * g p) = k * rectAreaIntegral a b c d g := by
  simp only [rectAreaIntegral, intervalIntegral.integral_const_mul]

/-- Integrability on the half-open product rectangle used for area integration. -/
def RectAreaIntegrable (a b c d : ℝ) (g : ℝ × ℝ → ℂ) : Prop :=
  IntegrableOn g (Ioc a b ×ˢ Ioc c d) (volume.prod volume)

/-- Restricting an integrable rectangle to a smaller rectangle. -/
theorem RectAreaIntegrable.mono {a b c d a' b' c' d' : ℝ} {g : ℝ × ℝ → ℂ}
    (hg : RectAreaIntegrable a b c d g)
    (ha : a ≤ a') (hb : b' ≤ b) (hc : c ≤ c') (hd : d' ≤ d) :
    RectAreaIntegrable a' b' c' d' g :=
  hg.mono_set (prod_mono (Ioc_subset_Ioc ha hb) (Ioc_subset_Ioc hc hd))

/-- Fubini identifies the iterated interval integral with the product set integral. -/
theorem rectAreaIntegral_eq_setIntegral {a b c d : ℝ} {g : ℝ × ℝ → ℂ}
    (hab : a ≤ b) (hcd : c ≤ d) (hg : RectAreaIntegrable a b c d g) :
    rectAreaIntegral a b c d g =
      ∫ p in Ioc a b ×ˢ Ioc c d, g p ∂(volume.prod volume) := by
  unfold rectAreaIntegral
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact (setIntegral_prod g hg).symm

/-- Additivity of area integrals for a horizontal subdivision. -/
theorem rectAreaIntegral_add_horizontal {a b c d e : ℝ} {g : ℝ × ℝ → ℂ}
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e)
    (hg : RectAreaIntegrable a c d e g) :
    rectAreaIntegral a b d e g + rectAreaIntegral b c d e g =
      rectAreaIntegral a c d e g := by
  have hleft := hg.mono le_rfl hbc le_rfl le_rfl
  have hright := hg.mono hab le_rfl le_rfl le_rfl
  rw [rectAreaIntegral_eq_setIntegral hab hde hleft,
    rectAreaIntegral_eq_setIntegral hbc hde hright,
    rectAreaIntegral_eq_setIntegral (hab.trans hbc) hde hg]
  rw [← setIntegral_union ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _)
    (measurableSet_Ioc.prod measurableSet_Ioc) hleft hright,
    ← union_prod, Ioc_union_Ioc_eq_Ioc hab hbc]

/-- Additivity of area integrals for a vertical subdivision. -/
theorem rectAreaIntegral_add_vertical {a b c d e : ℝ} {g : ℝ × ℝ → ℂ}
    (hab : a ≤ b) (hcd : c ≤ d) (hde : d ≤ e)
    (hg : RectAreaIntegrable a b c e g) :
    rectAreaIntegral a b c d g + rectAreaIntegral a b d e g =
      rectAreaIntegral a b c e g := by
  have hbottom := hg.mono le_rfl le_rfl le_rfl hde
  have htop := hg.mono le_rfl le_rfl hcd le_rfl
  rw [rectAreaIntegral_eq_setIntegral hab hcd hbottom,
    rectAreaIntegral_eq_setIntegral hab hde htop,
    rectAreaIntegral_eq_setIntegral hab (hcd.trans hde) hg]
  rw [← setIntegral_union ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_right _ _)
    (measurableSet_Ioc.prod measurableSet_Ioc) hbottom htop,
    ← prod_union, Ioc_union_Ioc_eq_Ioc hcd hde]

/-- Four-rectangle area decomposition of a square annulus. Only integrability
on the outer square is needed; no pointwise slice integrability is assumed. -/
theorem squareAnnulus_area_assembly {r R : ℝ} {g : ℝ × ℝ → ℂ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hg : RectAreaIntegrable (-R) R (-R) R g) :
    rectAreaIntegral (-R) (-r) (-R) R g +
      rectAreaIntegral r R (-R) R g +
      rectAreaIntegral (-r) r (-R) (-r) g +
      rectAreaIntegral (-r) r r R g =
        rectAreaIntegral (-R) R (-R) R g - rectAreaIntegral (-r) r (-r) r g := by
  have hR : 0 ≤ R := hr.trans hrR
  have h₁ := rectAreaIntegral_add_horizontal (neg_le_neg hrR)
    (show -r ≤ R by linarith) (neg_le_self hR) hg
  have h₂ := rectAreaIntegral_add_horizontal (neg_le_self hr) hrR (neg_le_self hR)
    (hg.mono (neg_le_neg hrR) le_rfl le_rfl le_rfl)
  have hcenter := hg.mono (neg_le_neg hrR) hrR le_rfl le_rfl
  have h₃ := rectAreaIntegral_add_vertical (neg_le_self hr) (neg_le_neg hrR)
    (show -r ≤ R by linarith) hcenter
  have h₄ := rectAreaIntegral_add_vertical (neg_le_self hr) (neg_le_self hr) hrR
    (hcenter.mono le_rfl le_rfl (neg_le_neg hrR) le_rfl)
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  ring

/-- Assemble four rectangle Green identities into the Green identity for a
square annulus. The analytical rectangle hypotheses can be supplied separately. -/
theorem squareAnnulus_green_of_rectangles {r R : ℝ} {f : ℂ → ℂ} {g : ℝ × ℝ → ℂ}
    (hr : 0 < r) (hrR : r ≤ R) (hf : ContinuousOn f ({0}ᶜ : Set ℂ))
    (hg : RectAreaIntegrable (-R) R (-R) R g)
    (hleft : rectBoundaryIntegral (-R) (-r) (-R) R f =
      rectAreaIntegral (-R) (-r) (-R) R g)
    (hright : rectBoundaryIntegral r R (-R) R f = rectAreaIntegral r R (-R) R g)
    (hbottom : rectBoundaryIntegral (-r) r (-R) (-r) f =
      rectAreaIntegral (-r) r (-R) (-r) g)
    (htop : rectBoundaryIntegral (-r) r r R f = rectAreaIntegral (-r) r r R g) :
    squareBoundaryIntegral R f - squareBoundaryIntegral r f =
      rectAreaIntegral (-R) R (-R) R g - rectAreaIntegral (-r) r (-r) r g := by
  rw [← squareAnnulus_boundary_assembly hr.ne' (hr.trans_le hrR).ne' hf,
    hleft, hright, hbottom, htop]
  exact squareAnnulus_area_assembly hr.le hrR hg

end ArithCoh.Archimedean
