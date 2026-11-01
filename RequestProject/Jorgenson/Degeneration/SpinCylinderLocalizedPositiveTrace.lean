module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderLocalizedBasisSquare
public import RequestProject.Archimedean.HilbertBasisSquareSumComposition
public import RequestProject.Archimedean.HilbertBasisProductDiagonalSummability

/-! Basis-independent absolutely convergent positive-square diagonals of the
ACTUAL original localized cylinder heat. The literal physical heat square
integral is the value, with the produced fourth-order small-time bound. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def cylinderLocalizedHeatPositiveSquare (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ)
    (A : Set CylinderCoordinates) (hA : MeasurableSet A) (B : Set CylinderCoordinates) (hB : MeasurableSet B) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  (cylinderLocalizedHeatBlock ℓ hℓ t A hA B hB).adjoint.comp (cylinderLocalizedHeatBlock ℓ hℓ t A hA B hB)

theorem cylinderSeparatedHeatBlock_square_arbitrary_basis (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {κ : Type*} (v : HilbertBasis κ ℂ CylinderL2) :
    Summable (fun j => ‖cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
      (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (v j)‖ ^ 2) ∧
    (∑' j, ‖cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
      (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (v j)‖ ^ 2) =
      ∫ p in cylinderRadialSlab a b, ∫ q in cylinderRadialSlab c e,
        ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2 ∂physicalCylinderMeasure ∂physicalCylinderMeasure := by
  let T := cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
    (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  have hs := cylinderSeparatedHeatBlock_basis_hasSum ℓ hℓ ht hW hd hgap hA hB
  obtain ⟨ha,hea⟩ := complexHilbertBasis_adjoint_square_sum cylinderHilbertBasis cylinderHilbertBasis T hs.summable
  obtain ⟨hb,heb⟩ := complexHilbertBasis_adjoint_square_sum cylinderHilbertBasis v T.adjoint ha
  rw [ContinuousLinearMap.adjoint_adjoint] at hb heb
  exact ⟨hb,heb.trans (hea.trans hs.tsum_eq)⟩

theorem cylinderSeparatedHeatPositiveSquare_diagonal (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {κ : Type*} (v : HilbertBasis κ ℂ CylinderL2) :
    Summable (fun j => ‖inner ℂ (v j)
      (cylinderLocalizedHeatPositiveSquare ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
        (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (v j))‖) ∧
    HasSum (fun j => inner ℂ (v j)
      (cylinderLocalizedHeatPositiveSquare ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
        (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (v j)))
      (((∫ p in cylinderRadialSlab a b, ∫ q in cylinderRadialSlab c e,
        ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2 ∂physicalCylinderMeasure ∂physicalCylinderMeasure) : ℝ) : ℂ) := by
  let T := cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
    (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  obtain ⟨hs,he⟩ := cylinderSeparatedHeatBlock_square_arbitrary_basis ℓ hℓ ht hW hd hgap hA hB v
  have ha := (complexHilbertBasis_adjoint_product_diagonal_summable v T T hs hs).1
  have hb := complexHilbertBasis_adjoint_self_diagonal_hasSum v T hs
  rw [he] at hb
  exact ⟨ha,hb⟩

theorem cylinderSeparatedHeatPositiveSquare_diagonal_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 < d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {κ : Type*} (v : HilbertBasis κ ℂ CylinderL2) :
    ‖∑' j, inner ℂ (v j)
      (cylinderLocalizedHeatPositiveSquare ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
        (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (v j))‖ ≤
      ((b - a) * (e - c) * cylinderSeparatedPowerConstant W d ^ 2) * t ^ 4 := by
  rw [(cylinderSeparatedHeatPositiveSquare_diagonal ℓ hℓ ht hW hd.le hgap hA hB v).2.tsum_eq,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      apply integral_nonneg
      intro p
      exact integral_nonneg (fun q => sq_nonneg _))]
  exact physicalCylinderHeatKernel_separated_fourth_power_integral ℓ hℓ ht ht1 hW hd hab hce hgap hA hB

end ArithCoh.Jorgenson.Degeneration.Spin
