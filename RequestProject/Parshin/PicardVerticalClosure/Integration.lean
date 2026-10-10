import RequestProject.Parshin.PicardVerticalClosure.Compact
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardVerticalClosure
open Set

/-- Exact degree/Noether cancellation, retaining both convention constants. -/
theorem defect_with_constants (h W D delta logNorm c9 cN : ℝ)
    (hS : 9*h=3*D-logNorm+c9)
    (hN : 12*h=W+D+delta-12*Real.log (2*Real.pi)+cN) :
    W-3*(D+delta)=12*Real.log (2*Real.pi)-(4/3)*logNorm-4*delta+
      (4/3)*c9-cN := by
  linear_combination (4/3)*hS-hN

/-- A single compact bound works for every object with these identifications.
No family-dependent desired inequality is assumed. -/
theorem uniform_arithmetic_defect (P delta : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c9 cN : ℝ) :
    ∃ B : ℝ, ∀ e ∈ Icc (0:ℝ) 1, ∀ h W D : ℝ,
      9*h=3*D-Real.log (PicardXLG.sectionNorm e (P e))+c9 →
      12*h=W+D+delta e-12*Real.log (2*Real.pi)+cN →
      |W-3*(D+delta e)|≤B := by
  obtain ⟨B,hB⟩ := compact_defect_bounded P delta hP hp hd
  refine ⟨B+|(4/3)*c9-cN|,?_⟩
  intro e he h W D hS hN
  rw [defect_with_constants h W D (delta e) _ c9 cN hS hN]
  calc
    _ = |(12*Real.log (2*Real.pi)-(4/3)*Real.log (PicardXLG.sectionNorm e (P e))-
        4*delta e)+((4/3)*c9-cN)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (hB e he) le_rfl
end ArithCoh.Parshin.PicardVerticalClosure
