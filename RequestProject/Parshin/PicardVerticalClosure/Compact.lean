import RequestProject.Parshin.PicardXLG.CompactBound
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardVerticalClosure
open Set

/-- Actual continuity of the normalized section norm on the compact interval,
from positive continuous period data. -/
theorem section_norm_continuous (P : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e) :
    ContinuousOn (fun e => PicardXLG.sectionNorm e (P e)) (Icc (0:ℝ) 1) := by
  unfold PicardXLG.sectionNorm PicardXLF.discriminantFactor
  apply ContinuousOn.mul
  · fun_prop
  · exact hP.rpow_const (fun e he => Or.inl (hp e he).ne')

/-- Compactness gives a two-sided bounded defect, rather than a supplied wall.
P and delta are not yet identified with integrals on an actual curve. -/
theorem compact_defect_bounded (P delta : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) :
    ∃ B : ℝ, ∀ e ∈ Icc (0:ℝ) 1,
      |12*Real.log (2*Real.pi)-(4/3)*Real.log (PicardXLG.sectionNorm e (P e))
        -4*delta e| ≤ B := by
  have hn := section_norm_continuous P hP hp
  have hpos : ∀ e ∈ Icc (0:ℝ) 1, 0<PicardXLG.sectionNorm e (P e) := by
    intro e he
    apply PicardXLG.section_norm_positive
    · have := PicardXLG.discriminant_factor_lower e he
      linarith
    · exact hp e he
  have hl := hn.log (fun e he => (hpos e he).ne')
  have hc : ContinuousOn (fun e => |12*Real.log (2*Real.pi)-
      (4/3)*Real.log (PicardXLG.sectionNorm e (P e))-4*delta e|)
      (Icc (0:ℝ) 1) := by
    exact ((continuousOn_const.sub (continuousOn_const.mul hl)).sub
      (continuousOn_const.mul hd)).abs
  obtain ⟨e,he,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hc
  exact ⟨_,hmax⟩
end ArithCoh.Parshin.PicardVerticalClosure
