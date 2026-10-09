import RequestProject.Parshin.PicardXLG.SectionNorm
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLG
open Set

/-- Positive continuity on a compact family produces the period lower bound;
it is not inserted as a new hypothesis asserting the needed estimate. -/
theorem positive_compact_minimum (P : ℝ→ℝ) (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e) :
    ∃ m : ℝ, 0<m ∧ ∀ e ∈ Icc (0:ℝ) 1, m≤P e := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hP
  exact ⟨P x,hp x hx,hmin⟩

lemma discriminant_factor_lower (e : ℝ) (he : e ∈ Icc (0:ℝ) 1) :
    229≤PicardXLF.discriminantFactor e := by
  have h4 : e^4≤1 := pow_le_one₀ he.1 he.2
  unfold PicardXLF.discriminantFactor
  linarith

/-- Uniform fixed-family wall using a delta lower bound. Neither a spectral
value nor a desired defect inequality is supplied as an input. -/
theorem compact_defect_upper_bound (P : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1)) (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e)
    (L : ℝ) :
    ∃ m : ℝ, 0<m ∧ ∀ e ∈ Icc (0:ℝ) 1, ∀ delta : ℝ, L≤delta →
      PicardXLF.normalizedDefect (24*Real.log 3+12*Real.log (2*Real.pi)) e (P e) delta≤
        12*Real.log (2*Real.pi)+24*Real.log 3-(8/3)*Real.log 229-6*Real.log m-4*L := by
  obtain ⟨m,hm,hmin⟩ := positive_compact_minimum P hP hp
  refine ⟨m,hm,?_⟩
  intro e he delta hd
  have hQ := Real.log_le_log (by norm_num : (0:ℝ)<229) (discriminant_factor_lower e he)
  have hlogP := Real.log_le_log hm (hmin e he)
  unfold PicardXLF.normalizedDefect
  linarith

end ArithCoh.Parshin.PicardXLG
