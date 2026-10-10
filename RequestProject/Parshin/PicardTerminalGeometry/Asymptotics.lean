import RequestProject.Parshin.PicardVerticalClosure.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTerminalGeometry
open Set Filter
open scoped Topology

def terminalProfile (P delta : ℝ → ℝ) (c9 cN e : ℝ) : ℝ :=
  12*Real.log (2*Real.pi)-(4/3)*Real.log (PicardXLG.sectionNorm e (P e))-
    4*delta e+(4/3)*c9-cN

/-- A genuine limit follows from continuous positive metric data, not a supplied O(1) wall. -/
theorem terminal_profile_limit (P delta : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c9 cN : ℝ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ᶠ n in atTop, e n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => terminalProfile P delta c9 cN (e n)) atTop
      (𝓝 (terminalProfile P delta c9 cN 0)) := by
  have hn := PicardVerticalClosure.section_norm_continuous P hP hp
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<PicardXLG.sectionNorm x (P x) := by
    intro x hx
    exact PicardXLG.section_norm_positive x (P x)
      (by have h := PicardXLG.discriminant_factor_lower x hx; linarith) (hp x hx)
  have hl := hn.log (fun x hx => (hpos x hx).ne')
  have hc : ContinuousOn (terminalProfile P delta c9 cN) (Icc (0:ℝ) 1) := by
    unfold terminalProfile
    fun_prop
  exact (hc 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨he,hmem⟩)

theorem arithmetic_defect_limit (P delta : ℝ→ℝ)
    (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hp : ∀ e ∈ Icc (0:ℝ) 1, 0<P e)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c9 cN : ℝ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ᶠ n in atTop, e n ∈ Icc (0:ℝ) 1)
    (h W D : ℕ→ℝ)
    (hS : ∀ n, 9*h n=3*D n-Real.log (PicardXLG.sectionNorm (e n) (P (e n)))+c9)
    (hN : ∀ n, 12*h n=W n+D n+delta (e n)-12*Real.log (2*Real.pi)+cN) :
    Tendsto (fun n => W n-3*(D n+delta (e n))) atTop
      (𝓝 (terminalProfile P delta c9 cN 0)) := by
  apply (terminal_profile_limit P delta hP hp hd c9 cN e he hmem).congr'
  exact Eventually.of_forall fun n =>
    (PicardVerticalClosure.defect_with_constants (h n) (W n) (D n) (delta (e n))
      _ c9 cN (hS n) (hN n)).symm

/-- The explicit complex rescaling parameter tends to zero for any unbounded parameter sequence. -/
theorem rescaling_limit (t : ℕ→ℝ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => Real.rpow (t n) (-(3/4:ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0<(3/4:ℝ))).comp ht

/-- General analytic consequence; the denominator must be proved divergent independently. -/
theorem ratio_from_defect_limit (W T : ℕ→ℝ) (a : ℝ)
    (hDef : Tendsto (fun n => W n-T n) atTop (𝓝 a))
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => W n/T n) atTop (𝓝 1) := by
  have hd := hDef.div_atTop hT
  have hh : Tendsto (fun n => 1+(W n-T n)/T n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hd
  apply hh.congr'
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  field_simp
  ring

end ArithCoh.Parshin.PicardTerminalGeometry
