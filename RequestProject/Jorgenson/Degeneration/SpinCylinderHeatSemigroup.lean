module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatInitialLimit

/-! # Contractive cylinder operator semigroup with its genuine initial identity -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderHeat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  if t = 0 then 1 else cylinderHeatPositiveTime ℓ hℓ t

theorem cylinderHeat_zero (ℓ : ℝ) (hℓ : ℓ ≠ 0) : cylinderHeat ℓ hℓ 0 = 1 := by
  simp [cylinderHeat]

theorem cylinderHeat_add (ℓ : ℝ) (hℓ : ℓ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cylinderHeat ℓ hℓ (s + t) = cylinderHeat ℓ hℓ s * cylinderHeat ℓ hℓ t := by
  by_cases hs0 : s = 0
  · subst s
    simp [cylinderHeat]
  by_cases ht0 : t = 0
  · subst t
    simp [cylinderHeat]
  have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hst : s + t ≠ 0 := ne_of_gt (add_pos hsp htp)
  simp only [cylinderHeat, if_neg hs0, if_neg ht0, if_neg hst]
  exact cylinderHeatPositiveTime_add ℓ hℓ hsp htp

theorem cylinderHeat_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖cylinderHeat ℓ hℓ t‖ ≤ 1 := by
  by_cases ht0 : t = 0
  · simp only [cylinderHeat, if_pos ht0]
    exact ContinuousLinearMap.norm_id_le
  · simp only [cylinderHeat, if_neg ht0]
    exact cylinderHeatPositiveTime_norm_le ℓ hℓ ht

theorem cylinderHeat_initial (ℓ : ℝ) (hℓ : ℓ ≠ 0) (u : CylinderL2) :
    Tendsto (fun t => cylinderHeat ℓ hℓ t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  apply (cylinderHeat_tendsto_initial ℓ hℓ u).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [cylinderHeat, if_neg (ne_of_gt hp)]

end ArithCoh.Jorgenson.Degeneration.Spin
