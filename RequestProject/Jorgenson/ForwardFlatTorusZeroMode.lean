module

public import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian
public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability
public import Mathlib.Tactic.FinCases

/-! UNCOMPILED: the actual differentiated graph has precisely the constant
zero mode, and its integer-frequency zero multiplicity is exactly one. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatZeroModeMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatZeroModeProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem flatTorusFrequencyEigenvalue_zero_iff (a b : ℝ) (hb : b ≠ 0)
    (k : FlatTorusFrequency) :
    flatTorusEigenvalue a b (k 0) (k 1) = 0 ↔ k = 0 := by
  rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
  simp only [Int.cast_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    subst k
    simp

/-- The full actual closed differential graph has only the constant kernel. -/
theorem flatTorusClosedLaplacian_zero_graph_iff (a b : ℝ) (hb : b ≠ 0)
    (f : FlatTorusL2) :
    (f, 0) ∈ (flatTorusClosedLaplacian a b).graph ↔
      ∃ c : ℂ, f = c • UnitAddTorus.mFourierLp 2 (0 : FlatTorusFrequency) := by
  classical
  let e := UnitAddTorus.mFourierBasis (d := Fin 2)
  rw [flatTorusClosedLaplacian_mem_graph]
  have he (k : FlatTorusFrequency) : UnitAddTorus.mFourierLp 2 k = e k :=
    (congrFun UnitAddTorus.coe_mFourierBasis k).symm
  try simp only [he]
  change (∀ k, inner ℂ (e k) 0 =
    (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) * inner ℂ (e k) f) ↔
      ∃ c : ℂ, f = c • e 0
  constructor
  · intro hf
    refine ⟨inner ℂ (e 0) f, ?_⟩
    apply e.repr.injective
    apply lp.ext
    funext k
    simp only [HilbertBasis.repr_apply_apply, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
    by_cases hk : k = 0
    · subst k
      simp
    · have hEig : (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) ≠ 0 := by
        exact_mod_cast mt (flatTorusFrequencyEigenvalue_zero_iff a b hb k).mp hk
      have hzero : inner ℂ (e k) f = 0 :=
        (mul_eq_zero.mp (by simpa only [inner_zero_right] using (hf k).symm)).resolve_left hEig
      simp [hk, hzero]
  · rintro ⟨c, rfl⟩ k
    rw [inner_zero_right, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    by_cases hk : k = 0
    · subst k
      simp [flatTorusEigenvalue]
    · simp [hk]

/-- Exact zero multiplicity of the computed complete spectral enumeration. -/
theorem flatTorusFrequency_zero_card (a b : ℝ) (hb : b ≠ 0) :
    Nat.card {k : FlatTorusFrequency // flatTorusEigenvalue a b (k 0) (k 1) = 0} = 1 := by
  letI : Unique {k : FlatTorusFrequency // flatTorusEigenvalue a b (k 0) (k 1) = 0} :=
    { default := ⟨0, (flatTorusFrequencyEigenvalue_zero_iff a b hb 0).mpr rfl⟩
      uniq := fun k => Subtype.ext ((flatTorusFrequencyEigenvalue_zero_iff a b hb k).mp k.property) }
  exact Nat.card_unique

end ArithCoh.Jorgenson.ForwardFlatTorus
