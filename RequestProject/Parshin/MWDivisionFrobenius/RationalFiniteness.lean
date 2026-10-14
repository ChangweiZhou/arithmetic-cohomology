import RequestProject.Parshin.MWDivisionFrobenius.StreamLoss
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Finiteness

def radius (q : ℚ) : ℝ := max |(q.num:ℝ)| (q.den:ℝ)
def height (q : ℚ) : ℝ := Real.log (radius q)
theorem radius_pos (q : ℚ) : 0<radius q := by
  have hd : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
  exact hd.trans_le (le_max_right _ _)
theorem height_nonneg (q : ℚ) : 0 ≤ height q := by
  apply Real.log_nonneg
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr q.den_ne_zero)
  exact hd.trans (le_max_right _ _)

/-- Elementary Northcott finiteness for actual primitive rational parameters. -/
theorem bounded_rational_heights (B : ℝ) : Set.Finite {q : ℚ | height q ≤ B} := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp B)
  let box := (Finset.Icc (-(N:ℤ)) (N:ℤ)).product (Finset.range (N+1))
  let parameters := box.image (fun pair : ℤ × ℕ => (pair.1:ℚ)/(pair.2:ℚ))
  apply parameters.finite_toSet.subset
  intro q hq
  have hr : radius q ≤ Real.exp B := by
    rw [← Real.exp_log (radius_pos q)]
    exact Real.exp_le_exp.mpr hq
  have hn : |(q.num:ℝ)| ≤ (N:ℝ) := (le_max_left _ _).trans (hr.trans hN.le)
  have hd : (q.den:ℝ) ≤ (N:ℝ) := (le_max_right _ _).trans (hr.trans hN.le)
  have hn' : |q.num| ≤ (N:ℤ) := by exact_mod_cast hn
  have hd' : q.den ≤ N := by exact_mod_cast hd
  apply Finset.mem_image.mpr
  refine ⟨(q.num,q.den),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hn'),
    Finset.mem_range.mpr (by omega)⟩,?_⟩
  simpa using (Rat.num_div_den q)

/-- Nonnegative relative gain gives a finite set of rational parameters,
without an effective numerical height cutoff. -/
theorem finitely_many_nonnegative_parameters {X : Type*} (parameter : X → ℚ) (gain : X → ℝ)
    (hloss : ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ x, gain x ≤ (-1/3+ε)*height (parameter x)+C) :
    Set.Finite (parameter '' {x | 0 ≤ gain x}) := by
  obtain ⟨C,hC⟩ := hloss (1/6) (by norm_num)
  apply (bounded_rational_heights (6*C)).subset
  rintro q ⟨x,hx,rfl⟩
  have h := hC x
  dsimp at hx ⊢
  linarith

theorem finitely_many_nonnegative_points {X : Type*} (parameter : X → ℚ) (gain : X → ℝ)
    (hparameters : Set.Finite (parameter '' {x | 0 ≤ gain x}))
    (hfibres : ∀ q : ℚ, Set.Finite {x | parameter x=q}) :
    Set.Finite {x | 0 ≤ gain x} := by
  have h := hparameters.biUnion (fun q _ => hfibres q)
  apply h.subset
  intro x hx
  exact Set.mem_iUnion.mpr ⟨parameter x,Set.mem_iUnion.mpr ⟨⟨x,hx,rfl⟩,rfl⟩⟩
end ArithCoh.Parshin.MWDivisionFrobenius.Finiteness
