module
public import RequestProject.Parshin.Atlas.Asymptotic
public import RequestProject.Parshin.Atlas.Roots
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.K4Pencil Polynomial

/-- Standard Roth approximation theorem, expressed before logarithmic budgets. -/
def RothTheorem : Prop := ∀ α : ℝ, Irrational α → IsAlgebraic ℚ α →
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ,
    c*(q.den:ℝ)^(-(2+η)) ≤ |(q:ℝ)-α|

theorem real_root_algebraic {α : ℝ} (hα : D α = 0) : IsAlgebraic ℚ α := by
  let p : ℚ[X] := D X
  refine ⟨p,?_,?_⟩
  · intro h
    have hh := congrArg (fun f : ℚ[X] => f.eval 0) h
    norm_num [p,D] at hh
  · simpa [p,D,map_ofNat] using hα

theorem uniform_roth_proximity (hRoth : RothTheorem) (α : Fin 7 → ℝ)
    (hroot : ∀ i, D (α i) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ i : Fin 7, ∀ q : ℚ,
      Real.log (|(q:ℝ)-α i|)⁻¹ ≤ (2+η)*Real.log (q.den:ℝ)+B := by
  have h := fun i => hRoth (α i) (real_root_irrational (hroot i))
    (real_root_algebraic (hroot i)) η hη
  choose c hc hdist using h
  rcases Finset.exists_max_image Finset.univ (fun i => -Real.log (c i))
    Finset.univ_nonempty with ⟨j,hj,hmax⟩
  refine ⟨-Real.log (c j),?_⟩
  intro i q
  have hv : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hb := roth_proximity hv (hc i) (hdist i q)
  have hm := hmax i (Finset.mem_univ i)
  linarith

theorem roth_atlas_bound {S : Type*} (a : AtlasData S) (q : S → ℚ)
    (α : Fin 7 → ℝ) (rootIndex : S → Fin 7) (hroot : ∀ i, D (α i) = 0)
    (hRoth : RothTheorem)
    (hV : ∀ x, a.V x = Real.log ((q x).den:ℝ))
    (hL : ∀ x, a.chart x = .finiteNode →
      a.L x = Real.log (|((q x):ℝ)-α (rootIndex x)|)⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ x, a.e x ≤ (77/225+ε)*a.Δ x+K := by
  apply complete_roth a _ hε
  intro η hη
  rcases uniform_roth_proximity hRoth α hroot hη with ⟨B,hB⟩
  refine ⟨B,?_⟩
  intro x hx
  rw [hV x,hL x hx]
  exact hB (rootIndex x) (q x)

/-- Approximation is a library theorem; a convergent sequence realization is
still a separate interface in the global height-filter application. -/
theorem infinite_good_approximations {α : ℝ} (hα : D α = 0) :
    {q : ℚ | |α-(q:ℝ)| < 1/(q.den:ℝ)^2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational (real_root_irrational hα)
end ArithCoh.Parshin.Atlas
