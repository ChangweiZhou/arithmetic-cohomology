module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHQuantitative

/-- The actual linear-algebra shape of the difference-map differential. -/
def differenceDifferential {K V W I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (v : Option I → V) : I → W :=
  fun i => A (v (some i) - v none)

theorem diagonal_kernel {K V W I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (v : V) :
    differenceDifferential (I := I) A (fun _ => v) = 0 := by
  funext i
  simp [differenceDifferential]

theorem diagonal_not_injective {K V W I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (v : V) (hv : v ≠ 0) :
    ¬ Function.Injective (differenceDifferential (I := I) A) := by
  intro h
  have he := h ((diagonal_kernel A v).trans (diagonal_kernel A (0 : V)).symm)
  exact hv (congrFun he none)

/-- Explicit local tangent model for D₂ used in the attached check script. -/
def tangentModel (t : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (v.2.1-v.1, t*v.2.1, v.2.2-v.1, t*v.2.2)

theorem tangentModel_injective (t : ℝ) (ht : t ≠ 0) :
    Function.Injective (tangentModel t) := by
  intro v w h
  have h1 := congrArg (fun x : ℝ × ℝ × ℝ × ℝ => x.1) h
  have h2 := congrArg (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) h
  have h3 := congrArg (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1) h
  have h4 := congrArg (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) h
  simp only [tangentModel] at h1 h2 h3 h4
  have hmid := mul_left_cancel₀ ht h2
  have hlast := mul_left_cancel₀ ht h4
  apply Prod.ext
  · linarith
  · exact Prod.ext hmid hlast

theorem diagonal_energy (t : ℝ) :
    let w := tangentModel t (1,1,1)
    w.1^2+w.2.1^2+w.2.2.1^2+w.2.2.2^2 = 2*t^2 := by
  dsimp [tangentModel]
  ring

/-- Full rank away from t=0 coexists with arbitrarily small positive test energy. -/
theorem no_uniform_test_energy :
    ¬ ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ t : ℝ, t ≠ 0 → epsilon ≤ 2*t^2 := by
  rintro ⟨epsilon, he, h⟩
  let t := min (epsilon/4) (1/2 : ℝ)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t ≤ epsilon/4 := min_le_left _ _
  have ht2 : t ≤ 1/2 := min_le_right _ _
  have hh := h t (ne_of_gt ht)
  nlinarith

end ArithCoh.Parshin.YuanDGHQuantitative
