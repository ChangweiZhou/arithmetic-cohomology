import Mathlib.NumberTheory.ModularForms.LevelOne
import Mathlib.NumberTheory.ModularForms.NormTrace

/-! # Genus one via Mathlib's modular forms

* `siegelG1_const`: for a finite-index `Γ ⊆ SL(2, ℤ)`, a `Γ`-invariant holomorphic function on
  `ℍ` bounded at every cusp is constant (`ModularForm.eq_const_of_weight_zero`);
* `siegelG1_levelOne_const`: the level-one case from `levelOne_weight_zero_const`.
-/

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace ArithCoh.Siegel

/-- weight 0 slash by SL2Z is composition -/
theorem siegelG1_slash_zero (h : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (h ∣[(0:ℤ)] γ) = fun τ => h (γ • τ) := by
  rw [SL_slash_def]; funext τ; simp

def siegelG1Form (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (h : ℍ → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ)
    (hbdd : ∀ σ : SL(2, ℤ), IsBoundedAtImInfty (fun τ : ℍ => h (σ • τ))) :
    ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0 where
  toFun := h
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.mp hγ
    have := siegelG1_slash_zero h γ'
    change h ∣[(0:ℤ)] γ' = h
    rw [this]; funext τ; exact hinv γ' hγ' τ
  holo' := hh
  bdd_at_cusps' := by
    intro c hc
    have hc' : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    intro σ _
    rw [siegelG1_slash_zero]; exact hbdd σ

theorem siegelG1_const (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (h : ℍ → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinv : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ)
    (hbdd : ∀ σ : SL(2, ℤ), IsBoundedAtImInfty (fun τ : ℍ => h (σ • τ))) :
    ∃ c : ℂ, ∀ τ : ℍ, h τ = c := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (siegelG1Form Γ h hh hinv hbdd)
  exact ⟨c, fun τ => congrFun hc τ⟩


/-- **Genus-one analogue of N06 at level one**, directly from Mathlib's
`ModularFormClass.levelOne_weight_zero_const`: an `SL(2, ℤ)`-invariant holomorphic function
on `ℍ` that is bounded at `i∞` is constant. (Boundedness at the cusp is a genuine hypothesis
in genus one: `exp ∘ j` is holomorphic, nowhere zero, invariant and not constant.) -/
theorem siegelG1_levelOne_const (h : ℍ → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinv : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, h (γ • τ) = h τ)
    (hbdd : IsBoundedAtImInfty h) : ∃ c : ℂ, ∀ τ : ℍ, h τ = c := by
  have hb : ∀ σ : SL(2, ℤ), IsBoundedAtImInfty (fun τ : ℍ => h (σ • τ)) := by
    intro σ; simpa only [hinv σ] using hbdd
  have hΓ : (Gamma 1).FiniteIndex := inferInstance
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (siegelG1Form (Gamma 1) h hh (fun γ _ τ => hinv γ τ) hb)
  exact ⟨c, fun τ => congrFun hc τ⟩

end ArithCoh.Siegel
