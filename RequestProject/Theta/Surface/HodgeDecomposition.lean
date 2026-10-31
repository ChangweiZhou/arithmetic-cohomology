module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The three-term orthogonal decomposition (T5 sub-plan, step H4, Hilbert-space part)

For two orthogonal subspaces `E ⟂ F` of a real inner product space, both admitting orthogonal
projections (e.g. closed subspaces of a Hilbert space), every vector decomposes uniquely as
`e + f + h` with `e ∈ E`, `f ∈ F`, `h ∈ (E ⊔ F)ᗮ`
(`exists_unique_orthogonal_decomposition`). With `E = closure{df}`, `F = closure{⋆df}` (orthogonal
by Stokes, `re_l2Inner_exactForm_star`) and the intrinsic `L²` inner product this is the Hodge–Weyl
decomposition `L² = E ⊕ E* ⊕ H` of step H4, `H = (E ⊔ E*)ᗮ` being the harmonic forms.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace ArithCoh.Theta

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sub_sub_mem_orthogonal_sup (E F : Submodule ℝ V) [E.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (hEF : E ⟂ F) (x : V) :
    x - E.starProjection x - F.starProjection x ∈ (E ⊔ F)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
  have h1 : ⟪u₁, x - E.starProjection x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hu₁ (E.sub_starProjection_mem_orthogonal x)
  have h2 : ⟪u₂, x - F.starProjection x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hu₂ (F.sub_starProjection_mem_orthogonal x)
  have h3 : ⟪u₁, F.starProjection x⟫_ℝ = 0 := hEF.inner_eq hu₁ (F.starProjection_apply_mem x)
  have h4 : ⟪u₂, E.starProjection x⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hEF.inner_eq (E.starProjection_apply_mem x) hu₂
  have e1 : x - E.starProjection x - F.starProjection x =
      (x - E.starProjection x) - F.starProjection x := rfl
  have e2 : x - E.starProjection x - F.starProjection x =
      (x - F.starProjection x) - E.starProjection x := by abel
  rw [inner_add_left]
  nth_rw 1 [e1]
  rw [inner_sub_right, h1, h3, e2, inner_sub_right, h2, h4]
  simp

/-- **Three-term orthogonal decomposition**: `V = E ⊕ F ⊕ (E ⊔ F)ᗮ` for orthogonal `E ⟂ F`. -/
theorem exists_unique_orthogonal_decomposition (E F : Submodule ℝ V) [E.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (hEF : E ⟂ F) (x : V) :
    ∃! p : E × F × (E ⊔ F)ᗮ, x = (p.1 : V) + p.2.1 + p.2.2 := by
  refine ⟨(E.orthogonalProjection x, F.orthogonalProjection x,
    ⟨_, sub_sub_mem_orthogonal_sup E F hEF x⟩), ?_, ?_⟩
  · change x = E.starProjection x + F.starProjection x +
      (x - E.starProjection x - F.starProjection x)
    abel
  · rintro ⟨⟨e, he⟩, ⟨f, hf⟩, ⟨h, hh⟩⟩ hx
    simp only at hx
    set e₀ := E.starProjection x
    set f₀ := F.starProjection x
    have hh₀ := sub_sub_mem_orthogonal_sup E F hEF x
    -- `a + b + c = 0` with `a ∈ E`, `b ∈ F`, `c ∈ (E ⊔ F)ᗮ`
    have hsum : (e - e₀) + (f - f₀) + (h - (x - e₀ - f₀)) = 0 := by
      rw [hx]; abel
    have ha : e - e₀ ∈ E := E.sub_mem he (E.starProjection_apply_mem x)
    have hb : f - f₀ ∈ F := F.sub_mem hf (F.starProjection_apply_mem x)
    have hc : h - (x - e₀ - f₀) ∈ (E ⊔ F)ᗮ := Submodule.sub_mem _ hh hh₀
    have hac : ∀ {u}, u ∈ E → ⟪u, h - (x - e₀ - f₀)⟫_ℝ = 0 := fun hu =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_left hu) hc
    have hbc : ∀ {u}, u ∈ F → ⟪u, h - (x - e₀ - f₀)⟫_ℝ = 0 := fun hu =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_right hu) hc
    have hab : ⟪e - e₀, f - f₀⟫_ℝ = 0 := hEF.inner_eq ha hb
    have hA : e - e₀ = 0 := by
      have := congrArg (fun v => ⟪e - e₀, v⟫_ℝ) hsum
      simp only [inner_add_right, hab, hac ha, inner_zero_right, add_zero] at this
      exact inner_self_eq_zero.1 this
    have hB : f - f₀ = 0 := by
      have := congrArg (fun v => ⟪f - f₀, v⟫_ℝ) hsum
      rw [real_inner_comm] at hab
      simp only [inner_add_right, hab, hbc hb, inner_zero_right, add_zero, zero_add] at this
      exact inner_self_eq_zero.1 this
    have hC : h - (x - e₀ - f₀) = 0 := by
      rw [hA, hB, zero_add, zero_add] at hsum; exact hsum
    refine Prod.ext (Subtype.ext (sub_eq_zero.1 hA)) (Prod.ext (Subtype.ext (sub_eq_zero.1 hB))
      (Subtype.ext (sub_eq_zero.1 hC)))

end ArithCoh.Theta
