module

public import RequestProject.TwistGeneration.ProjectiveDenominators
public import RequestProject.TwistGeneration.ProjectiveTwistMapCore
public import RequestProject.TwistGeneration.ChartMapGluing

/-! TP2: constructive extension of an actual coordinate-chart section to an
actual morphism from a sufficiently negative canonical projective twist. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- An actual section on `D₊(X_i)` extends, after clearing homogeneous
denominators, to a genuine map `O(-m) ⟶ F`. In the `X_i` frame its value is
exactly the original section; equivalently the associated twisted global
section restricts to `X_i^m s`. No generation or finiteness conclusion is an input. -/
theorem projective_exists_twist_map
    (F : (space R N).Modules) [F.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(F, standardOpen R N i)) :
    ∃ (m : ℕ) (φ : PNTwist R N (-(m : ℤ)) ⟶ F),
      φ.app (standardOpen R N i)
        ((twistChartSections R N (-(m : ℤ)) i le_rfl).symm 1) = s := by
  obtain ⟨m, t, ht, hi⟩ := projective_exists_twisted_coefficients R N F i s
  refine ⟨m, twistMapOfCompatible R N F m t ht, ?_⟩
  exact (twistMapOfCompatible_app_frame R N F m t ht i).trans hi

/-- Every sufficiently large twist works for a given local section. This
constructive form supplies a common twist for a finite generating family. -/
theorem projective_exists_eventually_twist_map
    (F : (space R N).Modules) [F.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(F, standardOpen R N i)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ φ : PNTwist R N (-(m : ℤ)) ⟶ F,
        φ.app (standardOpen R N i)
          ((twistChartSections R N (-(m : ℤ)) i le_rfl).symm 1) = s := by
  obtain ⟨m₀, h⟩ := projective_exists_eventually_twisted_coefficients R N F i s
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨t, ht, hi⟩ := h m hm
  refine ⟨twistMapOfCompatible R N F m t ht, ?_⟩
  exact (twistMapOfCompatible_app_frame R N F m t ht i).trans hi

end ArithCoh.TwistGeneration
