module

public import RequestProject.TwistGeneration.FiniteTwistSumsCore

/-! The genuine section map from a sum of twists is onto whenever the images
of its actual summand frames span the target chart module. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ) {A : Type} (n : A → ℤ)

/-- The exact actual-section surjectivity criterion used in finite twist generation. -/
theorem twistSumDesc_app_surjective_of_span {F : (space R N).Modules}
    (f : ∀ a, PNTwist R N (n a) ⟶ F) (i : Fin (N + 1))
    (hspan : Submodule.span Γ(space R N, standardOpen R N i)
      (Set.range fun a => (f a).app (standardOpen R N i)
        ((twistChartSections R N (n a) i le_rfl).symm 1)) = ⊤) :
    Function.Surjective ((twistSumDesc R N n f).app (standardOpen R N i)) := by
  let ψ : Γ(twistSum R N n, standardOpen R N i) →ₗ[Γ(space R N, standardOpen R N i)]
      Γ(F, standardOpen R N i) :=
    ((twistSumDesc R N n f).val.app (op (standardOpen R N i))).hom
  have hle : Submodule.span Γ(space R N, standardOpen R N i)
      (Set.range fun a => (f a).app (standardOpen R N i)
        ((twistChartSections R N (n a) i le_rfl).symm 1)) ≤ LinearMap.range ψ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨twistSumFrame R N n a i, twistSumDesc_app_frame R N n f a i⟩
  have htop : LinearMap.range ψ = ⊤ := top_unique (hspan ▸ hle)
  intro s
  have hs : s ∈ LinearMap.range ψ := by rw [htop]; trivial
  exact hs

end ArithCoh.TwistGeneration
