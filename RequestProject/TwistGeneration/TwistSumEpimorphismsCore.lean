module

public import RequestProject.TwistGeneration.AffineOpenEpimorphismsCore
public import RequestProject.TwistGeneration.FiniteTwistSumSectionsCore

/-! The actual local-to-global epimorphism criterion for sums of canonical twists.
The spanning premise is supplied by the constructive finite-generator assembly. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ) {A : Type} (n : A → ℤ)

/-- A genuine map from a sum of canonical twists is epi if its actual frame
images span every standard-chart module of the quasicoherent target. -/
theorem twistSumDesc_epi_of_span {F : (space R N).Modules} [F.IsQuasicoherent]
    (f : ∀ a, PNTwist R N (n a) ⟶ F)
    (hspan : ∀ i : Fin (N + 1),
      Submodule.span Γ(space R N, standardOpen R N i)
        (Set.range fun a => (f a).app (standardOpen R N i)
          ((twistChartSections R N (n a) i le_rfl).symm 1)) = ⊤) :
    Epi (twistSumDesc R N n f) :=
  epi_of_affine_cover_sections (standardOpen R N) (standardOpen_isAffine R N)
    (standardOpen_covers R N) (twistSumDesc R N n f)
    (fun i => twistSumDesc_app_surjective_of_span R N n f i (hspan i))

end ArithCoh.TwistGeneration
