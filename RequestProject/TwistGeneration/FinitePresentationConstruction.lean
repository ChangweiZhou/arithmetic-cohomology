module
public import RequestProject.TwistGeneration.StandardGeneratorsCore
public import RequestProject.TwistGeneration.CommonTwistMapsCore
public import RequestProject.TwistGeneration.TwistSumEpimorphismsCore
public import RequestProject.TwistGeneration.StandardGenerators
public import RequestProject.TwistGeneration.CommonTwist
public import RequestProject.TwistGeneration.TwistSumEpimorphisms

/-! Constructive finite presentations by canonical projective twists. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- Actual finite local generators admit a common twist and actual extension maps whose frame
images span every standard chart. No generating twist is assumed. -/
theorem exists_finite_common_twist_generators
    (F : (space R N).Modules) [F.IsFinitePresentation] :
    ∃ m r : ℕ, ∃ φ : Fin r → (PNTwist R N (-(m : ℤ)) ⟶ F),
      ∀ i : Fin (N+1), Submodule.span Γ(space R N, standardOpen R N i)
        (Set.range fun a => (φ a).app (standardOpen R N i)
          ((twistChartSections R N (-(m : ℤ)) i le_rfl).symm 1)) = ⊤ := by
  classical
  obtain ⟨n, s, hs⟩ := exists_standard_generators R N F
  let A := Σ i : Fin (N+1), Fin (n i)
  obtain ⟨m, φ, hφ⟩ := exists_common_twist_maps R N F
    (fun a : A => a.1) (fun a : A => s a.1 a.2)
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  refine ⟨m, Fintype.card A, fun a => φ (e.symm a), fun i => ?_⟩
  apply top_unique
  rw [← hs i]
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  refine ⟨e ⟨i,a⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hφ ⟨i,a⟩

/-- TP4: an actual finite sum of one sufficiently negative canonical twist surjects onto F. -/
theorem exists_finite_twist_epimorphism
    (F : (space R N).Modules) [F.IsFinitePresentation] :
    ∃ m r : ℕ, ∃ f : twistSum R N (fun _ : Fin r => -(m : ℤ)) ⟶ F, Epi f := by
  obtain ⟨m,r,φ,hφ⟩ := exists_finite_common_twist_generators R N F
  exact ⟨m,r,twistSumDesc R N (fun _ : Fin r => -(m : ℤ)) φ,
    twistSumDesc_epi_of_span R N (fun _ : Fin r => -(m : ℤ)) φ hφ⟩

/-- Output data for an actual constructed finite twist presentation. This is not an input
hypothesis of the existence or iteration theorem. -/
structure FiniteTwistPresentation (F : (space R N).Modules) where
  degree : ℕ
  rank : ℕ
  map : twistSum R N (fun _ : Fin rank => -(degree : ℤ)) ⟶ F
  epi : Epi map

attribute [instance] FiniteTwistPresentation.epi

/-- The presentation is constructed for every genuinely finitely presented module sheaf. -/
def finiteTwistPresentation (F : (space R N).Modules) [F.IsFinitePresentation] :
    FiniteTwistPresentation R N F := by
  classical
  refine Classical.choice ?_
  obtain ⟨m,r,f,hf⟩ := exists_finite_twist_epimorphism R N F
  exact ⟨⟨m,r,f,hf⟩⟩

end ArithCoh.TwistGeneration
