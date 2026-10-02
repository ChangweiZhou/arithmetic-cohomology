module

public import RequestProject.TwistGeneration.FiniteTwistedCoefficients
public import RequestProject.TwistGeneration.TwistedGlobalGeneration

/-! Constructive finite global generation of an actual projective twist.
Both the finite global sections and the free-sheaf epimorphism are outputs,
constructed from genuine finite presentation and denominator clearing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- The literal global-section form of TP2, in the actual canonical twist
of `F`. Its `X_i`-frame coordinate is the original local section. -/
theorem projective_exists_twisted_global_section
    (F : (space R N).Modules) [F.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(F, standardOpen R N i)) :
    ∃ (m : ℕ) (t : Γ(PNTwistedModule R N F (m : ℤ), ⊤)),
      twistedModuleChartSections R N F (m : ℤ) i le_rfl
        ((PNTwistedModule R N F (m : ℤ)).presheaf.map
          (homOfLE (le_top : standardOpen R N i ≤ ⊤)).op t) = s := by
  obtain ⟨m, t, ht, hi⟩ := projective_exists_twisted_coefficients R N F i s
  refine ⟨m, twistedModuleGlobalOfCompatible R N F m t ht, ?_⟩
  exact (twistedModuleGlobalOfCompatible_coordinate R N F m t ht i).trans hi

/-- TP3: finitely many actual global sections generate an actual sufficiently
positive twist of every genuinely finitely presented module sheaf. -/
theorem projective_exists_finite_global_generation
    (F : (space R N).Modules) [F.IsFinitePresentation] :
    ∃ (m r : ℕ) (s : Fin r → Γ(PNTwistedModule R N F (m : ℤ), ⊤)),
      Epi (freeMapOfGlobalSections (PNTwistedModule R N F (m : ℤ)) s) := by
  obtain ⟨m, r, t, ht, hspan⟩ := exists_finite_spanning_twisted_coefficients R N F
  refine ⟨m, r, fun a => twistedModuleGlobalOfCompatible R N F m (t a) (ht a), ?_⟩
  exact twistedGlobalGenerationMap_epi R N F m t ht hspan

/-- The same construction retains the explicit canonical chart coordinates of
its actual global generating sections, together with the proved epimorphism. -/
theorem projective_exists_finite_global_generation_with_coordinates
    (F : (space R N).Modules) [F.IsFinitePresentation] :
    ∃ (m r : ℕ) (s : Fin r → Γ(PNTwistedModule R N F (m : ℤ), ⊤)),
      (∀ i, Submodule.span Γ(space R N, standardOpen R N i)
        (Set.range fun a => twistedModuleChartSections R N F (m : ℤ) i le_rfl
          ((PNTwistedModule R N F (m : ℤ)).presheaf.map
            (homOfLE (le_top : standardOpen R N i ≤ ⊤)).op (s a))) = ⊤) ∧
      Epi (freeMapOfGlobalSections (PNTwistedModule R N F (m : ℤ)) s) := by
  obtain ⟨m, r, t, ht, hspan⟩ := exists_finite_spanning_twisted_coefficients R N F
  refine ⟨m, r, fun a => twistedModuleGlobalOfCompatible R N F m (t a) (ht a), ?_,
    twistedGlobalGenerationMap_epi R N F m t ht hspan⟩
  intro i
  simpa only [twistedModuleGlobalOfCompatible_coordinate] using hspan i

end ArithCoh.TwistGeneration
