module
public import RequestProject.TwistGeneration.ProjectiveTwistExtensionCore

/-! One actual twist works for a finite family of actual local sections. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- Finite maxima turn the constructive eventual extension theorem into one common degree. -/
theorem exists_common_twist_maps
    (F : (space R N).Modules) [F.IsQuasicoherent]
    {A : Type} [Finite A] (chart : A → Fin (N+1))
    (s : ∀ a, Γ(F, standardOpen R N (chart a))) :
    ∃ m : ℕ, ∃ φ : A → (PNTwist R N (-(m : ℤ)) ⟶ F),
      ∀ a, (φ a).app (standardOpen R N (chart a))
        ((twistChartSections R N (-(m : ℤ)) (chart a) le_rfl).symm 1) = s a := by
  classical
  letI := Fintype.ofFinite A
  choose m₀ hm₀ using fun a => projective_exists_eventually_twist_map R N F (chart a) (s a)
  let m : ℕ := Finset.univ.sup m₀
  have hbound (a : A) : m₀ a ≤ m := Finset.le_sup (Finset.mem_univ a)
  choose φ hφ using fun a => hm₀ a m (hbound a)
  exact ⟨m, φ, hφ⟩

end ArithCoh.TwistGeneration
