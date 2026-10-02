module

public import RequestProject.TwistGeneration.StandardGenerators
public import RequestProject.TwistGeneration.ProjectiveDenominators

/-! Construct finite spanning coefficient tuples in one common projective twist.
The coefficients are selected from genuine local finite generators and actual
projective denominator clearing, not from a global-generation hypothesis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- One actual twist extends a finite family of local sections into compatible tuples. -/
theorem exists_common_twisted_coefficients
    (F : (space R N).Modules) [F.IsQuasicoherent]
    {A : Type} [Finite A] (chart : A → Fin (N + 1))
    (s : ∀ a, Γ(F, standardOpen R N (chart a))) :
    ∃ (m : ℕ) (t : A → ∀ j, Γ(F, standardOpen R N j)),
      (∀ a j k, resM F inf_le_left (t a j) =
        coordinateRatio R N j k ^ m • resM F inf_le_right (t a k)) ∧
      ∀ a, t a (chart a) = s a := by
  classical
  letI := Fintype.ofFinite A
  choose m₀ hm₀ using fun a =>
    projective_exists_eventually_twisted_coefficients R N F (chart a) (s a)
  let m : ℕ := Finset.univ.sup m₀
  have hbound (a : A) : m₀ a ≤ m := Finset.le_sup (Finset.mem_univ a)
  choose t ht hs using fun a => hm₀ a m (hbound a)
  exact ⟨m, t, ht, hs⟩

/-- Genuine finite presentation constructs a finite family of compatible
twisted tuples whose actual coefficients span every standard chart. -/
theorem exists_finite_spanning_twisted_coefficients
    (F : (space R N).Modules) [F.IsFinitePresentation] :
    ∃ (m r : ℕ) (t : Fin r → ∀ j, Γ(F, standardOpen R N j)),
      (∀ a j k, resM F inf_le_left (t a j) =
        coordinateRatio R N j k ^ m • resM F inf_le_right (t a k)) ∧
      (∀ j, Submodule.span Γ(space R N, standardOpen R N j)
        (Set.range fun a => t a j) = ⊤) := by
  classical
  obtain ⟨n, s, hs⟩ := exists_standard_generators R N F
  let A := Σ i : Fin (N + 1), Fin (n i)
  obtain ⟨m, t, ht, hanchor⟩ := exists_common_twisted_coefficients R N F
    (fun a : A => a.1) (fun a => s a.1 a.2)
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨m, Fintype.card A, fun a => t (e a), fun a => ht (e a), fun j => ?_⟩
  apply top_unique
  rw [← hs j]
  apply Submodule.span_mono
  rintro _ ⟨b, rfl⟩
  refine ⟨e.symm ⟨j, b⟩, ?_⟩
  change t (e (e.symm ⟨j, b⟩)) j = s j b
  rw [e.apply_symm_apply]
  exact hanchor ⟨j, b⟩

end ArithCoh.TwistGeneration
