module
public import RequestProject.TwistGeneration.AffineFiniteSections
public import RequestProject.TwistGeneration.CoherentRestriction
public import RequestProject.ClosedImmersion.AffineOpenSectionsCore
public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.ClosedImmersion.SectionModuleComparison

/-! Genuine finite generators on the canonical standard projective charts. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry
open ArithCoh.Projective ArithCoh.ClosedImmersion
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- Sheaf finite presentation yields finite raw sections on each actual standard affine chart. -/
theorem standardSections_finite (F : (space R N).Modules) [F.IsFinitePresentation]
    (i : Fin (N+1)) :
    Module.Finite Γ(space R N, standardOpen R N i) Γ(F, standardOpen R N i) := by
  let U := standardOpen R N i
  let hU := standardOpen_isAffine R N i
  haveI : (F.restrict U.ι).IsFinitePresentation := restrict_isFinitePresentation F U.ι
  haveI : ((F.restrict U.ι).restrict hU.isoSpec.inv).IsFinitePresentation :=
    restrict_isFinitePresentation (F.restrict U.ι) hU.isoSpec.inv
  haveI : Module.Finite Γ(space R N, U)
      ((moduleSpecΓFunctor (R := Γ(space R N, U))).obj
        ((F.restrict U.ι).restrict hU.isoSpec.inv)) :=
    finite_sections_of_isFinitePresentation _
  exact Module.Finite.equiv (affineOpenSectionsLinearIso F U hU).toLinearEquiv

/-- Each chart has a finite generating family, obtained from proved finiteness of actual sections. -/
theorem exists_standard_generators (F : (space R N).Modules) [F.IsFinitePresentation] :
    ∃ n : Fin (N+1) → ℕ,
      ∃ s : ∀ i, Fin (n i) → Γ(F, standardOpen R N i),
        ∀ i, Submodule.span Γ(space R N, standardOpen R N i) (Set.range (s i)) = ⊤ := by
  classical
  haveI (i : Fin (N+1)) :
      Module.Finite Γ(space R N, standardOpen R N i) Γ(F, standardOpen R N i) :=
    standardSections_finite R N F i
  choose n s hs using fun i : Fin (N+1) =>
    Module.Finite.exists_fin (R := Γ(space R N, standardOpen R N i))
      (M := Γ(F, standardOpen R N i))
  exact ⟨n, s, hs⟩

end ArithCoh.TwistGeneration
