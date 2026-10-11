import RequestProject.Archimedean.ProjectiveChartSectionKaehlerBasis
import RequestProject.Archimedean.AffineKaehlerSheafBases
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual N coordinate differentials are a compatible basis of the
original projective Kähler sheaf on every subopen of a standard chart. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Equiv

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveCoordinateDifferentialSection (i : Fin (N + 1)) (a : Fin N) :
    Γ((structureMap R N).kaehler, standardOpen R N i) := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  exact (structureMap R N).kaehlerToSections (standardOpen R N i)
    (KaehlerDifferential.D R Γ(space R N, standardOpen R N i)
      (coordinateSection R N i (i.succAbove a)))

 theorem projectiveCoordinateDifferentialSection_basis_on_all_subopens
    (i : Fin (N + 1)) (V : (space R N).Opens) (hVi : V ≤ standardOpen R N i) :
    ∃ b : Module.Basis (Fin N) Γ(space R N, V) Γ((structureMap R N).kaehler, V),
      ∀ a, b a = (structureMap R N).kaehler.presheaf.map (homOfLE hVi).op
        (projectiveCoordinateDifferentialSection R N i a) := by
  let f := structureMap R N
  let U := standardOpen R N i
  letI := f.sectionsAlgebra U
  obtain ⟨b, hb⟩ := coordinateSection_exists_baseKaehlerBasis R N i
  let c := b.reindex (finSuccAboveEquiv i).symm
  have hc (a : Fin N) : c a =
      KaehlerDifferential.D R Γ(space R N, U)
        (coordinateSection R N i (i.succAbove a)) := by
    simpa only [c, Module.Basis.reindex_apply, Equiv.symm_symm,
      finSuccAboveEquiv_apply] using hb (finSuccAboveEquiv i a)
  obtain ⟨bV, hbV⟩ := ArithCoh.Archimedean.affineKaehlerBasis_on_all_subopens
    f U (standardOpen_isAffine R N i) c V hVi
  refine ⟨bV, ?_⟩
  intro a
  rw [hbV, hc]
  rfl

end ArithCoh.Projective
