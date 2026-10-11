import RequestProject.Archimedean.ProjectiveSectionGeneration
import RequestProject.Archimedean.ProjectiveCoordinateBaseKaehlerBasis
import RequestProject.Reuse.AnthropicKaehlerModule

/-!
# Coordinate differentials on the actual projective chart sections

The source algebra on sections is the one induced by the actual structure
morphism to `Spec R`. Its scalar map is definitionally the geometric scalar
map already used in `ProjectiveSectionGeneration`. The proved compatibility
of that map with homogeneous localization therefore upgrades the canonical
ring equivalence to an `R`-algebra equivalence.

The coordinate basis is then transported from the actual homogeneous
localization to the actual chart section ring. Neither the scalar equality
nor a section-ring differential basis is supplied as a hypothesis.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- The sections algebra induced by the actual projective structure morphism
uses precisely the geometric scalar map from the section-generation theorem.
In particular, no scalar action is transported through a chart equivalence. -/
theorem projectiveChart_sectionsAlgebra_algebraMap (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    algebraMap R Γ(space R N, standardOpen R N i) = standardChartScalar R N i := by
  rfl

/-- The canonical homogeneous-localization equivalence respects the actual
structural scalars on chart sections and the literal constant fractions. -/
theorem basicSectionRingEquiv_sectionsAlgebra (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).toRingHom.comp
        (algebraMap R Γ(space R N, standardOpen R N i)) =
      projectiveChartScalarMap R N i := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  apply RingHom.ext
  intro r
  change basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
      (standardChartScalar R N i r) =
    algebraMap (grading R N 0) (Away (grading R N) (X i)) (constants R N r)
  exact basicSectionRingEquiv_standardChartScalar R N i r

/-- The actual basic-open/localization equivalence, now over the original
coefficient ring and the actual structural section algebra. -/
def projectiveChartSectionAlgEquiv (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    letI := projectiveChartScalarAlgebra R N i
    Γ(space R N, standardOpen R N i) ≃ₐ[R] Away (grading R N) (X i) := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  letI := projectiveChartScalarAlgebra R N i
  refine
    { __ := basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
      commutes' := ?_ }
  intro r
  exact RingHom.congr_fun (basicSectionRingEquiv_sectionsAlgebra R N i) r

/-- The algebra equivalence sends each genuine coordinate section to its
literal homogeneous coordinate fraction. -/
theorem projectiveChartSectionAlgEquiv_coordinateSection
    (i j : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    letI := projectiveChartScalarAlgebra R N i
    projectiveChartSectionAlgEquiv R N i (coordinateSection R N i j) =
      coordinateFraction R N i j := by
  exact basicSectionRingEquiv_coordinateSection R N i j

/-- In the inverse direction the coordinate is the original structure-sheaf
section, rather than a newly selected representative. -/
theorem projectiveChartSectionAlgEquiv_symm_coordinateFraction
    (i j : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    letI := projectiveChartScalarAlgebra R N i
    (projectiveChartSectionAlgEquiv R N i).symm (coordinateFraction R N i j) =
      coordinateSection R N i j := by
  rfl

/-- The universal differentials of the N genuine chart coordinate sections
form a basis over the actual chart section ring, relative to its actual
structural `R`-algebra. -/
theorem coordinateSection_exists_baseKaehlerBasis (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    ∃ b : Module.Basis {j : Fin (N + 1) // j ≠ i}
        Γ(space R N, standardOpen R N i)
        (KaehlerDifferential R Γ(space R N, standardOpen R N i)),
      ∀ j, b j = KaehlerDifferential.D R Γ(space R N, standardOpen R N i)
        (coordinateSection R N i j.val) := by
  let S := Γ(space R N, standardOpen R N i)
  let A := Away (grading R N) (X i)
  letI : Algebra R S := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  letI : Algebra R A := projectiveChartScalarAlgebra R N i
  let e : A ≃ₐ[R] S := (projectiveChartSectionAlgEquiv R N i).symm
  obtain ⟨b, hb⟩ := projectiveCoordinateFraction_exists_baseKaehlerBasis R N i
  obtain ⟨c, hc⟩ := ArithCoh.Archimedean.exists_kaehlerBasis_of_algEquiv e
    (fun j : {j : Fin (N + 1) // j ≠ i} => coordinateFraction R N i j.val) b hb
  refine ⟨c, ?_⟩
  intro j
  rw [hc]
  change KaehlerDifferential.D R S
      ((projectiveChartSectionAlgEquiv R N i).symm (coordinateFraction R N i j.val)) = _
  rw [projectiveChartSectionAlgEquiv_symm_coordinateFraction]

end ArithCoh.Projective
