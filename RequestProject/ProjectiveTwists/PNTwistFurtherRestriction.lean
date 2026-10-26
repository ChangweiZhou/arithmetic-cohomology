module

public import RequestProject.ProjectiveTwists.PNTwistIntersection
public import RequestProject.ProjectiveTwists.PNTwistFurtherRestrictionCore

/-!
# Further basic-open restrictions and common triple-intersection frames

The restriction square below starts with an arbitrary section on a product basic
open. Thus it is stronger than coordinate-to-product compatibility. All its maps
are the actual sheaf restriction and the actual homogeneous-localization map.
The frame-independence theorem also works on any homogeneous basic open admitting
two coordinate factorizations, and therefore gives a common triple target.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.ProjectiveTwists

namespace ArithCoh.ProjectiveTwists

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

end ArithCoh.ProjectiveTwists

namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- One common section identification on the literal triple-product basic open. -/
abbrev PNTwist_tripleSections (n : ℤ) (i j k : Fin (N + 1)) :=
  PNTwist_productSections R N n i
    (SetLike.mul_mem_graded (coordinate_mem R N j) (coordinate_mem R N k))
    (mul_assoc (X i) (X j) (X k))

/-- An arbitrary section on a pairwise intersection restricts compatibly to the
canonical triple-intersection identification. -/
theorem PNTwist_tripleSections_res_pair (n : ℤ) (i j k : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) (X i * X j))) :
    PNTwist_tripleSections R N n i j k
      ((PNTwist R N n).presheaf.map
        (homOfLE (Proj.basicOpen_mono (grading R N) (X i * X j)
          ((X i * X j) * X k) ⟨X k, rfl⟩)).op s) =
    localizedDegreeRestriction (grading R N) (coordinate_mem R N k) rfl n
      (PNTwist_pairSections R N n i j s) :=
  PNTwist_productSections_restrict R N n i
    (coordinate_mem R N j) (coordinate_mem R N k) rfl rfl s

/-- The middle coordinate gives the same element in the same triple localization. -/
theorem PNTwist_tripleSections_middle (n : ℤ) (i j k : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) ((X i * X j) * X k))) :
    PNTwist_tripleSections R N n i j k s =
      PNTwist_productSections R N n j
        (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N k))
        (show (X i * X j) * X k = X j * (X i * X k) by ac_rfl) s :=
  PNTwist_productSections_independent R N n i j
    (SetLike.mul_mem_graded (coordinate_mem R N j) (coordinate_mem R N k))
    (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N k))
    (mul_assoc (X i) (X j) (X k)) (by ac_rfl) s

/-- The last coordinate gives the same element in the same triple localization. -/
theorem PNTwist_tripleSections_right (n : ℤ) (i j k : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) ((X i * X j) * X k))) :
    PNTwist_tripleSections R N n i j k s =
      PNTwist_productSections R N n k
        (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N j))
        (mul_comm (X i * X j) (X k)) s :=
  PNTwist_productSections_independent R N n i k
    (SetLike.mul_mem_graded (coordinate_mem R N j) (coordinate_mem R N k))
    (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N j))
    (mul_assoc (X i) (X j) (X k)) (mul_comm (X i * X j) (X k)) s

end ArithCoh.Projective
