module

public import RequestProject.ProjectiveTwists.PNTwistSections
public import RequestProject.ProjectiveTwists.CoordinateOverlap

/-!
# One canonical section identification on pairwise coordinate intersections

Both coordinate charts map into the same actual degree-n localization at
`X_i * X_j`; the section identification is independent of the two frames, and
both actual sheaf restrictions commute with this identification.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.ProjectiveTwists
namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The two coordinate frames produce literally the SAME element of the actual degree-n
localization. This is the essential overlap independence theorem. -/
theorem PNTwist_pairSections_independent (n : ℤ) (i j : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) (X (R := R) i * X (R := R) j))) :
    PNTwist_productSections R N n i (coordinate_mem R N j) rfl s =
      PNTwist_productSections R N n j (coordinate_mem R N i) (mul_comm (X (R := R) i) (X (R := R) j)) s := by
  have hc := congrArg (pairSectionRingEquiv R N i j)
    (PNTwist_transition R N n i j (pairBasicOpen_eq R N i j).le s)
  rw [map_mul, pairSectionRingEquiv_ratio_power] at hc
  have hu := congrArg Units.val (pairFrame_mul_ratio R N n i j)
  apply Subtype.ext
  change (↑(coordinatePowerAtProduct (f := X (R := R) i) (g := X (R := R) j) rfl n) :
      Localization.Away (X (R := R) i * X (R := R) j)) *
        (pairSectionRingEquiv R N i j (twistChartSections R N n i _ s)).val =
    (↑(coordinatePowerAtProduct (f := X (R := R) j) (g := X (R := R) i) (mul_comm (X (R := R) i) (X (R := R) j)) n) :
      Localization.Away (X (R := R) i * X (R := R) j)) *
        (pairSectionRingEquiv R N i j (twistChartSections R N n j _ s)).val
  rw [hc, HomogeneousLocalization.val_mul, ← mul_assoc]
  change (↑(coordinatePowerAtProduct (f := X (R := R) i) (g := X (R := R) j) rfl n) :
      Localization.Away (X (R := R) i * X (R := R) j)) *
        (↑(pairRatioUnit R N i j ^ n) : Away (grading R N) (X (R := R) i * X (R := R) j)).val * _ = _
  change (↑(coordinatePowerAtProduct (f := X (R := R) i) (g := X (R := R) j) rfl n) :
      Localization.Away (X (R := R) i * X (R := R) j)) *
        (↑(pairRatioUnit R N i j ^ n) : Away (grading R N) (X (R := R) i * X (R := R) j)).val =
      ↑(coordinatePowerAtProduct (f := X (R := R) j) (g := X (R := R) i) (mul_comm (X (R := R) i) (X (R := R) j)) n) at hu
  rw [hu]

/-- One canonical identification on the pairwise intersection, using either frame by
`PNTwist_pairSections_independent`. -/
abbrev PNTwist_pairSections (n : ℤ) (i j : Fin (N + 1)) :=
  PNTwist_productSections R N n i (coordinate_mem R N j) rfl

/-- The left coordinate restriction commutes with the canonical intersection identification. -/
theorem PNTwist_pairSections_res_left (n : ℤ) (i j : Fin (N + 1))
    (s : Γ(PNTwist R N n, standardOpen R N i)) :
    PNTwist_pairSections R N n i j
      ((PNTwist R N n).presheaf.map
        (homOfLE (productBasicOpen_le R N i (g := X (R := R) j) rfl)).op s) =
      localizedDegreeRestriction (grading R N) (coordinate_mem R N j) rfl n
        (PNTwist_sections R N n i s) :=
  PNTwist_sections_restrict R N n i (coordinate_mem R N j) rfl s

/-- The right coordinate restriction commutes with the SAME canonical intersection
identification and its SAME target module. -/
theorem PNTwist_pairSections_res_right (n : ℤ) (i j : Fin (N + 1))
    (s : Γ(PNTwist R N n, standardOpen R N j)) :
    PNTwist_pairSections R N n i j
      ((PNTwist R N n).presheaf.map
        (homOfLE (productBasicOpen_le R N j (mul_comm (X (R := R) i) (X (R := R) j)))).op s) =
      localizedDegreeRestriction (grading R N) (coordinate_mem R N i) (mul_comm (X (R := R) i) (X (R := R) j)) n
        (PNTwist_sections R N n j s) := by
  rw [PNTwist_pairSections, PNTwist_pairSections_independent]
  exact PNTwist_sections_restrict R N n j (coordinate_mem R N i) (mul_comm (X (R := R) i) (X (R := R) j)) s

end ArithCoh.Projective
