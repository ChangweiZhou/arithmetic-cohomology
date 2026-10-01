module

public import RequestProject.ProjectiveTwists.PNTwistP1Comparison
public import RequestProject.ProjectiveTwists.PNTwistIntersection
public import RequestProject.Geometry.P1TwistSections

/-!
# The principal localization equivalence in the existing P1 coordinates

These comparisons use `PNTwist_sections` and `PNTwist_pairSections` themselves.
The targets are the genuine degree-n submodules of actual localizations; their
polynomial and Laurent coordinates are obtained by removing the actual frame.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.P1Geom
open ArithCoh.ProjectiveTwists
namespace ArithCoh.Projective
variable (R : Type) [CommRing R]

/-- Remove the actual X0^n frame, then use the established polynomial chart ring. -/
def PNTwistP1LocalizedZero (n : ℤ) :
    localizedDegree (grading R 1) (Submonoid.powers (X (0 : Fin 2))) n ≃+ Polynomial R :=
  (coordinateFrame (grading R 1) (X 0) (coordinate_mem R 1 0) n).symm.toAddEquiv.trans
    (chartEquiv (R := R) 0 1 zero_ne_one_fin2).toAddEquiv

/-- Remove the actual X1^n frame in the other coordinate localization. -/
def PNTwistP1LocalizedOne (n : ℤ) :
    localizedDegree (grading R 1) (Submonoid.powers (X (1 : Fin 2))) n ≃+ Polynomial R :=
  (coordinateFrame (grading R 1) (X 1) (coordinate_mem R 1 1) n).symm.toAddEquiv.trans
    (chartEquiv (R := R) 1 0 one_ne_zero_fin2).toAddEquiv

/-- Remove the actual X0^n frame in the common localization, then take Laurent coordinates. -/
def PNTwistP1LocalizedOverlap (n : ℤ) :
    localizedDegree (grading R 1) (Submonoid.powers (X (0 : Fin 2) * X 1)) n ≃+
      LaurentPolynomial R :=
  (coordinateFrameAtProduct (grading R 1) (coordinate_mem R 1 0)
    (coordinate_mem R 1 1) rfl n).symm.toAddEquiv.trans
      (overlapEquiv (R := R)).toAddEquiv

/-- Actual sheaf restriction along the equality between the intersection and product basic open. -/
def PNTwistP1OverlapRestrict (n : ℤ) :
    Γ(PNTwist R 1 n, U₀ R ⊓ U₁ R) →+
      Γ(PNTwist R 1 n, Proj.basicOpen (grading R 1) (X (0 : Fin 2) * X 1)) :=
  ((PNTwist R 1 n).presheaf.map (homOfLE (basicOpen_Xprod R).le).op).hom

/-- The principal chart-zero localization theorem commutes with the actual P1 sheaf isomorphism. -/
theorem PNTwist_sections_p1_zero (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R)) :
    PNTwistP1LocalizedZero R n (PNTwist_sections R 1 n 0 s) =
      twistSec₀ R n ((PNTwist_p1_iso R n).hom.app (U₀ R) s) := by
  change chartEquiv 0 1 zero_ne_one_fin2
    ((coordinateFrame (grading R 1) (X 0) (coordinate_mem R 1 0) n).symm
      ((coordinateFrame (grading R 1) (X 0) (coordinate_mem R 1 0) n)
        (twistSectionToAway R 1 n 0 (X 0) (coordinate_mem R 1 0) one_pos le_rfl s))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The principal chart-one localization theorem preserves the established second frame. -/
theorem PNTwist_sections_p1_one (n : ℤ) (s : Γ(PNTwist R 1 n, U₁ R)) :
    PNTwistP1LocalizedOne R n (PNTwist_sections R 1 n 1 s) =
      twistSec₁ R n ((PNTwist_p1_iso R n).hom.app (U₁ R) s) := by
  change chartEquiv 1 0 one_ne_zero_fin2
    ((coordinateFrame (grading R 1) (X 1) (coordinate_mem R 1 1) n).symm
      ((coordinateFrame (grading R 1) (X 1) (coordinate_mem R 1 1) n)
        (twistSectionToAway R 1 n 1 (X 1) (coordinate_mem R 1 1) one_pos le_rfl s))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The actual common-intersection localization theorem gives the original Laurent formula. -/
theorem PNTwist_sections_p1_overlap (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R ⊓ U₁ R)) :
    PNTwistP1LocalizedOverlap R n
      (PNTwist_pairSections R 1 n 0 1 (PNTwistP1OverlapRestrict R n s)) =
        twistSec₀₁ R n ((PNTwist_p1_iso R n).hom.app (U₀ R ⊓ U₁ R) s) := by
  change overlapEquiv
    ((coordinateFrameAtProduct (grading R 1) (coordinate_mem R 1 0)
      (coordinate_mem R 1 1) rfl n).symm
      ((coordinateFrameAtProduct (grading R 1) (coordinate_mem R 1 0)
        (coordinate_mem R 1 1) rfl n)
        (twistSectionToAway R 1 n 0 (X 0 * X 1)
          (SetLike.mul_mem_graded (coordinate_mem R 1 0) (coordinate_mem R 1 1))
          (by omega) (productBasicOpen_le R 1 0 rfl)
          (PNTwistP1OverlapRestrict R n s)))) = _
  rw [LinearEquiv.symm_apply_apply]
  change overlapEquiv (basicSectionRingEquiv R 1 (X (0 : Fin 2) * X 1)
    (SetLike.mul_mem_graded (coordinate_mem R 1 0) (coordinate_mem R 1 1)) (by omega)
    (twistChartSections R 1 n 0 _
      ((PNTwist R 1 n).presheaf.map (homOfLE (basicOpen_Xprod R).le).op s))) = _
  refine (congrArg (fun t : Γ(space R 1,
      Proj.basicOpen (grading R 1) (X (0 : Fin 2) * X 1)) =>
        overlapEquiv (basicSectionRingEquiv R 1 (X (0 : Fin 2) * X 1)
          (SetLike.mul_mem_graded (coordinate_mem R 1 0) (coordinate_mem R 1 1))
          (by omega) t))
      (twistChartSections_res R 1 n 0 inf_le_left (basicOpen_Xprod R).le s)).trans ?_
  rfl

/-- A conjunction of proved commuting statements, with no assumed comparison fields. -/
def PNTwistP1LocalizationAgreement (n : ℤ) : Prop :=
  (∀ s : Γ(PNTwist R 1 n, U₀ R),
    PNTwistP1LocalizedZero R n (PNTwist_sections R 1 n 0 s) =
      twistSec₀ R n ((PNTwist_p1_iso R n).hom.app (U₀ R) s)) ∧
  (∀ s : Γ(PNTwist R 1 n, U₁ R),
    PNTwistP1LocalizedOne R n (PNTwist_sections R 1 n 1 s) =
      twistSec₁ R n ((PNTwist_p1_iso R n).hom.app (U₁ R) s)) ∧
  (∀ s : Γ(PNTwist R 1 n, U₀ R ⊓ U₁ R),
    PNTwistP1LocalizedOverlap R n
      (PNTwist_pairSections R 1 n 0 1 (PNTwistP1OverlapRestrict R n s)) =
        twistSec₀₁ R n ((PNTwist_p1_iso R n).hom.app (U₀ R ⊓ U₁ R) s))

theorem PNTwist_p1_localization_agreement (n : ℤ) : PNTwistP1LocalizationAgreement R n :=
  ⟨PNTwist_sections_p1_zero R n, PNTwist_sections_p1_one R n, PNTwist_sections_p1_overlap R n⟩

theorem PNTwist_p1_localization_zero : PNTwistP1LocalizationAgreement R 0 :=
  PNTwist_p1_localization_agreement R 0

theorem PNTwist_p1_localization_neg_one : PNTwistP1LocalizationAgreement R (-1) :=
  PNTwist_p1_localization_agreement R (-1)

theorem PNTwist_p1_localization_neg_two : PNTwistP1LocalizationAgreement R (-2) :=
  PNTwist_p1_localization_agreement R (-2)

theorem PNTwist_p1_localization_one : PNTwistP1LocalizationAgreement R 1 :=
  PNTwist_p1_localization_agreement R 1

theorem PNTwist_p1_localization_two : PNTwistP1LocalizationAgreement R 2 :=
  PNTwist_p1_localization_agreement R 2

theorem PNTwist_p1_localization_neg_four : PNTwistP1LocalizationAgreement R (-4) :=
  PNTwist_p1_localization_agreement R (-4)

end ArithCoh.Projective
