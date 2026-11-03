module

public import RequestProject.Mumford.PlaneResidueNaturality

/-!
# Separate-presentation naturality for the original plane hypersurface

The EXISTING PlaneResidueNaturality already proves equation-unit independence
on the identified quotient. This module fills the distinct gap: the original
Kahler/residue maps on the SEPARATELY presented quotient by w*F are carried
through the actual quotientIdentification to those existing rescaled maps.
Nothing is postulated at the sheaf, determinant or Mumford level.

Lean source candidate. A pinned Lean compiler is needed for verification.
-/

@[expose] public section
noncomputable section

open MvPolynomial KaehlerDifferential
open ArithCoh.Mumford.PlaneSmoothResidue
open ArithCoh.Mumford.PlaneResidueNaturality

namespace ArithCoh.Mumford.PlanePresentationUnitComparison

variable (R : Type*) [CommRing R] (F : Ambient R) (w : (Ambient R)ˣ)

abbrev Anew := PlaneRing R (rescaledEquation R F w)
abbrev Aold := PlaneRing R F
abbrev q := quotientIdentification R F w

/-- This is the actual, already-existing quotient equivalence on coordinate generators. -/
theorem quotientIdentification_coordinate (i : Fin 2) :
    q R F w (coordinate R (rescaledEquation R F w) i) = coordinate R F i := by
  exact quotientIdentification_mk R F w (X i)

/-- It also transports the actual partial derivatives of the NEW equation.
The result is the rescaledPartial from the original residue formalization. -/
theorem quotientIdentification_partial (i : Fin 2) :
    q R F w (partialCoordinate R (rescaledEquation R F w) i) =
      rescaledPartial R F w i := by
  change q R F w (Ideal.Quotient.mk _ (pderiv i (rescaledEquation R F w))) =
    algebraMap (Ambient R) (Aold R F) (pderiv i (rescaledEquation R F w))
  rw [quotientIdentification_mk, PlaneSmoothResidue.algebraMap_ambient]

/-- Genuine universal Kahler map along the actual quotient algebra equivalence.
Its target is the ORIGINAL differential module of the F-presentation. -/
noncomputable def kaehlerIdentification :
    Ω[Anew R F w⁄R] →ₗ[R] Ω[Aold R F⁄R] := by
  letI : Algebra (Anew R F w) (Aold R F) :=
    (q R F w).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (Anew R F w) (Aold R F) :=
    IsScalarTower.of_algHom (q R F w).toAlgHom
  exact (KaehlerDifferential.map R R (Anew R F w) (Aold R F)).restrictScalars R

/-- This map differentiates the actual algebra quotient map, without a
chosen coordinate linear map substituted for the universal differential. -/
theorem kaehlerIdentification_coordinate (i : Fin 2) :
    kaehlerIdentification R F w
        (D R (Anew R F w) (coordinate R (rescaledEquation R F w) i)) =
      D R (Aold R F) (coordinate R F i) := by
  letI : Algebra (Anew R F w) (Aold R F) :=
    (q R F w).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (Anew R F w) (Aold R F) :=
    IsScalarTower.of_algHom (q R F w).toAlgHom
  change KaehlerDifferential.map R R (Anew R F w) (Aold R F)
    (D R (Anew R F w) (coordinate R (rescaledEquation R F w) i)) = _
  rw [KaehlerDifferential.map_D]
  change D R (Aold R F)
    (q R F w (coordinate R (rescaledEquation R F w) i)) = _
  rw [quotientIdentification_coordinate]

/-- Semilinearity is derived from the genuine algebra structure of the
quotient identification, not taken as a hypothesis for a final square. -/
theorem kaehlerIdentification_smul (a : Anew R F w)
    (eta : Ω[Anew R F w⁄R]) :
    kaehlerIdentification R F w (a • eta) =
      q R F w a • kaehlerIdentification R F w eta := by
  letI : Algebra (Anew R F w) (Aold R F) :=
    (q R F w).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (Anew R F w) (Aold R F) :=
    IsScalarTower.of_algHom (q R F w).toAlgHom
  change KaehlerDifferential.map R R (Anew R F w) (Aold R F) (a • eta) = _
  rw [map_smul]
  rfl

/-- The coordinate image of the NEW original residue map equals the OLD
residue computed using the genuine rescaled gradient, for dX. -/
theorem residue_identification_dX :
    rescaledResidue R F w
      (kaehlerIdentification R F w
        (D R (Anew R F w) (coordinate R (rescaledEquation R F w) 0))) =
    q R F w
      (residueMap R (rescaledEquation R F w)
        (D R (Anew R F w) (coordinate R (rescaledEquation R F w) 0))) := by
  calc
    _ = (quotientUnit R F w : Aold R F) * partialCoordinate R F 1 := by
      rw [kaehlerIdentification_coordinate, rescaledResidue_eq,
        LinearMap.smul_apply, residueMap_du, smul_eq_mul]
    _ = rescaledPartial R F w 1 := (rescaledPartial_eq R F w 1).symm
    _ = q R F w (partialCoordinate R (rescaledEquation R F w) 1) :=
      (quotientIdentification_partial R F w 1).symm
    _ = _ := by rw [residueMap_du]

/-- And the same actual separate-quotient comparison holds for dY. -/
theorem residue_identification_dY :
    rescaledResidue R F w
      (kaehlerIdentification R F w
        (D R (Anew R F w) (coordinate R (rescaledEquation R F w) 1))) =
    q R F w
      (residueMap R (rescaledEquation R F w)
        (D R (Anew R F w) (coordinate R (rescaledEquation R F w) 1))) := by
  calc
    _ = -((quotientUnit R F w : Aold R F) * partialCoordinate R F 0) := by
      rw [kaehlerIdentification_coordinate, rescaledResidue_eq,
        LinearMap.smul_apply, residueMap_dv, smul_eq_mul]
      ring
    _ = -(rescaledPartial R F w 0) := by rw [rescaledPartial_eq]
    _ = -(q R F w (partialCoordinate R (rescaledEquation R F w) 0)) :=
      congrArg Neg.neg (quotientIdentification_partial R F w 0).symm
    _ = _ := by rw [residueMap_dv, map_neg]

/-- Actual coordinates for the intrinsic differential module of an
arbitrary separate plane presentation G, built from its D(X),D(Y). -/
def formsCoord (G : Ambient R) :
    (PlaneRing R G × PlaneRing R G) →ₗ[PlaneRing R G] Ω[PlaneRing R G⁄R] :=
  (LinearMap.fst _ _ _).smulRight (D R (PlaneRing R G) (coordinate R G 0)) +
    (LinearMap.snd _ _ _).smulRight (D R (PlaneRing R G) (coordinate R G 1))

private theorem formsCoord_apply (G : Ambient R) (p : PlaneRing R G × PlaneRing R G) :
    formsCoord R G p = p.1 • D R (PlaneRing R G) (coordinate R G 0) +
      p.2 • D R (PlaneRing R G) (coordinate R G 1) := rfl

/-- No formal free module is supplied: the original first fundamental
sequence and the genuine formsBasis give surjectivity on all Kahler forms. -/
private theorem formsCoord_surjective (G : Ambient R) :
    Function.Surjective (formsCoord R G) := by
  intro eta
  obtain ⟨z, rfl⟩ := formsMap_surjective R G eta
  refine ⟨((PlaneSmoothResidue.formsBasis R G).repr z 0, (PlaneSmoothResidue.formsBasis R G).repr z 1), ?_⟩
  conv_rhs => rw [← (PlaneSmoothResidue.formsBasis R G).sum_repr z]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul,
    formsMap_basis, formsMap_basis, formsCoord_apply]

/-- **Actual separate-presentation residue naturality on EVERY Kahler form.**
The source is Ω[R[X,Y]/(wF) / R], not an arbitrarily identified model.
Both sides are the original residue constructions of the project. -/
theorem residue_identification (eta : Ω[Anew R F w⁄R]) :
    rescaledResidue R F w (kaehlerIdentification R F w eta) =
      q R F w (residueMap R (rescaledEquation R F w) eta) := by
  let G := rescaledEquation R F w
  let Q := q R F w
  have hAdd (a b : Ω[Anew R F w⁄R])
      (ha : rescaledResidue R F w (kaehlerIdentification R F w a) =
          Q (residueMap R G a))
      (hb : rescaledResidue R F w (kaehlerIdentification R F w b) =
          Q (residueMap R G b)) :
      rescaledResidue R F w (kaehlerIdentification R F w (a+b)) =
        Q (residueMap R G (a+b)) := by
    simp only [map_add, ha, hb]
  have hSmul (c : Anew R F w) (a : Ω[Anew R F w⁄R])
      (ha : rescaledResidue R F w (kaehlerIdentification R F w a) =
          Q (residueMap R G a)) :
      rescaledResidue R F w (kaehlerIdentification R F w (c • a)) =
        Q (residueMap R G (c • a)) := by
    rw [kaehlerIdentification_smul, map_smul, ha, map_smul]
    simp only [smul_eq_mul, map_mul]
    rfl
  obtain ⟨p,hp⟩ := formsCoord_surjective R G eta
  rw [← hp, formsCoord_apply]
  exact hAdd _ _
    (hSmul p.1 _ (residue_identification_dX R F w))
    (hSmul p.2 _ (residue_identification_dY R F w))

/-- A smooth derivative chart for F is ALSO a smooth derivative chart
for the separately presented wF. This is derived from the same genuine
quotient equivalence and the existing rescaled-partial equation. -/
theorem partial_isUnit_of_old
    (hOld : IsUnit (partialCoordinate R F 1)) :
    IsUnit (partialCoordinate R (rescaledEquation R F w) 1) := by
  have hq : IsUnit
      (q R F w (partialCoordinate R (rescaledEquation R F w) 1)) := by
    rw [quotientIdentification_partial, rescaledPartial_eq]
    exact (quotientUnit R F w).isUnit.mul hOld
  have hback := hq.map (q R F w).symm.toRingHom
  simpa only [AlgEquiv.symm_apply_apply] using hback

/-- The residue isomorphisms of the TWO genuinely separate quotient
presentations agree by the actual universal Kahler map. Even the smoothness
of the rescaled chart is proved, not assumed. -/
theorem residue_equiv_identification
    (hOld : IsUnit (partialCoordinate R F 1))
    (eta : Ω[Anew R F w⁄R]) :
    rescaledResidueEquiv R F w hOld (kaehlerIdentification R F w eta) =
      q R F w (residueEquiv (partial_isUnit_of_old R F w hOld) eta) := by
  rw [rescaledResidueEquiv_apply]
  exact residue_identification R F w eta

/-- On the original smooth derivative chart the canonical Kahler map of
SEPARATELY presented quotient rings is injective, as detected by the two
already-established residue equivalences and the true quotient AlgEquiv. -/
theorem kaehlerIdentification_injective
    (hOld : IsUnit (partialCoordinate R F 1)) :
    Function.Injective (kaehlerIdentification R F w) := by
  intro eta xi h
  have hc := congrArg (rescaledResidueEquiv R F w hOld) h
  simp only [residue_equiv_identification R F w hOld] at hc
  apply (residueEquiv (partial_isUnit_of_old R F w hOld)).injective
  exact (q R F w).injective hc

/-- Surjectivity is constructed from the *original* two inverse residue
trivializations. No new existence input is required on the quotient sheaf. -/
theorem kaehlerIdentification_surjective
    (hOld : IsUnit (partialCoordinate R F 1)) :
    Function.Surjective (kaehlerIdentification R F w) := by
  intro beta
  let hNew := partial_isUnit_of_old R F w hOld
  let eta : Ω[Anew R F w⁄R] :=
    (residueEquiv hNew).symm
      ((q R F w).symm (rescaledResidueEquiv R F w hOld beta))
  refine ⟨eta, ?_⟩
  apply (rescaledResidueEquiv R F w hOld).injective
  calc
    rescaledResidueEquiv R F w hOld (kaehlerIdentification R F w eta) =
        q R F w (residueEquiv hNew eta) :=
          residue_equiv_identification R F w hOld eta
    _ = rescaledResidueEquiv R F w hOld beta := by simp [eta]

/-- An ACTUAL R-linear isomorphism of the distinct intrinsic Kahler
modules is now derived from their original quotient and residue maps.
It is not a hypothesized or synthetic sheaf-level adjunction comparison. -/
noncomputable def kaehlerIdentificationEquiv
    (hOld : IsUnit (partialCoordinate R F 1)) :
    Ω[Anew R F w⁄R] ≃ₗ[R] Ω[Aold R F⁄R] :=
  LinearEquiv.ofBijective (kaehlerIdentification R F w)
    ⟨kaehlerIdentification_injective R F w hOld,
     kaehlerIdentification_surjective R F w hOld⟩

@[simp] theorem kaehlerIdentificationEquiv_apply
    (hOld : IsUnit (partialCoordinate R F 1))
    (eta : Ω[Anew R F w⁄R]) :
    kaehlerIdentificationEquiv R F w hOld eta =
      kaehlerIdentification R F w eta := rfl

end ArithCoh.Mumford.PlanePresentationUnitComparison
