import RequestProject.Archimedean.AffinePointRestriction

/-! Canonical section-ring actions on the complex residue field of a genuine
complex point. Scalar towers under open restriction come from the actual
point factorization, not compatibility assumptions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

def pointSectionAlgHom (U : X.Opens) (hU : IsAffineOpen U) (q : AffineSchemePoint f U) :
    letI := affineSectionAlgebra f U
    Γ(X, U) →ₐ[ℂ] ℂ :=
  letI := affineSectionAlgebra f U
  (toAffineComplexPoint f hU q).toAlgHom

def pointSectionAlgebra (U : X.Opens) (hU : IsAffineOpen U) (q : AffineSchemePoint f U) :
    Algebra Γ(X, U) ℂ :=
  letI := affineSectionAlgebra f U
  (pointSectionAlgHom f U hU q).toRingHom.toAlgebra

theorem pointSectionAlgebra_scalarTower (U : X.Opens) (hU : IsAffineOpen U)
    (q : AffineSchemePoint f U) :
    letI := affineSectionAlgebra f U
    letI := pointSectionAlgebra f U hU q
    IsScalarTower ℂ Γ(X, U) ℂ := by
  letI := affineSectionAlgebra f U
  letI := pointSectionAlgebra f U hU q
  exact IsScalarTower.of_algebraMap_eq fun c => ((pointSectionAlgHom f U hU q).commutes c).symm

def sectionRestrictionAlgHom {U V : X.Opens} (e : V ≤ U) :
    letI := affineSectionAlgebra f U
    letI := affineSectionAlgebra f V
    Γ(X, U) →ₐ[ℂ] Γ(X, V) :=
  letI := affineSectionAlgebra f U
  letI := affineSectionAlgebra f V
  { toRingHom := (affineSectionRestriction e).hom
    commutes' c := congrArg (fun φ => φ.hom c) (affineSectionScalarMap_restrict f e) }

theorem pointSectionAlgHom_restrict {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ U) (q : AffineSchemePoint f V) :
    letI := affineSectionAlgebra f U
    letI := affineSectionAlgebra f V
    pointSectionAlgHom f U hU (mapOfLE f e q) =
      (pointSectionAlgHom f V hV q).comp (sectionRestrictionAlgHom f e) := by
  letI := affineSectionAlgebra f U
  letI := affineSectionAlgebra f V
  ext a
  change toAffineComplexPoint f hU (mapOfLE f e q) a =
    toAffineComplexPoint f hV q ((affineSectionRestriction e).hom a)
  rw [toAffineComplexPoint_apply, toAffineComplexPoint_apply, sectionEvaluation_mapOfLE]

theorem pointSectionAlgebra_restrictionTower {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ U) (q : AffineSchemePoint f V) :
    letI := affineSectionAlgebra f U
    letI := affineSectionAlgebra f V
    letI : Algebra Γ(X, U) Γ(X, V) := (sectionRestrictionAlgHom f e).toRingHom.toAlgebra
    letI := pointSectionAlgebra f U hU (mapOfLE f e q)
    letI := pointSectionAlgebra f V hV q
    IsScalarTower Γ(X, U) Γ(X, V) ℂ := by
  letI := affineSectionAlgebra f U
  letI := affineSectionAlgebra f V
  letI : Algebra Γ(X, U) Γ(X, V) := (sectionRestrictionAlgHom f e).toRingHom.toAlgebra
  letI := pointSectionAlgebra f U hU (mapOfLE f e q)
  letI := pointSectionAlgebra f V hV q
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact congrArg (fun φ : Γ(X, U) →ₐ[ℂ] ℂ => φ a) (pointSectionAlgHom_restrict f hU hV e q)

end ArithCoh.Jorgenson.OmegaAdjKaehler
