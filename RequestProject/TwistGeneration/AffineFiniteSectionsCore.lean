module

public import RequestProject.TwistGeneration.LocalFinitePresentationCore
public import RequestProject.ClosedImmersion.AffineOpenSectionsCore
public import Mathlib.RingTheory.Localization.Finiteness

/-! Finite actual affine section modules from Mathlib's sheaf finite-presentation predicate. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
set_option maxHeartbeats 400000
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

local instance affineFiniteSectionsHasSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.TwistGeneration

/-- A genuine finite presentation on an affine open makes its actual sections finite. -/
theorem finite_sections_of_affineOpenPresentation {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U)
    (P : SheafOfModules.Presentation.{u} (M.restrict U.ι)) [P.IsFinite] :
    Module.Finite Γ(X, U) Γ(M, U) := by
  let Q := Scheme.Modules.presentationRestrict hU.isoSpec.inv P
  haveI : Q.IsFinite := inferInstance
  haveI : Module.Finite Γ(X, U)
      ((moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((M.restrict U.ι).restrict hU.isoSpec.inv)) :=
    ArithCoh.ClosedImmersion.finite_sections_of_presentation _ Q
  exact Module.Finite.equiv
    (ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso M U hU).toLinearEquiv

variable {R : CommRingCat.{u}}

/-- Finite presentation of the actual sheaf implies finiteness of its actual affine
section module. The proof refines its finite local presentations to basic opens and
uses genuine module localization descent. -/
theorem finite_sections_of_isFinitePresentation (M : (Spec R).Modules)
    [M.IsFinitePresentation] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  obtain ⟨ι, U, P, cov, hU, hP⟩ := exists_isOpenCover_finitePresentation M
  haveI (i : ι) : (P i).IsFinite := hP i
  haveI : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  have hloc : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  let T : Set R := {r | ∃ i, basicOpen r ≤ U i}
  have hcover : (⨆ r : T, basicOpen r.1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := cov.exists_mem x
    obtain ⟨_, ⟨r, rfl⟩, hxr, hr⟩ :=
      Opens.isBasis_iff_nbhd.mp isBasis_basic_opens hi
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr⟩, hxr⟩
  have hT : Ideal.span T = ⊤ := by
    simpa only [Subtype.range_coe] using (iSup_basicOpen_eq_top_iff.mp hcover)
  let ρ (r : T) : op (⊤ : (Spec R).Opens) ⟶ op (basicOpen r.1) := (homOfLE le_top).op
  let f (r : T) : ((moduleSpecΓFunctor (R := R)).obj M) →ₗ[R]
      ((modulesSpecToSheaf.obj M).val.obj (op (basicOpen r.1))) :=
    ((modulesSpecToSheaf.obj M).val.map (ρ r)).hom
  haveI (r : T) : IsLocalizedModule (Submonoid.powers r.1) (f r) := hloc r.1
  letI (r : T) : Module Γ(Spec R, basicOpen r.1)
      ((modulesSpecToSheaf.obj M).val.obj (op (basicOpen r.1))) :=
    inferInstanceAs (Module Γ(Spec R, basicOpen r.1) Γ(M, basicOpen r.1))
  letI (r : T) : IsScalarTower R Γ(Spec R, basicOpen r.1)
      ((modulesSpecToSheaf.obj M).val.obj (op (basicOpen r.1))) :=
    inferInstanceAs (IsScalarTower R Γ(Spec R, basicOpen r.1) Γ(M, basicOpen r.1))
  apply Module.Finite.of_localizationSpan' (R := R)
    (M := ((moduleSpecΓFunctor (R := R)).obj M)) T hT
    (Mₚ := fun r ↦ ((modulesSpecToSheaf.obj M).val.obj (op (basicOpen r.1))))
    (Rₚ := fun r ↦ Γ(Spec R, basicOpen r.1)) f
  intro r
  obtain ⟨i, hi⟩ := r.2
  let Q := presentationOnSmallerOpen M hi (P i)
  haveI : Q.IsFinite := inferInstance
  exact finite_sections_of_affineOpenPresentation M (basicOpen r.1)
    (IsAffineOpen.Spec_basicOpen r.1) Q

/-- Noetherianity converts these actual finite affine sections into a finitely presented module. -/
theorem finitePresentation_sections_of_isFinitePresentation [IsNoetherianRing R]
    (M : (Spec R).Modules) [M.IsFinitePresentation] :
    Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj M) := by
  haveI := finite_sections_of_isFinitePresentation M
  exact Module.finitePresentation_of_finite R _

end ArithCoh.TwistGeneration
