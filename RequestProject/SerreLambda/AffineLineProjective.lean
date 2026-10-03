module
public import RequestProject.ClosedImmersion.AffineLineBundle
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-! Actual affine line-bundle sections are finite projective.
This supplies the local A-module input for the chosen-embedding tail argument,
from actual frames and localization; projectivity is not assumed. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
set_option maxHeartbeats 400000
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum
namespace ArithCoh.SerreLambda
open ArithCoh.Curves ArithCoh.ClosedImmersion
variable {R : CommRingCat.{u}} {L : (Spec R).Modules}
  {𝔘 : FiniteAffineCover (Spec R)}

/-- Actual frame-localized sections are flat and flatness descends over their cover. -/
theorem flat_sections_of_lineBundleAtlas (A : LineBundleAtlas L 𝔘) :
    Module.Flat R ((moduleSpecΓFunctor (R := R)).obj L) := by
  haveI : L.IsQuasicoherent := lineBundle_isQuasicoherent A
  have hloc : IsLocalizing (modulesSpecToSheaf.obj L) :=
    (isIso_fromTildeΓ_iff_isLocalizing L).mp inferInstance
  let T : Set R := {r | ∃ i, basicOpen r ≤ 𝔘.U i}
  have hcover : (⨆ r : T, basicOpen r.1) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨i, hi⟩ := (IsOpenCover.mk 𝔘.covers).exists_mem x
    obtain ⟨V, ⟨r, rfl⟩, hxr, hr⟩ :=
      Opens.isBasis_iff_nbhd.mp isBasis_basic_opens hi
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr⟩, hxr⟩
  have hT : Ideal.span T = ⊤ := by
    simpa only [Subtype.range_coe] using (iSup_basicOpen_eq_top_iff.mp hcover)
  let ρ (r : T) : op (⊤ : (Spec R).Opens) ⟶ op (basicOpen r.1) :=
    (homOfLE le_top).op
  let f (r : T) : ((moduleSpecΓFunctor (R := R)).obj L) →ₗ[R]
      ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1))) :=
    ((modulesSpecToSheaf.obj L).val.map (ρ r)).hom
  haveI (r : T) : IsLocalizedModule (Submonoid.powers r.1) (f r) := hloc r.1
  letI (r : T) : Module Γ(Spec R, basicOpen r.1)
      ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1))) :=
    inferInstanceAs (Module Γ(Spec R, basicOpen r.1) Γ(L, basicOpen r.1))
  letI (r : T) : IsScalarTower R Γ(Spec R, basicOpen r.1)
      ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1))) :=
    inferInstanceAs (IsScalarTower R Γ(Spec R, basicOpen r.1) Γ(L, basicOpen r.1))
  apply Module.flat_of_isLocalized_span (R := R) R
    ((moduleSpecΓFunctor (R := R)).obj L) T hT
    (fun r ↦ ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1)))) f
  intro r
  obtain ⟨i, hi⟩ := r.2
  haveI : Module.Flat Γ(Spec R, basicOpen r.1)
      ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1))) :=
    Module.Flat.of_linearEquiv ((A i).e (basicOpen r.1) hi)
  haveI : Module.Flat R Γ(Spec R, basicOpen r.1) :=
    IsLocalization.flat Γ(Spec R, basicOpen r.1) (Submonoid.powers r.1)
  exact Module.Flat.trans R Γ(Spec R, basicOpen r.1) _

/-- Actual sections of an invertible sheaf over a Noetherian affine scheme
are finite projective, using the existing finite-presentation theorem. -/
theorem projective_sections_of_lineBundleAtlas [IsNoetherianRing R]
    (A : LineBundleAtlas L 𝔘) :
    Module.Projective R ((moduleSpecΓFunctor (R := R)).obj L) := by
  haveI := finitePresentation_sections_of_lineBundleAtlas A
  haveI := flat_sections_of_lineBundleAtlas A
  exact Module.Flat.projective_of_finitePresentation

end ArithCoh.SerreLambda
