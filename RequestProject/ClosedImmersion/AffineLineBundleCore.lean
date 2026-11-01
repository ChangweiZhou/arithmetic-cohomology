module

public import RequestProject.ClosedImmersion.AffineQuasicoherent
public import RequestProject.ClosedImmersion.LineBundleCoherenceCore
public import Mathlib.RingTheory.Localization.Finiteness

/-! Actual finite affine section modules of invertible sheaves.
Finiteness is deduced from local frames, the canonical affine tilde comparison,
and localization descent. No section-finiteness hypothesis is used. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
set_option maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

local instance (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) (V : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over V) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {R : CommRingCat.{u}} {L : (Spec R).Modules}
  {𝔘 : FiniteAffineCover (Spec R)}

/-- The actual affine global section module of an invertible sheaf is finite. -/
theorem finite_sections_of_lineBundleAtlas (A : LineBundleAtlas L 𝔘) :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj L) := by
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
  apply Module.Finite.of_localizationSpan' (R := R)
    (M := ((moduleSpecΓFunctor (R := R)).obj L)) T hT
    (Mₚ := fun r ↦ ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1))))
    (Rₚ := fun r ↦ Γ(Spec R, basicOpen r.1)) f
  intro r
  obtain ⟨i, hi⟩ := r.2
  exact Module.Finite.equiv (R := Γ(Spec R, basicOpen r.1))
    (M := Γ(Spec R, basicOpen r.1))
    (N := ((modulesSpecToSheaf.obj L).val.obj (op (basicOpen r.1))))
    ((A i).e (basicOpen r.1) hi).symm

/-- Noetherian affine targets turn the actual finite section module into an FP module. -/
theorem finitePresentation_sections_of_lineBundleAtlas [IsNoetherianRing R]
    (A : LineBundleAtlas L 𝔘) :
    Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj L) := by
  haveI := finite_sections_of_lineBundleAtlas A
  exact Module.finitePresentation_of_finite R _

end ArithCoh.ClosedImmersion
