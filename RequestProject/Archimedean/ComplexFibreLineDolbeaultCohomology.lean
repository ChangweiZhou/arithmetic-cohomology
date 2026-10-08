module

public import RequestProject.Archimedean.ComplexFibreGradedLineDolbeault
public import RequestProject.Archimedean.ComplexFibreLineDbarKernel
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Algebraic cohomology of the actual line Dolbeault complex

The ordinary homology objects of the constructed cochain complex are
identified with the actual degree-zero kernel and the full degree-one
quotient by the image of the actual global dbar map. The degree-zero kernel
is also identified with the checked holomorphic coefficient subspace.

Every degree-one form has a class. That class is zero precisely when the
form is the derivative of a smooth line section; two classes are equal
precisely when their difference is such a derivative. No surjectivity of
dbar, vanishing of this quotient, comparison with algebraic sheaf cohomology,
finite-dimensionality, or topology on cohomology is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- Degree zero cohomology is the kernel of the actual degree-zero line
Dolbeault map, using the standard homology object of the cochain complex. -/
def complexFibreLineDolbeaultH0IsoKernel :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 ≅
      ModuleCat.of ℂ (LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)) := by
  let D := complexFibreLineDolbeaultComplex C σ hSmooth L
  exact D.isoHomologyπ₀.symm ≪≫
    D.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (D.sc' 0 0 1).moduleCatCyclesIso ≪≫ eqToIso (by
      change ModuleCat.of ℂ (LinearMap.ker
        ((complexFibreLineDolbeaultComplex C σ hSmooth L).d 0 1).hom) = _
      rw [complexFibreLineDolbeaultComplex_d_zero_one]
      rfl)

/-- The degree-zero homology object consists of the intrinsic holomorphic
line coefficients, by the proved analytic characterization of dbar's kernel. -/
def complexFibreLineDolbeaultH0IsoHolomorphic :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 ≅
      ModuleCat.of ℂ (complexFibreHolomorphicLineZeroSubmodule C σ hSmooth L) :=
  complexFibreLineDolbeaultH0IsoKernel C σ hSmooth L ≪≫ eqToIso (by
    rw [complexFibreHolomorphicLineZeroSubmodule_eq_ker])

/-- The full algebraic quotient of actual smooth one-forms by derivatives
of actual smooth line sections. No closure or further quotient is taken. -/
abbrev ComplexFibreLineDolbeaultH1Quotient : Type :=
  ((complexFibreLineDolbeaultComplex C σ hSmooth L).X 1) ⧸
    LinearMap.range ((complexFibreLineDolbeaultComplex C σ hSmooth L).d 0 1).hom

/-- Degree one cohomology is the full cokernel of the actual line dbar map.
The outgoing differential is zero by the checked geometric two-form theorem. -/
def complexFibreLineDolbeaultH1IsoCokernel :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 ≅
      ModuleCat.of ℂ (ComplexFibreLineDolbeaultH1Quotient C σ hSmooth L) := by
  let D := complexFibreLineDolbeaultComplex C σ hSmooth L
  have hd : D.d 1 2 = 0 := by
    rw [complexFibreLineDolbeaultComplex_d_one_two, complexFibreGlobalLine01Dbar_eq_zero]
    rfl
  exact D.isoHomologyι 1 2 (by simp) hd ≪≫
    D.opcyclesIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    (D.sc' 0 1 2).moduleCatOpcyclesIso

/-- The cohomology class of an actual degree-one form, in the standard
homology object, transported from the full quotient by actual derivatives. -/
def complexFibreLineDolbeaultH1Class :
    (complexFibreSmoothLineOneSubmodule C σ hSmooth L) →ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (complexFibreLineDolbeaultH1IsoCokernel C σ hSmooth L).inv.hom.comp
    (LinearMap.range ((complexFibreLineDolbeaultComplex C σ hSmooth L).d 0 1).hom).mkQ

/-- Every cohomology class has a representative among the actual smooth
line-valued one-forms. -/
theorem complexFibreLineDolbeaultH1Class_surjective :
    Function.Surjective (complexFibreLineDolbeaultH1Class C σ hSmooth L) :=
  ((ModuleCat.epi_iff_surjective
    (complexFibreLineDolbeaultH1IsoCokernel C σ hSmooth L).inv).mp inferInstance).comp
      (Submodule.mkQ_surjective _)

/-- A degree-one class is zero precisely when the supplied form is the
actual global derivative of some smooth line coefficient family. -/
theorem complexFibreLineDolbeaultH1Class_eq_zero_iff
    (form : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :
    complexFibreLineDolbeaultH1Class C σ hSmooth L form = 0 ↔
      ∃ f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L,
        complexFibreGlobalLineDbar C σ hSmooth L f = form := by
  let e := complexFibreLineDolbeaultH1IsoCokernel C σ hSmooth L
  let q := (LinearMap.range ((complexFibreLineDolbeaultComplex C σ hSmooth L).d 0 1).hom).mkQ
  have hinj : Function.Injective e.inv :=
    (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  change e.inv (q form) = 0 ↔ _
  constructor
  · intro h
    have hq : q form = 0 := hinj (by simpa using h)
    rcases (Submodule.Quotient.mk_eq_zero _).mp hq with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    simpa only [complexFibreLineDolbeaultComplex_d_zero_one, ModuleCat.hom_ofHom] using hf
  · rintro ⟨f, hf⟩
    have hr : form ∈ LinearMap.range
        ((complexFibreLineDolbeaultComplex C σ hSmooth L).d 0 1).hom := by
      refine ⟨f, ?_⟩
      simpa only [complexFibreLineDolbeaultComplex_d_zero_one, ModuleCat.hom_ofHom] using hf
    have hq : q form = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hr
    rw [hq, map_zero]

/-- Equality of actual cohomology classes keeps exactly the full relation
of differing by the derivative of a smooth line section. -/
theorem complexFibreLineDolbeaultH1Class_eq_iff
    (form other : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :
    complexFibreLineDolbeaultH1Class C σ hSmooth L form =
        complexFibreLineDolbeaultH1Class C σ hSmooth L other ↔
      ∃ f : complexFibreSmoothLineZeroSubmodule C σ hSmooth L,
        complexFibreGlobalLineDbar C σ hSmooth L f = form - other := by
  rw [← sub_eq_zero, ← map_sub, complexFibreLineDolbeaultH1Class_eq_zero_iff]

/-- All cohomology objects in degrees at least two vanish because the
actual corresponding cochain objects were proved zero. -/
theorem complexFibreLineDolbeaultCohomology_isZero (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology (n + 2)) := by
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  exact CategoryTheory.ShortComplex.exact_of_isZero_X₂ _
    (complexFibreLineDolbeaultComplex_isZero C σ hSmooth L n)

end ArithCoh.Archimedean
