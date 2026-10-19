module

public import RequestProject.ClosedImmersion.ExactPushforward
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-! Actual kernel short exact sequences and Mathlib's derived-functor exact sequence.
These constructions accept actual epimorphisms, not an assumed resolution. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite

local instance kernelSequencesHasSheafify {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance kernelSequencesHasWeakSheafify {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

local instance kernelSequencesAbGrothendieck :
    IsGrothendieckAbelian.{u} AddCommGrpCat.{u} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence)

local instance kernelSequencesHasExt (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  inferInstance

namespace ArithCoh.TwistGeneration

/-- The actual forgetful functor, with its source recorded as the nominal scheme-module category. -/
abbrev moduleSheafToAb (X : Scheme.{u}) :
    X.Modules ⥤ Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf.{u} X.ringCatSheaf

instance moduleSheafToAb_additive (X : Scheme.{u}) : (moduleSheafToAb X).Additive :=
  inferInstanceAs ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive)

instance moduleSheafToAb_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (moduleSheafToAb X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf))

instance moduleSheafToAb_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (moduleSheafToAb X) :=
  ArithCoh.ClosedImmersion.modulesToAb_preservesFiniteColimits X

variable {X : Scheme.{u}} {E F : X.Modules} (f : E ⟶ F)

/-- The actual kernel sequence of a genuine sheaf epimorphism is short exact. -/
theorem kernelSequence_shortExact [Epi f] : (ShortComplex.kernelSequence f).ShortExact where
  exact := ShortComplex.kernelSequence_exact f
  epi_g := inferInstanceAs (Epi f)

/-- The very same sequence after forgetting module structure to actual abelian sheaves. -/
def abelianKernelSequence : ShortComplex (Sheaf (_root_.Opens.grothendieckTopology X)
    AddCommGrpCat.{u}) :=
  (ShortComplex.kernelSequence f).map (moduleSheafToAb X)

/-- Exactness survives the actual forgetful functor proved exact in S3A. -/
theorem abelianKernelSequence_shortExact [Epi f] : (abelianKernelSequence f).ShortExact := by
  exact (kernelSequence_shortExact f).map_of_exact (moduleSheafToAb X)

/-- Two successively constructed epimorphisms splice into an actual exact partial complex. -/
def kernelSplice {E' : X.Modules} (g : E' ⟶ kernel f) : ShortComplex X.Modules :=
  ShortComplex.mk (g ≫ kernel.ι f) f (by simp)

/-- The splice is exact because the second map covers the actual kernel of the first. -/
theorem kernelSplice_exact {E' : X.Modules} (g : E' ⟶ kernel f) [Epi g] :
    (kernelSplice f g).Exact := by
  let φ : kernelSplice f g ⟶ ShortComplex.kernelSequence f := {
    τ₁ := g
    τ₂ := 𝟙 _
    τ₃ := 𝟙 _
    comm₁₂ := by simp [kernelSplice]
    comm₂₃ := by simp [kernelSplice] }
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi g)
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 E))
  haveI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 F))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (ShortComplex.kernelSequence_exact f)

/-- The connecting map is Mathlib's actual Ext connecting homomorphism on Sheaf.H'. -/
def kernelConnecting [Epi f] (q : ℕ) (U : X.Opens) :
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj F).H' q U →+
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj (kernel f)).H' (q + 1) U :=
  (abelianKernelSequence_shortExact f).extClass.postcomp _ rfl

/-- The canonical six-term segment, using Mathlib's Ext long exact sequence unchanged. -/
def kernelCohomologySequence [Epi f] (q : ℕ) (U : X.Opens) :
    ComposableArrows AddCommGrpCat.{u} 5 :=
  Abelian.Ext.covariantSequence
    ((presheafToSheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free))
    (abelianKernelSequence_shortExact f) q (q + 1) rfl

/-- Exactness is inherited directly from Mathlib's derived-functor sequence. -/
theorem kernelCohomologySequence_exact [Epi f] (q : ℕ) (U : X.Opens) :
    (kernelCohomologySequence f q U).Exact :=
  Abelian.Ext.covariantSequence_exact _ (abelianKernelSequence_shortExact f) q (q + 1) rfl

end ArithCoh.TwistGeneration
