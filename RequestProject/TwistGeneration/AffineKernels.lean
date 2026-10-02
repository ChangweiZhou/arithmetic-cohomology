module

public import RequestProject.ClosedImmersion.AffineQuasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Noetherian.Basic

/-! Actual affine kernels and their finite presentations. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite

namespace ArithCoh.TwistGeneration
variable {R : CommRingCat.{u}}

local instance : HasWeakSheafify (_root_.Opens.grothendieckTopology (Spec R))
    AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

/-- Localization makes an injective module map injective on every actual tilde section. -/
theorem tilde_map_injective {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f) (U : (Spec R).Opens) :
    Function.Injective ((tilde.map f).val.app (op U)) := by
  intro s t h
  apply Subtype.ext
  funext x
  have hx := congrArg (fun z ↦ z.val x) h
  exact IsLocalizedModule.map_injective x.val.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap x.val.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap x.val.asIdeal.primeCompl N) f.hom hf hx

/-- Tilde preserves actual monomorphisms, proved pointwise by localization. -/
theorem tilde_preservesMonomorphisms : (tilde.functor R).PreservesMonomorphisms where
  preserves {M N} f hf := by
    haveI : Mono (tilde.map f).val := PresheafOfModules.mono_of_injective
      (fun {U} ↦ tilde_map_injective f ((ModuleCat.mono_iff_injective f).mp hf) U.unop)
    exact (SheafOfModules.forget (Spec R).ringCatSheaf).mono_of_mono_map
      (inferInstanceAs (Mono (tilde.map f).val))

/-- The actual tilde functor is exact: its left adjunction preserves cokernels and
its localization construction preserves monomorphisms. -/
theorem tilde_preservesHomology : (tilde.functor R).PreservesHomology := by
  haveI := tilde_preservesMonomorphisms (R := R)
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The actual tilde construction commutes with finite limits, in particular kernels. -/
theorem tilde_preservesFiniteLimits : PreservesFiniteLimits (tilde.functor R) := by
  haveI := tilde_preservesHomology (R := R)
  exact Functor.preservesFiniteLimits_of_preservesHomology _

/-- The kernel of a morphism of actual affine quasicoherent sheaves is the tilde
of the kernel of its actual global-section map. -/
def affineKernelIso {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) :
    tilde (kernel ((moduleSpecΓFunctor (R := R)).map f)) ≅ kernel f := by
  haveI := tilde_preservesFiniteLimits (R := R)
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  exact PreservesKernel.iso (tilde.functor R) ((moduleSpecΓFunctor (R := R)).map f) ≪≫
    kernel.mapIso _ f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ)
      (Scheme.Modules.fromTildeΓNatTrans.naturality f)

/-- Actual affine quasicoherent sheaves are closed under kernels. -/
theorem affine_kernel_isQuasicoherent {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (kernel f).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (affineKernelIso f) inferInstance

/-- Over a Noetherian affine base, a kernel with finite source sections has an actual
finite presentation. No surjectivity or generation conclusion is assumed here. -/
theorem affine_kernel_isFinitePresentation [IsNoetherianRing R]
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    [Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M)] (f : M ⟶ N) :
    SheafOfModules.IsFinitePresentation.{u} (kernel f) := by
  let g := (moduleSpecΓFunctor (R := R)).map f
  let K : ModuleCat.{u} R := kernel g
  haveI : Module.Finite R K := Module.Finite.of_injective (kernel.ι g).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  haveI : Module.FinitePresentation R K := Module.finitePresentation_of_finite R _
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    (affineKernelIso f) (ArithCoh.ClosedImmersion.tilde_isFinitePresentation (kernel g))

end ArithCoh.TwistGeneration
