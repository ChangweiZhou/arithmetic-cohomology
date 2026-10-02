module

public import RequestProject.TwistGeneration.AffineKernels

/-! Chosen actual presentations of affine kernels, finite over a Noetherian base. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace ArithCoh.TwistGeneration
variable {R : CommRingCat.{u}}
local instance : HasWeakSheafify (_root_.Opens.grothendieckTopology (Spec R))
    AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

/-- An actual affine kernel has a genuine global presentation obtained from its module kernel. -/
def affineKernelPresentation {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    SheafOfModules.Presentation.{u} (kernel f) :=
  SheafOfModules.Presentation.of_isIso.{u, u, u} (affineKernelIso f).hom
    (presentationTilde _ Set.univ (by simp) _ (Submodule.span_eq _))

/-- An actual finite presentation of the affine kernel is chosen from the Noetherian
module-kernel theorem, then transported by the canonical kernel comparison. -/
def finiteAffineKernelPresentation [IsNoetherianRing R]
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    [Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M)] (f : M ⟶ N) :
    {P : SheafOfModules.Presentation.{u} (kernel f) // P.IsFinite} := by
  classical
  let g := (moduleSpecΓFunctor (R := R)).map f
  let K : ModuleCat.{u} R := kernel g
  haveI : Module.Finite R K := Module.Finite.of_injective (kernel.ι g).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  haveI : Module.FinitePresentation R K := Module.finitePresentation_of_finite R _
  have h : ∃ P : SheafOfModules.Presentation.{u} (kernel f), P.IsFinite := by
    obtain ⟨s, hs, t, ht⟩ := Module.FinitePresentation.out (R := R) (M := K)
    let Q := presentationTilde K (s : Set K) hs (t : Set (s →₀ R)) ht
    haveI : Q.IsFinite := {
      isFiniteType_generators := { finite := by change Finite s; infer_instance }
      finite_relations := by change Finite t; infer_instance }
    exact ⟨SheafOfModules.Presentation.of_isIso.{u, u, u} (affineKernelIso f).hom Q,
      inferInstance⟩
  exact ⟨h.choose, h.choose_spec⟩

end ArithCoh.TwistGeneration
