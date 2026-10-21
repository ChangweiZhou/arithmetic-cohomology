module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.ImmersionIdealAffineModule
public import RequestProject.Faltings.Calculus.ClosedImmersionAffineOpenStalkKernel
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! The actual ideal section module localizes to the native immersion stalk kernel.
All comparisons preserve the original inclusion and genuine germ map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.Faltings.Calculus
open ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U) (z : X) (hz : i z ∈ U)

/-- The localized actual affine ideal identifies with the native stalk kernel. -/
def affineIdealLocalizedEquiv :
    letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    (RingHom.ker (i.app U).hom).localized' (Y.presheaf.stalk (i z))
      (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
      (Algebra.linearMap Γ(Y,U) (Y.presheaf.stalk (i z))) ≃ₗ[Y.presheaf.stalk (i z)]
    RingHom.ker (i.stalkMap z).hom := by
  letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  apply LinearEquiv.ofEq
  rw [Submodule.localized'_eq_span,
    closedImmersion_stalkMap_kernel_on_affineOpen i U hU z hz]
  rfl

/-- Localize the actual affine kernel by the genuine germ, then use the proved native kernel equality. -/
def affineIdealToNativeStalkKernel :
    letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    RingHom.ker (i.app U).hom →ₗ[Γ(Y,U)] RingHom.ker (i.stalkMap z).hom := by
  letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  exact (affineIdealLocalizedEquiv i U hU z hz).restrictScalars Γ(Y,U) ∘ₗ
    (RingHom.ker (i.app U).hom).toLocalized' (Y.presheaf.stalk (i z))
      (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
      (Algebra.linearMap Γ(Y,U) (Y.presheaf.stalk (i z)))

/-- The resulting map really is localization of the SAME ideal module. -/
theorem affineIdealToNativeStalkKernel_isLocalizedModule :
    letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    IsLocalizedModule (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
      (affineIdealToNativeStalkKernel i U hU z hz) := by
  letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  unfold affineIdealToNativeStalkKernel
  infer_instance

/-- The induced map from actual ideal sheaf sections to the native stalk kernel. -/
def immersionIdealSectionsToNativeStalkKernel :
    letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    Γ(immersionIdealSheaf i,U) →ₗ[Γ(Y,U)] RingHom.ker (i.stalkMap z).hom := by
  letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  exact affineIdealToNativeStalkKernel i U hU z hz ∘ₗ
    (immersionIdealSectionsIso i U).toLinearEquiv.toLinearMap

/-- The actual section module, with its native kernel target, is a genuine localization. -/
theorem immersionIdealSectionsToNativeStalkKernel_isLocalizedModule :
    letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    IsLocalizedModule (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
      (immersionIdealSectionsToNativeStalkKernel i U hU z hz) := by
  letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  letI := affineIdealToNativeStalkKernel_isLocalizedModule i U hU z hz
  unfold immersionIdealSectionsToNativeStalkKernel
  infer_instance

/-- The localization commutes with the ORIGINAL ideal inclusion and actual surface germ. -/
theorem immersionIdealSectionsToNativeStalkKernel_inclusion
    (s : Γ(immersionIdealSheaf i,U)) :
    letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    ((immersionIdealSectionsToNativeStalkKernel i U hU z hz s :
      RingHom.ker (i.stalkMap z).hom) : Y.presheaf.stalk (i z)) =
      (Y.presheaf.germ U (i z) hz).hom
        (((SheafOfModules.evaluation Y.ringCatSheaf (op U)).map
          (immersionIdealInclusion i)) s) := by
  letI := Y.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  have he := congrArg (fun f => f ((immersionIdealSectionsIso i U).hom s))
    (immersionIdealSectionsIso_inv_inclusion i U)
  simpa [immersionIdealSectionsToNativeStalkKernel, affineIdealToNativeStalkKernel,
    affineIdealLocalizedEquiv] using congrArg (Y.presheaf.germ U (i z) hz).hom he.symm
end ArithCoh.Faltings.Calculus
