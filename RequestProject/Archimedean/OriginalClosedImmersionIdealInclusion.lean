import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison

/-! Exact incoming original closed-image ideal inclusion normalization. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- The TRUE closed-immersion image comparison carries the
actual immersion ideal inclusion to the original ideal-DATA
inclusion, with no unnoticed rescaling of its generator. -/
theorem originalClosedImmersion_idealModulesIso_ambient
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    (originalClosedImmersion_idealModulesIso f).hom ≫
      f.ker.toModulesι = immersionIdealInclusion f := by
  let E := originalClosedImmersion_imageStructureIso f
  let ψ := structureSheafMap f.imageι
  have h : structureSheafMap f = ψ ≫ E.hom :=
    (originalClosedImmersion_imageStructureIso_commutes f).symm
  change (kernel.congr (structureSheafMap f) (ψ ≫ E.hom) h ≪≫
      kernelCompMono ψ E.hom).hom ≫ kernel.ι ψ =
    kernel.ι (structureSheafMap f)
  simp only [Iso.trans_hom, Category.assoc,
    kernelCompMono_hom, kernel.congr_hom, kernel.lift_ι]


end ArithCoh.Archimedean
