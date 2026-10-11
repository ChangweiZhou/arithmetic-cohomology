import RequestProject.Archimedean.AffineSchemePoint

/-! Actual pullback of sections is linear for the original complex scalar
maps whenever the underlying scheme morphism commutes with the base. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean

variable {X Y : Scheme} (fX : X ⟶ Spec (CommRingCat.of ℂ))
  (fY : Y ⟶ Spec (CommRingCat.of ℂ)) (i : X ⟶ Y) (hi : i ≫ fY = fX)
  (U : Y.Opens) (V : X.Opens) (e : V ≤ i ⁻¹ᵁ U)

include hi

theorem affineSectionScalarMap_pullback :
    affineSectionScalarMap fY U ≫ i.appLE U V e = affineSectionScalarMap fX V := by
  simp only [affineSectionScalarMap, Category.assoc, Scheme.Hom.appLE_comp_appLE]
  rw [hi]

def affineSectionPullbackAlgHom :
    letI := affineSectionAlgebra fY U
    letI := affineSectionAlgebra fX V
    Γ(Y, U) →ₐ[ℂ] Γ(X, V) := by
  letI := affineSectionAlgebra fY U
  letI := affineSectionAlgebra fX V
  refine { (i.appLE U V e).hom with commutes' := ?_ }
  intro c
  exact congrArg (fun g => g.hom c)
    (affineSectionScalarMap_pullback fX fY i hi U V e)

theorem affineSectionPullbackAlgHom_apply (s : Γ(Y, U)) :
    letI := affineSectionAlgebra fY U
    letI := affineSectionAlgebra fX V
    affineSectionPullbackAlgHom fX fY i hi U V e s = (i.appLE U V e).hom s := rfl

end ArithCoh.Archimedean
