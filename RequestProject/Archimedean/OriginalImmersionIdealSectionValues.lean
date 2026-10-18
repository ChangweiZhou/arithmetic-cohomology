import RequestProject.RelativeCanonical.ConormalSheaf

/-! Literal section values of the original kernel ideal. These retain the
actual kernel inclusion and structural restriction maps, so they can feed
the global conormal differential without a chosen affine presentation. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

def originalImmersionIdealValue (U : Y.Opens) :
    Γ(immersionIdealSheaf i, U) →ₗ[Γ(Y, U)] Γ(Y, U) :=
  ((immersionIdealInclusion i).val.app (op U)).hom

theorem originalImmersionIdealValue_image_zero (U : Y.Opens)
    (x : Γ(immersionIdealSheaf i, U)) :
    i.app U (originalImmersionIdealValue i U x) = 0 := by
  have h := congrArg
    (fun f : immersionIdealSheaf i ⟶
        (Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.ringCatSheaf) =>
      f.app U x)
    (immersionIdealInclusion_comp i)
  change i.app U (originalImmersionIdealValue i U x) = 0 at h
  exact h

theorem originalImmersionIdealValue_restrict {U V : Y.Opens}
    (f : V ⟶ U) (x : Γ(immersionIdealSheaf i, U)) :
    Y.presheaf.map f.op (originalImmersionIdealValue i U x) =
      originalImmersionIdealValue i V
        ((immersionIdealSheaf i).presheaf.map f.op x) :=
  (PresheafOfModules.naturality_apply (immersionIdealInclusion i).val f.op x).symm

end ArithCoh.Archimedean
