import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore

/-! Literal frame coordinates and tensor sections used by the moving-divisor
line. These retain the original sections and the sheafification unit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} {M N : X.Modules} {U : X.Opens}

/-- Coordinates of the specified genuine section, with no change of frame. -/
def originalSectionCoordinates (s : Γ(M, U)) (hs : Scheme.Modules.IsFrameOn s U) :
    ModuleTrivialOn M U where
  e W hW := (Scheme.Modules.frameSectionsEquiv s hs (Over.mk (homOfLE hW))).symm
  res W W' hW h x :=
    Scheme.Modules.frameCoordinates_naturality s hs
      (Over.homMk (homOfLE h) : Over.mk (homOfLE (h.trans hW)) ⟶
        Over.mk (homOfLE hW)) x

/-- The original restricted frame has coordinate one. -/
theorem originalSectionCoordinates_frame (s : Γ(M, U))
    (hs : Scheme.Modules.IsFrameOn s U) (W : X.Opens) (hW : W ≤ U) :
    (originalSectionCoordinates s hs).e W hW
      (M.presheaf.map (homOfLE hW).op s) = 1 := by
  have h := (Scheme.Modules.frameSectionsEquiv s hs
    (Over.mk (homOfLE hW))).symm_apply_apply (1 : Γ(X, W))
  change (Scheme.Modules.frameSectionsEquiv s hs
    (Over.mk (homOfLE hW))).symm
      ((1 : Γ(X, W)) • M.presheaf.map (homOfLE hW).op s) = 1 at h
  simpa only [one_smul] using h

/-- Restriction of the actual tensor-sheaf unit is the tensor of restrictions. -/
theorem originalTensorSection_restrict (W V : X.Opens) (h : V ≤ W)
    (s : Γ(M, W)) (t : Γ(N, W)) :
    (sheafTensor M N).presheaf.map (homOfLE h).op
      (sheafTensorSection M N W (s ⊗ₜ[Γ(X, W)] t)) =
      sheafTensorSection M N V
        (M.presheaf.map (homOfLE h).op s ⊗ₜ[Γ(X, V)]
          N.presheaf.map (homOfLE h).op t) := by
  exact (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val))
    (homOfLE h).op (s ⊗ₜ[Γ(X, W)] t)).symm

end ArithCoh.Archimedean.ThetaFamily
