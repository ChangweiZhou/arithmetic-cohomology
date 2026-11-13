import RequestProject.Archimedean.ThetaFamily.OriginalTensorGlobalFrames
import RequestProject.RelativeCanonical.LocalLineFramesCore

/-!
# The specified local tensor frame of two actual line sheaves

The genuine global rank-one covers are refined together, and the specified
frame open is appended as an additional member. The existing tensor-line
coordinate theorem at that member proves the literal pure tensor is a frame.
No tensor/restriction comparison or arbitrary-module tensor theorem is used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {X : Scheme.{0}} {M N : X.Modules} {U : X.Opens}

/-- The specified local frames tensor to a frame of the actual sheafified
tensor. Global local rank one supplies the existing tensor coordinate API. -/
theorem originalTensorFrame_isFrameOn
    (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (s : Γ(M, U)) (t : Γ(N, U))
    (hs : Scheme.Modules.IsFrameOn s U) (ht : Scheme.Modules.IsFrameOn t U) :
    Scheme.Modules.IsFrameOn
      (sheafTensorSection M N U (s ⊗ₜ[Γ(X, U)] t)) U := by
  classical
  choose UM hxM tM using hM
  choose UN hxN tN using hN
  let V : Option X → X.Opens
    | none => U
    | some x => UM x ⊓ UN x
  let A : ∀ i, ModuleTrivialOn M (V i)
    | none => originalSectionCoordinates s hs
    | some x => (lineCoordinatesOfRestrictionIso (tM x).some).mono inf_le_left
  let B : ∀ i, ModuleTrivialOn N (V i)
    | none => originalSectionCoordinates t ht
    | some x => (lineCoordinatesOfRestrictionIso (tN x).some).mono inf_le_right
  have hV : (⨆ i, V i) = ⊤ := by
    apply top_unique
    intro x hx
    exact Opens.mem_iSup.mpr ⟨some x, hxM x, hxN x⟩
  intro W hW hWU
  rw [originalTensorSection_restrict]
  let e := tensorLineCoordinate V A B hV none W hW
  have he (a : Γ(X, W)) :
      e (a • sheafTensorSection M N W
        (M.presheaf.map (homOfLE hW).op s ⊗ₜ[Γ(X, W)]
          N.presheaf.map (homOfLE hW).op t)) = a := by
    rw [map_smul]
    change a * tensorLineCoordinate V A B hV none W hW
      (sheafTensorSection M N W
        (M.presheaf.map (homOfLE hW).op s ⊗ₜ[Γ(X, W)]
          N.presheaf.map (homOfLE hW).op t)) = a
    rw [tensorLineCoordinate_tmul]
    change a * ((originalSectionCoordinates s hs).e W hW
      (M.presheaf.map (homOfLE hW).op s) *
      (originalSectionCoordinates t ht).e W hW
        (N.presheaf.map (homOfLE hW).op t)) = a
    rw [originalSectionCoordinates_frame, originalSectionCoordinates_frame, mul_one, mul_one]
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact (he a).symm.trans ((congrArg e hab).trans (he b))
  · intro z
    refine ⟨e z, e.injective ?_⟩
    exact he (e z)

end ArithCoh.Archimedean.ThetaFamily
