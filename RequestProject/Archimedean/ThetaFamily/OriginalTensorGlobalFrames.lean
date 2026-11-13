import RequestProject.Archimedean.ThetaFamily.OriginalTensorSectionFrames

/-! Actual tensor frames on the common inner scheme of the moving divisor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} {M N : X.Modules}

/-- The pure tensor of two globally specified genuine frames is a frame of
 the actual sheafified tensor, proved using its original chart coordinates. -/
theorem originalTensorFrame_isFrame (s : Γ(M, ⊤)) (t : Γ(N, ⊤))
    (hs : Scheme.Modules.IsFrameOn s ⊤) (ht : Scheme.Modules.IsFrameOn t ⊤) :
    Scheme.Modules.IsFrameOn
      (sheafTensorSection M N ⊤ (s ⊗ₜ[Γ(X, ⊤)] t)) ⊤ := by
  intro W hW htop
  rw [originalTensorSection_restrict]
  let U : Unit → X.Opens := fun _ => ⊤
  let A : ∀ i, ModuleTrivialOn M (U i) := fun _ => originalSectionCoordinates s hs
  let B : ∀ i, ModuleTrivialOn N (U i) := fun _ => originalSectionCoordinates t ht
  have hU : (⨆ i, U i) = ⊤ := by simp [U]
  let e := tensorLineCoordinate U A B hU () W hW
  have he (a : Γ(X, W)) :
      e (a • sheafTensorSection M N W
        (M.presheaf.map (homOfLE hW).op s ⊗ₜ[Γ(X, W)]
          N.presheaf.map (homOfLE hW).op t)) = a := by
    rw [map_smul]
    change a * tensorLineCoordinate U A B hU () W hW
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

/-- An actual global unit rescales a genuine section frame invertibly. -/
theorem originalSectionFrame_smul_unit {U : X.Opens} (s : Γ(M, U))
    (hs : Scheme.Modules.IsFrameOn s U) (a : (Γ(X, U))ˣ) :
    Scheme.Modules.IsFrameOn ((a : Γ(X, U)) • s) U := by
  intro W hW hWU
  rw [M.map_smul (homOfLE hW)]
  let b : (Γ(X, W))ˣ := Units.map (X.presheaf.map (homOfLE hW).op).hom a
  have hmul : Function.Bijective (fun r : Γ(X, W) => r * (b : Γ(X, W))) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun r => r * ↑(b⁻¹), ?_, ?_⟩
    · intro r
      simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · intro r
      simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have h := (hs.bijective hW hW).comp hmul
  convert h using 1
  funext r
  exact (mul_smul r (b : Γ(X, W)) (M.presheaf.map (homOfLE hW).op s)).symm

end ArithCoh.Archimedean.ThetaFamily
