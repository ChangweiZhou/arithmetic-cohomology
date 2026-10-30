import FaltingsRRActualCotangentFrame
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore
import RequestProject.Mumford.ExternalTensorSections
import RequestProject.Mumford.ExternalTensorOpenIso

/-! Narrow reuse of the accepted global-e normalized tensor-frame constructors.
Immediate consumer: literal original omegaAdjFrame and SAME-global-e point
normalization in the native Green environment. Only existing generic bodies
are extracted; no global map or matching-transition premise is supplied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open scoped TensorProduct
-- Port note (A2): `ArithCoh.Mumford.ExternalTensorSections.sheafTensorSection_res` removed;
-- identical theorem imported from `RequestProject.Mumford.ExternalTensorSections`.
-- Port note (A2): `ArithCoh.Mumford.ExternalTensorOpenIso.{NormalizedTensorCoordinates,
-- normalizedTensorCoordinates}` removed; identical bodies imported from
-- `RequestProject.Mumford.ExternalTensorOpenIso`.
namespace ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Mumford.ExternalTensorSections
section Tensor

variable {X : Scheme.{0}} {H J : X.Modules} (hH : LocallyRankOne H) (hJ : LocallyRankOne J)

/-- The normalized coordinate on a single open, from the existing chart-tensor comparison. -/
def tensorCoordinateOn {U : X.Opens} (A : ModuleTrivialOn H U) (B : ModuleTrivialOn J U)
    (W : X.Opens) (hW : W ≤ U) : Γ(sheafTensor H J, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  (normalizedTensorCoordinates hH hJ W (A.mono hW) (B.mono hW)).coordinate

theorem tensorCoordinateOn_tmul {U : X.Opens} (A : ModuleTrivialOn H U)
    (B : ModuleTrivialOn J U) (W : X.Opens) (hW : W ≤ U) (x : Γ(H, W)) (y : Γ(J, W)) :
    tensorCoordinateOn hH hJ A B W hW (sheafTensorSection H J W (x ⊗ₜ[Γ(X, W)] y)) =
      A.e W hW x * B.e W hW y :=
  (normalizedTensorCoordinates hH hJ W (A.mono hW) (B.mono hW)).tmul x y

/-- The pure tensor of the two unit generators has coordinate one. -/
theorem tensorCoordinateOn_generator {U : X.Opens} (A : ModuleTrivialOn H U)
    (B : ModuleTrivialOn J U) (W : X.Opens) (hW : W ≤ U) :
    tensorCoordinateOn hH hJ A B W hW
      (sheafTensorSection H J W ((A.e W hW).symm 1 ⊗ₜ[Γ(X, W)] (B.e W hW).symm 1)) = 1 := by
  rw [tensorCoordinateOn_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    mul_one]

/-- Every section is its coordinate times the generator. -/
theorem tensorCoordinateOn_eq_smul {U : X.Opens} (A : ModuleTrivialOn H U)
    (B : ModuleTrivialOn J U) (W : X.Opens) (hW : W ≤ U) (s : Γ(sheafTensor H J, W)) :
    s = tensorCoordinateOn hH hJ A B W hW s •
      sheafTensorSection H J W ((A.e W hW).symm 1 ⊗ₜ[Γ(X, W)] (B.e W hW).symm 1) := by
  apply (tensorCoordinateOn hH hJ A B W hW).injective
  rw [map_smul, tensorCoordinateOn_generator, smul_eq_mul, mul_one]

/-- **Tensor frame.** Two actual frames on the same open give an actual frame of the actual
tensor sheaf, compatible with restriction. -/
def tensorFrame {U : X.Opens} (A : ModuleTrivialOn H U) (B : ModuleTrivialOn J U) :
    ModuleTrivialOn (sheafTensor H J) U where
  e W hW := tensorCoordinateOn hH hJ A B W hW
  res W W' hW h s := by
    conv_lhs => rw [tensorCoordinateOn_eq_smul hH hJ A B W hW s]
    rw [Scheme.Modules.map_smul, sheafTensorSection_res, map_smul, tensorCoordinateOn_tmul,
      ModuleTrivialOn.symm_res, ModuleTrivialOn.symm_res, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_one, mul_one, smul_eq_mul, mul_one]
    rfl

theorem tensorFrame_tmul {U : X.Opens} (A : ModuleTrivialOn H U) (B : ModuleTrivialOn J U)
    (W : X.Opens) (hW : W ≤ U) (x : Γ(H, W)) (y : Γ(J, W)) :
    (tensorFrame hH hJ A B).e W hW (sheafTensorSection H J W (x ⊗ₜ[Γ(X, W)] y)) =
      A.e W hW x * B.e W hW y :=
  tensorCoordinateOn_tmul hH hJ A B W hW x y

theorem tensorFrame_symm_one {U : X.Opens} (A : ModuleTrivialOn H U)
    (B : ModuleTrivialOn J U) (W : X.Opens) (hW : W ≤ U) :
    ((tensorFrame hH hJ A B).e W hW).symm 1 =
      sheafTensorSection H J W ((A.e W hW).symm 1 ⊗ₜ[Γ(X, W)] (B.e W hW).symm 1) := by
  rw [LinearEquiv.symm_apply_eq]
  exact (tensorCoordinateOn_generator hH hJ A B W hW).symm

/-- **Transitions of tensor frames multiply.** -/
theorem lineTransition_tensorFrame {U V : X.Opens} (A : ModuleTrivialOn H U)
    (B : ModuleTrivialOn J U) (A' : ModuleTrivialOn H V) (B' : ModuleTrivialOn J V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) :
    lineTransition (tensorFrame hH hJ A B) (tensorFrame hH hJ A' B') W hU hV =
      lineTransition A A' W hU hV * lineTransition B B' W hU hV := by
  unfold lineTransition
  rw [tensorFrame_symm_one, tensorFrame_tmul]

end Tensor


end ArithCoh.Jorgenson.DeligneDualLine
