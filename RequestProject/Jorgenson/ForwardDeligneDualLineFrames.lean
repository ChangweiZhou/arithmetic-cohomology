module

public import RequestProject.Mumford.ExternalTensorOpenIso
public import RequestProject.SerreLambda.SerreTargetFrames

/-!
# Frame calculus for tensor products, inverses and pullbacks of line sheaves

Item (1) of the missing input listed in `ForwardDeligneDualAssembly`, at the level of
frames and their regular transitions, on an arbitrary scheme.

* `tensorFrame hH hJ A B`: two actual frames `A` of `H` and `B` of `J` on the same open
  give an actual frame of the actual tensor sheaf `sheafTensor H J`, normalized by
  `x ⊗ y ↦ A x * B y` (`tensorFrame_tmul`). Its transitions multiply:
  `lineTransition_tensorFrame`.
* `inverseFrame L hL x`: the actual chart frames of `lineInverse L hL`; their transitions
  are the *reversed* transitions of the original frames of `L`
  (`lineTransition_inverseFrame`).
* `lineTransition_pullbackCoordinates`: for any scheme morphism `a : P ⟶ X`, the transition
  of the pulled-back frames (`pullbackCoordinates`, built from the actual adjunction) is the
  image under `a.appLE` of the original transition. No sheaf isomorphism
  `a^*(M ⊗ N) ≅ a^*M ⊗ a^*N` is needed for transitions: pulling back the tensor frame
  gives a frame of `a^*(M ⊗ N)` whose transitions are the pulled-back products.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Mumford.ExternalTensorSections ArithCoh.Mumford.ExternalTensorOpenIso
open ArithCoh.Mumford.ExternalTensorBalanced
open scoped TensorProduct

namespace ArithCoh.Jorgenson.DeligneDualLine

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

section Inverse

variable {X : Scheme.{0}} (L : X.Modules) (hL : LocallyRankOne L)

/-- The actual chart frames of the actual inverse line `lineInverse L hL`. -/
def inverseFrame (x : X) : ModuleTrivialOn (lineInverse L hL) (lineInverseCover L hL x) :=
  serreChartCoordinates (inverseLineFrameCocycle (lineInverseCover L hL)
    (lineInverseOriginalCoordinates L hL)) x

/-- **Transitions of the inverse frames are the reversed original transitions.** -/
theorem lineTransition_inverseFrame (x y : X) (W : X.Opens)
    (hx : W ≤ lineInverseCover L hL x) (hy : W ≤ lineInverseCover L hL y) :
    lineTransition (inverseFrame L hL x) (inverseFrame L hL y) W hx hy =
      lineTransition (lineInverseOriginalCoordinates L hL y)
        (lineInverseOriginalCoordinates L hL x) W hy hx := by
  have h := serreChartCoordinates_transition (inverseLineFrameCocycle (lineInverseCover L hL)
    (lineInverseOriginalCoordinates L hL)) x y (le_refl _) (le_refl _) W hx hy
  simp only [ModuleTrivialOn.mono] at h
  refine h.trans ?_
  exact lineTransition_res (lineInverseOriginalCoordinates L hL y)
    (lineInverseOriginalCoordinates L hL x) _ W inf_le_right inf_le_left _

/-- The inverse transition times the original transition is one. -/
theorem lineTransition_inverseFrame_mul (x y : X) (W : X.Opens)
    (hx : W ≤ lineInverseCover L hL x) (hy : W ≤ lineInverseCover L hL y) :
    lineTransition (lineInverseOriginalCoordinates L hL x)
        (lineInverseOriginalCoordinates L hL y) W hx hy *
      lineTransition (inverseFrame L hL x) (inverseFrame L hL y) W hx hy = 1 := by
  rw [lineTransition_inverseFrame]
  have h := lineTransition_apply (lineInverseOriginalCoordinates L hL x)
    (lineInverseOriginalCoordinates L hL y) W hx hy
    (((lineInverseOriginalCoordinates L hL x).e W hx).symm 1)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end Inverse

section Pullback

variable {P X : Scheme.{0}} (a : P ⟶ X) {F : X.Modules}

/-- Pulled-back coordinates evaluate a pulled section from any smaller open. -/
theorem pullbackCoordinates_pulled {U U' : X.Opens} (A : ModuleTrivialOn F U)
    (hU' : U' ≤ U) (W : P.Opens) (hW : W ≤ a ⁻¹ᵁ U') (hW' : W ≤ a ⁻¹ᵁ U) (x : Γ(F, U')) :
    (pullbackCoordinates a A).e W hW'
        (pulledSection a F U' W hW x) =
      a.appLE U' W hW (A.e U' hU' x) := by
  have hx : x = (A.e U' hU' x) •
      F.presheaf.map (homOfLE hU').op ((A.e U le_rfl).symm 1) := by
    apply (A.e U' hU').injective
    rw [map_smul, A.res U U' le_rfl hU', LinearEquiv.apply_symm_apply, map_one,
      smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [pulledSection_smul, map_smul, pulledSection_source_res, pullbackCoordinates_section,
    LinearEquiv.apply_symm_apply, map_one, smul_eq_mul, mul_one]

/-- **Transitions of pulled-back frames are pulled-back transitions.** -/
theorem lineTransition_pullbackCoordinates {U V : X.Opens} (A : ModuleTrivialOn F U)
    (B : ModuleTrivialOn F V) (W : P.Opens) (hU : W ≤ a ⁻¹ᵁ U) (hV : W ≤ a ⁻¹ᵁ V) :
    lineTransition (pullbackCoordinates a A) (pullbackCoordinates a B) W hU hV =
      a.appLE (U ⊓ V) W (fun _ hp => ⟨hU hp, hV hp⟩)
        (lineTransition A B (U ⊓ V) inf_le_left inf_le_right) := by
  have hW : W ≤ a ⁻¹ᵁ (U ⊓ V) := fun _ hp => ⟨hU hp, hV hp⟩
  have hb : (pullbackCoordinates a B).e W hV
      (pulledSection a F (U ⊓ V) W hW ((B.e (U ⊓ V) inf_le_right).symm 1)) = 1 := by
    have := pullbackCoordinates_pulled a B inf_le_right W hW hV
      ((B.e (U ⊓ V) inf_le_right).symm 1)
    rw [LinearEquiv.apply_symm_apply] at this
    refine this.trans ?_
    exact map_one _
  unfold lineTransition
  rw [show ((pullbackCoordinates a B).e W hV).symm 1 =
      pulledSection a F (U ⊓ V) W hW ((B.e (U ⊓ V) inf_le_right).symm 1) from
    ((pullbackCoordinates a B).e W hV).symm_apply_eq.mpr hb.symm]
  exact pullbackCoordinates_pulled a A inf_le_left W hW hU _

end Pullback

end ArithCoh.Jorgenson.DeligneDualLine
