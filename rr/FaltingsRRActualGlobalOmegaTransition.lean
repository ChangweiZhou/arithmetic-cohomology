import FaltingsRRActualGlobalPullbackFrameAPI
import FaltingsRRActualGlobalJacobianAPI

/-! Actual original equation/PN transition of the literal global-e omegaAdj
frame, reusing the already proved SAME conormal matrix and pullback section
normalization. Immediate consumer: SAME-global-e local normalization and
canonical tensor/native Gram. No equation matrix/comparison is supplied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.Projective
open ArithCoh.Archimedean ArithCoh.Mumford.ExternalTensorOpenIso
open ArithCoh.Mumford.ExternalTensorSections ArithCoh.Mumford.ExternalTensorBalanced
open scoped TensorProduct
namespace ArithCoh.Jorgenson.DeligneDualLine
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
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
def fibreFrame {L : C.X.Modules} {U : C.X.Opens} (A : ModuleTrivialOn L U) :
    ModuleTrivialOn (complexLine C σ L) (complexFibreι C σ ⁻¹ᵁ U) :=
  pullbackCoordinates (complexFibreι C σ) A
end ArithCoh.Jorgenson.DeligneDualLine

local macro "nativePullbackChartTransition%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackChartTransition
  `(@$(Lean.mkIdent n))
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
theorem serreTargetAmbientFrame_transition (a b : Fin (C.dimension+1))
    (V : (space (𝓞 K) C.dimension).Opens)
    (ha : V ≤ standardOpen (𝓞 K) C.dimension a) (hb : V ≤ standardOpen (𝓞 K) C.dimension b) :
    lineTransition (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C a))
      (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C b)) (C.embedding ⁻¹ᵁ V)
      (C.embedding.preimage_mono ha) (C.embedding.preimage_mono hb) =
      C.embedding.app V (resO (le_inf ha hb)
        ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension+1 : ℕ) : ℤ))).transition a b)) := by
  have h := nativePullbackChartTransition% C.embedding
    (coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension : ℤ)+1))) a b ha hb
  rw [chartSections_transition _ a b (le_inf ha hb),LinearEquiv.apply_symm_apply,mul_one] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h
end ArithCoh.SerreLambda
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.DeligneDualLine
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
local notation "P" => space (𝓞 K) C.dimension
theorem omegaAdjFrame_transition (j k : C.regularImmersion.ι) (a b : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (hk : W ≤ C.regularImmersion.U k) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (hb : W ≤ standardOpen (𝓞 K) C.dimension b) :
    lineTransition (omegaAdjFrame C j a) (omegaAdjFrame C k b) (C.embedding ⁻¹ᵁ W)
        (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono ha))
        (le_inf (C.embedding.preimage_mono hk) (C.embedding.preimage_mono hb)) =
      C.embedding.app W (resO (le_inf ha hb)
          ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) *
        (nativeAtlasEquationMatrix C j k hW hj hk).det) := by
  unfold omegaAdjFrame
  rw [lineTransition_tensorFrame]
  have hn : lineTransition
      ((serreChartCoordinates (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
        j).mono (inf_le_left : conormalCover C j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension a ≤ _))
      ((serreChartCoordinates (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
        k).mono (inf_le_left : conormalCover C k ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension b ≤ _))
      (C.embedding ⁻¹ᵁ W)
        (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono ha))
        (le_inf (C.embedding.preimage_mono hk) (C.embedding.preimage_mono hb)) =
      C.embedding.app W (nativeAtlasEquationMatrix C j k hW hj hk).det := by
    rw [serreChartCoordinates_transition]
    exact nativeAtlasEquationMatrix_normal C j k hW hj hk
  have hω := serreTargetAmbientFrame_transition C a b W ha hb
  rw [hn, lineTransition_mono', hω, map_mul, mul_comm]

end ArithCoh.Jorgenson.OmegaAdjKaehler
