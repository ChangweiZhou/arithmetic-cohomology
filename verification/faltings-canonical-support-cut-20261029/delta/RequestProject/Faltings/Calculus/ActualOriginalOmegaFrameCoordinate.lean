import RequestProject.Faltings.Calculus.ActualOriginalResidueRawNormalization

/-! Immediate native Gram consumer: the ORIGINAL arithmetic residue omega
raw unit is normalized in the SAME omegaAdjFrame used by global e. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Mumford.ExternalTensorOpenIso
open ArithCoh.Jorgenson.DeligneDualLine
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

@[irreducible] def rawStatement {F G : X.Modules} {V : X.Opens}
    (T : ModuleTrivialOn (sheafTensor F G) V) (W : X.Opens) (hW : W ≤ V)
    (s : Γ(sheafTensor F G,W)) : Prop := T.e W hW s = 1

def rawGenerator (g : ChartCocycle U) (j : ι) {G : X.Modules} {V : X.Opens}
    (B : ModuleTrivialOn G V) (R : X.Opens) (hR : R ≤ U j ⊓ V)
    (W : X.Opens) (hW : W ≤ R) :=
  sheafTensorSection (chartModule U g) G W
    (((chartSections g j (hW.trans (hR.trans inf_le_left))).symm 1) ⊗ₜ[Γ(X,W)]
      (((B.mono (hR.trans inf_le_right)).e W hW).symm 1))

theorem rawStatement_produced (g : ChartCocycle U) (j : ι) {G : X.Modules} {V : X.Opens}
    (hF : LocallyRankOne (chartModule U g)) (hG : LocallyRankOne G)
    (B : ModuleTrivialOn G V)
    (T : ModuleTrivialOn (sheafTensor (chartModule U g) G) (U j ⊓ V))
    (hT : T = tensorFrame hF hG ((serreChartCoordinates g j).mono inf_le_left) (B.mono inf_le_right))
    (R : X.Opens) (hR : R ≤ U j ⊓ V) (W : X.Opens) (hW : W ≤ R)
    (s : Γ(sheafTensor (chartModule U g) G,W))
    (hs : s = rawGenerator g j B R hR W hW) : rawStatement T W (hW.trans hR) s := by
  unfold rawStatement
  rw [hs,hT]
  unfold rawGenerator
  rw [tensorFrame_tmul]
  change (chartSections g j (hW.trans (hR.trans inf_le_left)))
    ((chartSections g j (hW.trans (hR.trans inf_le_left))).symm 1) *
      (B.e W (hW.trans (hR.trans inf_le_right)))
        ((B.e W (hW.trans (hR.trans inf_le_right))).symm 1) = 1
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,mul_one]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

def actualOriginalRawCertificate (k : ArithCoh.Faltings.RiemannRochConstruction.actualResidueFrameIndex C)
    (W : C.X.Opens)
    (hW : W ≤ ArithCoh.Faltings.RiemannRochConstruction.actualResidueFrameOpen C E k) :=
  rawStatement_produced
    (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k.1
    (arithmeticNormalDeterminant_locallyRankOne C) (arithmeticAmbientCanonical_locallyRankOne C)
    (lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C k.2.1))
    (omegaAdjFrame C k.1 k.2.1) rfl
    (ArithCoh.Faltings.RiemannRochConstruction.actualResidueFrameOpen C E k) inf_le_left W hW
    (ArithCoh.Faltings.RiemannRochConstruction.actualResidueOmegaRawGenerator C E k W hW) (by
      simp only [rawGenerator,
        ArithCoh.Faltings.RiemannRochConstruction.actualResidueOmegaRawGenerator,
        ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientCoordinates,
        serreTargetAmbientFrame,arithmeticNormalDeterminant,normalDeterminantLine,
        ArithCoh.Projective.stdOpen])

open ArithCoh.Faltings.RiemannRochConstruction
theorem actualOriginalOmegaRaw_rootFrame (k : ArithCoh.Faltings.RiemannRochConstruction.actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ ArithCoh.Faltings.RiemannRochConstruction.actualResidueFrameOpen C E k) :
    (omegaAdjFrame C k.1 k.2.1).e W (hW.trans inf_le_left)
      (ArithCoh.Faltings.RiemannRochConstruction.actualResidueOmegaRawGenerator C E k W hW) = 1  := by
  have h := actualOriginalRawCertificate C E k W hW
  unfold rawStatement at h
  exact h

theorem actualOriginalOmegaCoordinate_rootFrame (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) (s : Γ(omegaAdj C,W)) :
    (omegaAdjFrame C k.1 k.2.1).e W (hW.trans inf_le_left) s =
      (actualResidueOmegaCoordinates C E k).e W hW s := by
  have h := congrArg ((omegaAdjFrame C k.1 k.2.1).e W (hW.trans inf_le_left))
    (actualResidueOmegaCoordinates_eq_smul_raw C E k W hW s)
  simpa only [map_smul,actualOriginalOmegaRaw_rootFrame,smul_eq_mul,mul_one] using h
end ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate
