import RequestProject.Faltings.Calculus.ActualOriginalResidueFrames
import RequestProject.SerreLambda.SerreTargetFramesNormalization
import RequestProject.SerreLambda.SerreTargetFramesOmega

/-! SAME original raw residue unit normalization using ALREADY checked
Serre-frame generator donors,without its historical duplicate projection
closure. Immediate consumer: original/native point-coordinate equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueRawFrameNormalization
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)
private theorem chartFrame_e_generator (j : ι) (W : X.Opens) (hW : W ≤ U j) :
    (lineCoordinatesOfRestrictionIso (chartRestrictIso g j)).e W hW
      ((chartSections g j hW).symm 1) = 1 := by
  let A := lineCoordinatesOfRestrictionIso (chartRestrictIso g j)
  let s := (chartSections g j le_rfl).symm 1
  have hs : A.e (U j) le_rfl s = 1 :=
    serreLineCoordinates_generator _ _ (serreChartRestrictIso_generator g j)
  have hr : (chartModule U g).presheaf.map (homOfLE hW).op s =
      (chartSections g j hW).symm 1 := by
    apply (chartSections g j hW).injective
    change chartSections g j hW (chartRes hW s) = _
    rw [chartSections_res g j le_rfl hW]
    simp only [s,LinearEquiv.apply_symm_apply,map_one]
  have hc := A.res (U j) W le_rfl hW s
  rw [hs,map_one,hr] at hc
  exact hc
end ResidueRawFrameNormalization
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

/-- The literal original normal-cocycle generator tensored with the SAME
pulled PNTwist generator,restricted to the genuine residue frame open. -/
def actualResidueOmegaRawGenerator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) : Γ(omegaAdj C,W) :=
  sheafTensorSection (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C) W
    (((chartSections (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
      k.1 ((hW.trans inf_le_left).trans inf_le_left)).symm 1) ⊗ₜ[Γ(C.X,W)]
      (((actualResidueAmbientCoordinates C E k).e W hW).symm 1))

/-- Genuine frame normalization,not a scalar equality input. -/
theorem actualResidueOmegaCoordinates_raw_generator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    (actualResidueOmegaCoordinates C E k).e W hW
      (actualResidueOmegaRawGenerator C E k W hW) = 1 := by
  change tensorLineCoordinate (actualResidueFrameOpen C E)
    (actualResidueNormalCoordinates C E) (actualResidueAmbientCoordinates C E)
    (actualResidueFrameOpen_covers C E) k W hW _ = 1
  unfold actualResidueOmegaRawGenerator
  rw [tensorLineCoordinate_tmul]
  change (lineCoordinatesOfRestrictionIso
    (chartRestrictIso (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k.1)).e
      W ((hW.trans inf_le_left).trans inf_le_left) _ * _ = 1
  rw [ResidueRawFrameNormalization.chartFrame_e_generator,LinearEquiv.apply_symm_apply,mul_one]

/-- The original residue omega unit is EXACTLY this raw normal/PN tensor;
there is no hidden transition unit or quotient-first sign change. -/
theorem actualResidueOmegaCoordinates_symm_one_raw (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    ((actualResidueOmegaCoordinates C E k).e W hW).symm 1 =
      actualResidueOmegaRawGenerator C E k W hW := by
  apply ((actualResidueOmegaCoordinates C E k).e W hW).injective
  rw [LinearEquiv.apply_symm_apply,actualResidueOmegaCoordinates_raw_generator]

/-- Every actual omegaAdj section is its coordinate times this SAME raw
normal/PN generator;this determines the entire frame map. -/
theorem actualResidueOmegaCoordinates_eq_smul_raw (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) (s : Γ(omegaAdj C,W)) :
    s = (actualResidueOmegaCoordinates C E k).e W hW s •
      actualResidueOmegaRawGenerator C E k W hW := by
  apply ((actualResidueOmegaCoordinates C E k).e W hW).injective
  rw [map_smul,actualResidueOmegaCoordinates_raw_generator,smul_eq_mul,mul_one]


/-- Actual original unit in omegaAdj(E),with both genuine factors explicitly
normalized. Inverse Cartier pairing with t is already proved to be one. -/
theorem actualHorizontalResidueCoordinates_symm_one_tensor
    (k : actualResidueFrameIndex C) (W : C.X.Opens)
    (hW : W ≤ actualResidueFrameOpen C E k) :
    ((actualHorizontalResidueCoordinates C E k).e W hW).symm 1 =
      sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier) W
        (actualResidueOmegaRawGenerator C E k W hW ⊗ₜ[Γ(C.X,W)]
          (((actualResidueInverseCoordinates C E k).e W hW).symm 1)) := by
  apply ((actualHorizontalResidueCoordinates C E k).e W hW).injective
  rw [LinearEquiv.apply_symm_apply]
  change 1 = tensorLineCoordinate (actualResidueFrameOpen C E)
    (actualResidueOmegaCoordinates C E) (actualResidueInverseCoordinates C E)
    (actualResidueFrameOpen_covers C E) k W hW _
  rw [tensorLineCoordinate_tmul,actualResidueOmegaCoordinates_raw_generator,
    LinearEquiv.apply_symm_apply,mul_one]


end ArithCoh.Faltings.RiemannRochConstruction
