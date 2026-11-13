module

public import RequestProject.SerreLambda.ArithmeticSerreTargetNaturality
public import RequestProject.SerreLambda.SheafTensorFrameCoordinates
public import RequestProject.SerreLambda.SerreTargetFrames

/-! The actual geometric target map has the scalar of the original line map
in the original Serre frames. The normalization is proved from the two actual
tensor sheafification units and original inverse evaluation, before any Ext
or residue-trace square is used. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Geom
open scoped TensorProduct
namespace ArithCoh.SerreLambda

theorem chartTensorIso_section_coordinates {X : Scheme.{0}} {ι : Type}
    {U : ι → X.Opens} {g g' g'' : ChartCocycle U}
    (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)
    (hU : (⨆ i, U i) = ⊤) (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (x : ChartSec U g W) (y : ChartSec U g' W) :
    chartSections g'' i hW ((chartTensorIso hg hU).hom.app W
      (sheafTensorSection (chartModule U g) (chartModule U g') W (x ⊗ₜ[Γ(X, W)] y))) =
        chartSections g i hW x * chartSections g' i hW y := by
  rw [chartTensorIso_section]
  simp only [chartSections_apply, chartSecMul_apply, map_mul]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- Pure tensors of the three original geometric factors, with precisely the
parentheses used by the independently defined target. -/
def serreTargetTripleSection (W : C.X.Opens)
    (x : Γ(arithmeticNormalDeterminant C, W)) (y : Γ(arithmeticAmbientCanonical C, W))
    (z : Γ(lineInverse L hL, W)) : Γ(arithmeticSerreTarget C L hL, W) :=
  sheafTensorSection (omegaAdj C) (lineInverse L hL) W
    (sheafTensorSection (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C) W
      (x ⊗ₜ[Γ(C.X, W)] y) ⊗ₜ[Γ(C.X, W)] z)

/-- The existing target chart isomorphism retains exactly the original three
factor coordinates. No unit is chosen after forming Ext. -/
theorem serreTargetCoordinates_tripleSection (t : serreTargetIndex C)
    (W : C.X.Opens) (hW : W ≤ serreTargetCover C L hL t)
    (x : Γ(arithmeticNormalDeterminant C, W)) (y : Γ(arithmeticAmbientCanonical C, W))
    (z : Γ(lineInverse L hL, W)) :
    (serreTargetCoordinates C L hL t).e W hW (serreTargetTripleSection C L hL W x y z) =
      ((serreTargetNormalCoordinates C L hL t).e W hW x *
        (serreTargetAmbientCoordinates C L hL t).e W hW y) *
          (serreTargetInverseCoordinates C L hL t).e W hW z := by
  let U := serreTargetCover C L hL
  let A := serreTargetNormalCoordinates C L hL
  let B := serreTargetAmbientCoordinates C L hL
  let D := serreTargetInverseCoordinates C L hL
  let hU := serreTargetCover_covers C L hL
  change chartSections (serreTargetCocycle C L hL) t hW
    ((chartTensorIso (fun _ _ => rfl) hU).hom.app W
      ((sheafTensorMap (tensorLineFrameIso U A B hU).hom (lineFrameIso U D hU).inv).app W
        (sheafTensorSection
          (sheafTensor (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C))
          (lineInverse L hL) W
          (sheafTensorSection (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C) W
            (x ⊗ₜ[Γ(C.X, W)] y) ⊗ₜ[Γ(C.X, W)] z)))) = _
  rw [sheafTensorSection_map (tensorLineFrameIso U A B hU).hom
      (lineFrameIso U D hU).inv W,
    chartTensorIso_section_coordinates,
    lineFrameIso_inv_coordinates]
  change tensorLineCoordinate U A B hU t W hW
    (sheafTensorSection (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C) W
      (x ⊗ₜ[Γ(C.X, W)] y)) * (D t).e W hW z = _
  rw [tensorLineCoordinate_tmul]

/-- Every actual target section has an explicit triple tensor expression on
an original Serre frame. This is only a local statement. -/
theorem serreTargetTripleSection_generators (t : serreTargetIndex C)
    (W : C.X.Opens) (hW : W ≤ serreTargetCover C L hL t)
    (z : Γ(arithmeticSerreTarget C L hL, W)) :
    serreTargetTripleSection C L hL W
      (((serreTargetNormalCoordinates C L hL t).e W hW).symm 1)
      (((serreTargetAmbientCoordinates C L hL t).e W hW).symm 1)
      (((serreTargetInverseCoordinates C L hL t).e W hW).symm
        ((serreTargetCoordinates C L hL t).e W hW z)) = z := by
  apply ((serreTargetCoordinates C L hL t).e W hW).injective
  rw [serreTargetCoordinates_tripleSection, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul, one_mul]

variable {L} {L' : C.X.Modules} (hL' : LocallyRankOne L') (f : L ⟶ L')

/-- The geometric target map acts on the literal triple tensor by the original
inverse evaluation map in the third factor. -/
theorem arithmeticSerreTargetMap_tripleSection (W : C.X.Opens)
    (x : Γ(arithmeticNormalDeterminant C, W)) (y : Γ(arithmeticAmbientCanonical C, W))
    (z : Γ(lineInverse L' hL', W)) :
    (arithmeticSerreTargetMap C hL hL' f).app W
      (serreTargetTripleSection C L' hL' W x y z) =
    serreTargetTripleSection C L hL W x y ((lineInverseMap hL hL' f).app W z) := by
  exact sheafTensorSection_map (𝟙 (omegaAdj C)) (lineInverseMap hL hL' f) W _ z

/-- On simultaneous original equation and omega frames, the actual target
map is multiplication by the original source morphism's frame scalar. -/
theorem arithmeticSerreTargetMap_coordinates
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) (x y : C.X)
    (W : C.X.Opens)
    (hW : W ≤ serreTargetCover C L hL (j, a, x))
    (hW' : W ≤ serreTargetCover C L' hL' (j, a, y))
    (z : Γ(arithmeticSerreTarget C L' hL', W)) :
    (serreTargetCoordinates C L hL (j, a, x)).e W hW
      ((arithmeticSerreTargetMap C hL hL' f).app W z) =
      (lineInverseOriginalCoordinates L' hL' y).e W
        (hW'.trans (serreTargetCover_le_inverse C L' hL' (j, a, y)))
        (f.app W (((lineInverseOriginalCoordinates L hL x).e W
          (hW.trans (serreTargetCover_le_inverse C L hL (j, a, x)))).symm 1)) *
      (serreTargetCoordinates C L' hL' (j, a, y)).e W hW' z := by
  conv_lhs => rw [← serreTargetTripleSection_generators C L' hL' (j, a, y) W hW' z]
  rw [arithmeticSerreTargetMap_tripleSection, serreTargetCoordinates_tripleSection]
  have hA : (serreTargetNormalCoordinates C L hL (j, a, x)).e W hW =
      (serreTargetNormalCoordinates C L' hL' (j, a, y)).e W hW' := rfl
  have hB : (serreTargetAmbientCoordinates C L hL (j, a, x)).e W hW =
      (serreTargetAmbientCoordinates C L' hL' (j, a, y)).e W hW' := rfl
  rw [hA, hB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul, one_mul]
  change chartSections (inverseLineFrameCocycle (lineInverseCover L hL)
      (lineInverseOriginalCoordinates L hL)) x
    (hW.trans (serreTargetCover_le_inverse C L hL (j, a, x)))
    ((lineInverseMap hL hL' f).app W _) = _
  rw [lineInverseMap_coordinates hL hL' f x y W
    (hW.trans (serreTargetCover_le_inverse C L hL (j, a, x)))
    (hW'.trans (serreTargetCover_le_inverse C L' hL' (j, a, y)))]
  change _ * (serreTargetInverseCoordinates C L' hL' (j, a, y)).e W hW'
    (((serreTargetInverseCoordinates C L' hL' (j, a, y)).e W hW').symm _) = _
  rw [LinearEquiv.apply_symm_apply]

end ArithCoh.SerreLambda
