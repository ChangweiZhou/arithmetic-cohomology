import FaltingsRRActualResidueChartCovariance

/-! SAME original tensor-frame coefficient covariance, immediately consumed
by coefficient/J overlap equality and global residueH0/trace-dual descent in
intrinsic arithmetic-surface Faltings–Riemann–Roch. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem tensorCoordinate_transition {X : Scheme.{0}} {F G : X.Modules}
    {ι : Type} (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i)) (hU : (⨆ i,U i) = ⊤)
    (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : Γ(sheafTensor F G,W)) :
    tensorLineCoordinate U A B hU i W hi s =
      (lineTransition (A i) (A j) W hi hj * lineTransition (B i) (B j) W hi hj) *
        tensorLineCoordinate U A B hU j W hj s := by
  change chartSections _ i hi ((tensorLineFrameIso U A B hU).hom.app W s) = _
  rw [chartSections_transition _ i j (le_inf hi hj)]
  change resO (le_inf hi hj)
    (lineTransition (A i) (A j) (U i ⊓ U j) inf_le_left inf_le_right *
      lineTransition (B i) (B j) (U i ⊓ U j) inf_le_left inf_le_right) * _ = _
  rw [map_mul,lineTransition_res,lineTransition_res]
  rfl

private theorem monoSame_transition {X : Scheme.{0}} {F : X.Modules}
    {T U V W : X.Opens} (A : ModuleTrivialOn F T)
    (hU : U ≤ T) (hV : V ≤ T) (hu : W ≤ U) (hv : W ≤ V) :
    lineTransition (A.mono hU) (A.mono hV) W hu hv = 1 := by
  change A.e W (hu.trans hU) ((A.e W (hv.trans hV)).symm 1) = 1
  exact LinearEquiv.apply_symm_apply _ _

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

/-- The original omegaAdj tensor frame has exactly the product of its
original normal-determinant and PN frame transitions. -/
theorem actualResidueOmegaCoordinates_transition (i j : actualResidueFrameIndex C)
    (W : C.X.Opens) (hi : W ≤ actualResidueFrameOpen C E i)
    (hj : W ≤ actualResidueFrameOpen C E j) :
    lineTransition (actualResidueOmegaCoordinates C E i) (actualResidueOmegaCoordinates C E j) W hi hj =
      lineTransition (actualResidueNormalCoordinates C E i) (actualResidueNormalCoordinates C E j) W hi hj *
        lineTransition (actualResidueAmbientCoordinates C E i) (actualResidueAmbientCoordinates C E j) W hi hj := by
  unfold lineTransition
  change tensorLineCoordinate (actualResidueFrameOpen C E) (actualResidueNormalCoordinates C E)
    (actualResidueAmbientCoordinates C E) (actualResidueFrameOpen_covers C E) i W hi _ = _
  rw [tensorCoordinate_transition _ _ _ _ i j W hi hj]
  change _ * (actualResidueOmegaCoordinates C E j).e W hj
    (((actualResidueOmegaCoordinates C E j).e W hj).symm 1) = _
  rw [LinearEquiv.apply_symm_apply,mul_one]
  rfl

/-- Every genuine original omegaAdj(E) section has EXACT three-factor
coefficient covariance; no chart scalar or transition interface is supplied. -/
theorem actualHorizontalResidueCoordinates_transition (i j : actualResidueFrameIndex C)
    (W : C.X.Opens) (hi : W ≤ actualResidueFrameOpen C E i)
    (hj : W ≤ actualResidueFrameOpen C E j)
    (s : Γ(actualHorizontalResidueLine C E,W)) :
    (actualHorizontalResidueCoordinates C E i).e W hi s =
      (lineTransition (actualResidueNormalCoordinates C E i) (actualResidueNormalCoordinates C E j) W hi hj *
        lineTransition (actualResidueAmbientCoordinates C E i) (actualResidueAmbientCoordinates C E j) W hi hj) *
        lineTransition (actualResidueInverseCoordinates C E i) (actualResidueInverseCoordinates C E j) W hi hj *
          (actualHorizontalResidueCoordinates C E j).e W hj s := by
  change tensorLineCoordinate (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
    (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E) i W hi s = _
  rw [tensorCoordinate_transition _ _ _ _ i j W hi hj,actualResidueOmegaCoordinates_transition]
  rfl

/-- Original inverse-Cartier coefficients retain the EXACT reversed
original ideal-line transition. -/
theorem actualResidueInverseCoordinates_transition (i j : actualResidueFrameIndex C)
    (W : C.X.Opens) (hi : W ≤ actualResidueFrameOpen C E i)
    (hj : W ≤ actualResidueFrameOpen C E j) :
    lineTransition (actualResidueInverseCoordinates C E i) (actualResidueInverseCoordinates C E j) W hi hj =
      lineTransition (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier j.2.2)
        (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier i.2.2) W
        (hj.trans inf_le_right) (hi.trans inf_le_right) := by
  unfold lineTransition
  change chartSections _ i.2.2 (hi.trans inf_le_right)
    ((chartSections _ j.2.2 (hj.trans inf_le_right)).symm 1) = _
  rw [chartSections_transition _ i.2.2 j.2.2
    (le_inf (hi.trans inf_le_right) (hj.trans inf_le_right)),LinearEquiv.apply_symm_apply,mul_one]
  change resO _ (lineTransition _ _ _ _ _) = _
  rw [lineTransition_res]
  rfl

/-- The EXACT same Cartier multiplier found in residueJ also multiplies
EVERY genuine original residue-line section's coordinate. -/
theorem actualHorizontalResidueCoordinates_Cartier (r : C.regularImmersion.ι)
    (a : Fin (C.dimension + 1)) (x y : C.X) (W : C.X.Opens)
    (hx : W ≤ actualResidueFrameOpen C E (r,a,x))
    (hy : W ≤ actualResidueFrameOpen C E (r,a,y))
    (s : Γ(actualHorizontalResidueLine C E,W)) :
    (actualHorizontalResidueCoordinates C E (r,a,y)).e W hy s =
      actualResidueCartierTransition C E x y W (hx.trans inf_le_right) (hy.trans inf_le_right) *
        (actualHorizontalResidueCoordinates C E (r,a,x)).e W hx s := by
  have hn : lineTransition (actualResidueNormalCoordinates C E (r,a,y))
      (actualResidueNormalCoordinates C E (r,a,x)) W hy hx = 1 := by
    unfold actualResidueNormalCoordinates
    apply monoSame_transition
  have ha : lineTransition (actualResidueAmbientCoordinates C E (r,a,y))
      (actualResidueAmbientCoordinates C E (r,a,x)) W hy hx = 1 := by
    unfold actualResidueAmbientCoordinates
    apply monoSame_transition
  rw [actualHorizontalResidueCoordinates_transition,hn,ha,one_mul,one_mul,
    actualResidueInverseCoordinates_transition]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
