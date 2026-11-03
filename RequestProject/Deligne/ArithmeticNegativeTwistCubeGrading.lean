import RequestProject.Deligne.ArithmeticNegativeTwistCube
import RequestProject.Deligne.GradedLine

/-! Deligne7.4/9.7 immediate grading consumer on the ORIGINAL arithmetic
negative-twist cube. The degree reads the original finite-projective complex
TERMS. Its generic determinant-data ranks are PROVED equal to rankAtStalk at
EVERY prime of O_K; no arbitrary-ring constant-rank assumption is made.
Actual negative-Cartier insertion computes the degree increment, and actual
support rank independence gives degree zero for P(I_E,L) and the cube equality.

The existing GrLine category bundles the SAME arithmetic lambda/pairing lines.
The graded cube's WHOLE underlying linear map is the published original cube.
One output-order Koszul comparison is proved: its actual degree-zero divisor
factor braids by ordinary commutation. This is NOT all graded/model/embedding/
base-change/iterated-divisor coherence or a derived-RGamma identification.
No new cohomology model, Haar/RR/Mumford endpoint or correcting scalar occurs;
full H1/torsion remain in the original finite-projective model terms. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {R F M : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
private theorem nativeData_hasRank (d : IntegralDeterminantData R F M) :
    HasRank (R := R) M d.rank := by
  letI := Module.finitePresentation_of_projective R M
  intro p
  let q : PrimeSpectrum F := ⟨⊥, Ideal.isPrime_bot⟩
  have hconst := (Module.isLocallyConstant_rankAtStalk (R := R) (M := M)).apply_eq_of_preconnectedSpace
    p (q.comap (algebraMap R F))
  have hbase := Module.rankAtStalk_baseChange (R := R) (M := M) q
  have hfree := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := F) (M := F ⊗[R] M)) q
  have hdim : Module.finrank F (F ⊗[R] M) = d.rank := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis d.basis
  exact hconst.trans (hbase.symm.trans (hfree.trans hdim))
end ArithCoh.Deligne

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

-- The degree of the ORIGINAL finite-projective TERMS; no H0/H1 replacement.
def arithmeticLambdaModelDegree (L : C.X.Modules) (hL : LocallyRankOne L) : ℤ :=
  ((integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0).rank : ℤ) -
  (integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1).rank

theorem arithmeticLambdaModelDegree_iso {L M : C.X.Modules}
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) (e : L ≅ M) :
    arithmeticLambdaModelDegree C L hL = arithmeticLambdaModelDegree C M hM := by
  let A := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let B := commonCechFiniteModel C.toProjectiveFlatRelativeCurve M hM
  let u := commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom
  have hu := commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e
  let f := modelComparisonAlong A B u
  have hf := modelComparisonAlong_isQuasiIso A B u hu
  let p0 := integralDeterminantData (𝓞 K) K A.P0
  let p1 := integralDeterminantData (𝓞 K) K A.P1
  let q0 := integralDeterminantData (𝓞 K) K B.P0
  let q1 := integralDeterminantData (𝓞 K) K B.P1
  have h := coneRankEquality p0 p1 q0 q1 f hf (chooseIntegralConeSection f hf)
  change (p0.rank : ℤ) - p1.rank = (q0.rank : ℤ) - q1.rank
  omega

theorem arithmeticLambdaModelDegree_insertion (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticLambdaModelDegree C N hN -
      arithmeticLambdaModelDegree C (twistDown E.ι N) (locallyRankOne_twistDown E.ι N E.cartier hN) =
    ((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank : ℤ) := by
  let A := commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN)
  let B := commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN
  let ex := curveInsertionExact C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH0_finite C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve E N hN
  let T := ExtensionModel.middleModel ex A
  let p0 := integralDeterminantData (𝓞 K) K A.P0
  let p1 := integralDeterminantData (𝓞 K) K A.P1
  let b0 := integralDeterminantData (𝓞 K) K T.P0
  let c0 := curveInsertionQuotientData C.toProjectiveFlatRelativeCurve E N hN
  let q0 := integralDeterminantData (𝓞 K) K B.P0
  let q1 := integralDeterminantData (𝓞 K) K B.P1
  have hr := rowRankEquality p0 b0 c0 (ExtensionModel.finiteRow0 (dC :=
    commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N)) A)
    (ExtensionModel.finiteRow0 (dC :=
      commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N)) A).chooseSection
  let u := ArithCoh.TwoTermHom.id
    (commonCechTruncation C.toProjectiveFlatRelativeCurve N)
  let f := modelComparisonAlong T B u
  have hf := modelComparisonAlong_isQuasiIso T B u (ArithCoh.isQuasiIso_id _)
  have hc := coneRankEquality b0 p1 q0 q1 f hf (chooseIntegralConeSection f hf)
  have hq : c0.rank = (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank := rfl
  change ((q0.rank : ℤ) - q1.rank) - ((p0.rank : ℤ) - p1.rank) = _
  omega
end ArithCoh.Deligne
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
def arithmeticPairingModelDegree (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N) : ℤ :=
  arithmeticLambdaModelDegree C (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN) -
    arithmeticLambdaModelDegree C N hN - arithmeticLambdaModelDegree C L hL +
    arithmeticLambdaModelDegree C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)

theorem arithmeticNegativePairingModelDegree_zero (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticPairingModelDegree C
      (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN = 0 := by
  let O := SheafOfModules.unit C.X.ringCatSheaf
  let hO := locallyRankOne_unit C.X
  let I := twistDown E.ι O
  let hI := locallyRankOne_twistDownUnit E
  let hNm := locallyRankOne_twistDown E.ι N E.cartier hN
  have hi := arithmeticLambdaModelDegree_iso C
    (sheafTensor_locallyRankOne I N hI hN) hNm (twistDownTensorIso E.ι N hN)
  have hn := arithmeticLambdaModelDegree_insertion C E N hN
  have ho := arithmeticLambdaModelDegree_insertion C E O hO
  have hr := (arithmeticSupportedDeterminantRank C E N hN).trans
    (arithmeticSupportedDeterminantRank C E O hO).symm
  change arithmeticLambdaModelDegree C O hO - arithmeticLambdaModelDegree C I hI = _ at ho
  change arithmeticLambdaModelDegree C (sheafTensor I N) _ -
    arithmeticLambdaModelDegree C N hN - arithmeticLambdaModelDegree C I hI +
    arithmeticLambdaModelDegree C O hO = 0
  rw [hi]
  omega

theorem arithmeticNegativeTwistCube_degree (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) :
    arithmeticPairingModelDegree C L (twistDown E.ι N) hL
      (locallyRankOne_twistDown E.ι N E.cartier hN) =
    arithmeticPairingModelDegree C L N hL hN +
      arithmeticPairingModelDegree C
        (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
        (locallyRankOne_twistDownUnit E) hL := by
  rw [arithmeticNegativePairingModelDegree_zero C E L hL, add_zero]
  let hT := sheafTensor_locallyRankOne L N hL hN
  let hNm := locallyRankOne_twistDown E.ι N E.cartier hN
  have hb := arithmeticLambdaModelDegree_iso C
    (sheafTensor_locallyRankOne L (twistDown E.ι N) hL hNm)
    (locallyRankOne_twistDown E.ι (sheafTensor L N) E.cartier hT)
    (arithmeticBalancedNegativeTwist C E L N hL hN)
  have hn := arithmeticLambdaModelDegree_insertion C E N hN
  have ht := arithmeticLambdaModelDegree_insertion C E (sheafTensor L N) hT
  have hr := (arithmeticSupportedDeterminantRank C E N hN).trans
    (arithmeticSupportedDeterminantRank C E (sheafTensor L N) hT).symm
  unfold arithmeticPairingModelDegree
  rw [hb]
  omega
end ArithCoh.Deligne
namespace ArithCoh.Deligne
open MonoidalCategory
attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

theorem arithmeticLambdaModelDegree_stalk (L : C.X.Modules) (hL : LocallyRankOne L)
    (p : PrimeSpectrum (𝓞 K)) :
    arithmeticLambdaModelDegree C L hL =
      (Module.rankAtStalk (R := 𝓞 K)
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0 p : ℤ) -
      Module.rankAtStalk (R := 𝓞 K)
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1 p := by
  let M := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let d0 := integralDeterminantData (𝓞 K) K M.P0
  let d1 := integralDeterminantData (𝓞 K) K M.P1
  have h0 := nativeData_hasRank d0 p
  have h1 := nativeData_hasRank d1 p
  change (d0.rank : ℤ) - d1.rank = _
  rw [h0,h1]

def arithmeticModelGradedLambda (L : C.X.Modules) (hL : LocallyRankOne L) : GrLine (𝓞 K) where
  deg := LocallyConstant.const _ (arithmeticLambdaModelDegree C L hL)
  L := ModuleCat.of (𝓞 K) (arithmeticLambdaLine C L hL)
  inv := inferInstance

def arithmeticModelGradedPairing (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N) : GrLine (𝓞 K) :=
  (arithmeticModelGradedLambda C (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN) ⊗
      GrLine.dual (arithmeticModelGradedLambda C N hN)) ⊗
    (GrLine.dual (arithmeticModelGradedLambda C L hL) ⊗
      arithmeticModelGradedLambda C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))

theorem arithmeticModelGradedPairing_degree (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N) :
    (arithmeticModelGradedPairing C L N hL hN).deg =
      LocallyConstant.const _ (arithmeticPairingModelDegree C L N hL hN) := by
  ext p
  change arithmeticLambdaModelDegree C (sheafTensor L N) _ +
    -arithmeticLambdaModelDegree C N hN +
    (-arithmeticLambdaModelDegree C L hL + arithmeticLambdaModelDegree C
      (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)) =
      arithmeticPairingModelDegree C L N hL hN
  unfold arithmeticPairingModelDegree
  ring

private def actualNegativeTwistCubeModuleIso (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) :
    (arithmeticModelGradedPairing C L (twistDown E.ι N) hL
      (locallyRankOne_twistDown E.ι N E.cartier hN)).L ≅
    (arithmeticModelGradedPairing C L N hL hN ⊗
      arithmeticModelGradedPairing C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
        (locallyRankOne_twistDownUnit E) hL).L := by
  let X := arithmeticModelGradedPairing C L (twistDown E.ι N) hL
    (locallyRankOne_twistDown E.ι N E.cartier hN)
  let Y := arithmeticModelGradedPairing C L N hL hN ⊗
    arithmeticModelGradedPairing C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
      (locallyRankOne_twistDownUnit E) hL
  let e : X.L ≃ₗ[𝓞 K] Y.L := arithmeticNegativeTwistCube C E L N hL hN
  exact e.toModuleIso

def arithmeticModelGradedNegativeTwistCube (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) :
    arithmeticModelGradedPairing C L (twistDown E.ι N) hL
      (locallyRankOne_twistDown E.ι N E.cartier hN) ≅
    arithmeticModelGradedPairing C L N hL hN ⊗
      arithmeticModelGradedPairing C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
        (locallyRankOne_twistDownUnit E) hL := by
  refine GrLine.mkIso ?_ ?_
  · rw [GrLine.tensorObj_deg,arithmeticModelGradedPairing_degree,
      arithmeticModelGradedPairing_degree,arithmeticModelGradedPairing_degree]
    ext p
    exact arithmeticNegativeTwistCube_degree C E L N hL hN
  · exact actualNegativeTwistCubeModuleIso C E L N hL hN

/-- Closed comparison of the TWO PRODUCED original maps on EVERY
original source vector. This specification has no comparison/endpoint premise. -/
def arithmeticModelGradedNegativeTwistCubeUnderlying (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) : Prop :=
    let X := arithmeticModelGradedPairing C L (twistDown E.ι N) hL
      (locallyRankOne_twistDown E.ι N E.cartier hN)
    let Y := arithmeticModelGradedPairing C L N hL hN ⊗
      arithmeticModelGradedPairing C
        (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
        (locallyRankOne_twistDownUnit E) hL
    let e : X.L ≃ₗ[𝓞 K] Y.L := arithmeticNegativeTwistCube C E L N hL hN
    ∀ x : X.L,
      ((arithmeticModelGradedNegativeTwistCube C E L N hL hN).hom :
        GrLine.Hom X Y).iso.hom.hom x = e x
/-- The fully explicit closed EVERY-vector comparison above holds.
Its short named proposition keeps the public theorem indexed normally;
independent guards unfold it back to the original equality and carriers. -/
theorem arithmeticModelGradedNegativeTwistCube_underlying (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) :
    arithmeticModelGradedNegativeTwistCubeUnderlying C E L N hL hN := by
  unfold arithmeticModelGradedNegativeTwistCubeUnderlying
  intros X Y e x
  rfl
end ArithCoh.Deligne
namespace ArithCoh.Deligne
open MonoidalCategory
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
theorem arithmeticNegativeModelGradedPairing_degree_zero (E : RelEffCartierDivisor C.f)
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    (arithmeticModelGradedPairing C
      (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
      (locallyRankOne_twistDownUnit E) hL).deg = 0 := by
  rw [arithmeticModelGradedPairing_degree,arithmeticNegativePairingModelDegree_zero]
  rfl

private theorem gradedBraid_degreeZero {R : Type*} [CommRing R]
    (X Y : GrLine R) (hX : X.deg = 0) :
    GrLine.braidIso X Y = (TensorProduct.comm R X.L Y.L).toModuleIso := by
  have hs : GrLine.koz X.deg Y.deg = 1 := by
    unfold GrLine.koz
    rw [hX,zero_mul]
    apply sgn_of_even
    intro p
    exact ⟨0,rfl⟩
  unfold GrLine.braidIso
  rw [hs]
  have hu : (LinearEquiv.smulOfUnit (1 : Rˣ) :
      (Y.L ⊗[R] X.L) ≃ₗ[R] (Y.L ⊗[R] X.L)) = LinearEquiv.refl R _ := by
    apply LinearEquiv.ext
    intro z
    change (1 : R) • z = z
    exact one_smul R z
  rw [hu,LinearEquiv.trans_refl]

-- One ACTUAL Koszul comparison needed by the cube output-order diagrams.
-- It is not the full associativity/model/base-change coherence assertion.
theorem arithmeticNegativeTwistCube_output_braid (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) :
    GrLine.braidIso
      (arithmeticModelGradedPairing C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
        (locallyRankOne_twistDownUnit E) hL)
      (arithmeticModelGradedPairing C L N hL hN) =
    (TensorProduct.comm (𝓞 K)
      (arithmeticModelGradedPairing C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
        (locallyRankOne_twistDownUnit E) hL).L
      (arithmeticModelGradedPairing C L N hL hN).L).toModuleIso :=
  gradedBraid_degreeZero (R := 𝓞 K)
    (arithmeticModelGradedPairing C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
      (locallyRankOne_twistDownUnit E) hL)
    (arithmeticModelGradedPairing C L N hL hN)
    (arithmeticNegativeModelGradedPairing_degree_zero C E L hL)
end ArithCoh.Deligne
