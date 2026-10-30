import FaltingsRRActualGlobalTensorFrameAPI
import FaltingsRRActualResidueRawFrame

/-! Exact original raw omegaAdj frame used by the accepted global map,
with the existing normalized tensor/frame definitions, in the native
arithmetic Green source environment. Immediate consumer: SAME-e/raw-frame
point coefficient and canonical tensor metric; no compatibility premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean
open scoped TensorProduct
namespace ArithCoh.SerreLambda
section
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
def serreChartCoordinates (g : ChartCocycle U) (j : ι) :
    ModuleTrivialOn (chartModule U g) (U j) where
  e _W hW := chartSections g j hW
  res _W _W' hW h s := chartSections_res g j hW h s

/-- Refinement of these coordinates retains the literal original cocycle. -/
theorem serreChartCoordinates_transition (g : ChartCocycle U) (j k : ι)
    {V V' : X.Opens} (hV : V ≤ U j) (hV' : V' ≤ U k)
    (W : X.Opens) (hj : W ≤ V) (hk : W ≤ V') :
    lineTransition ((serreChartCoordinates g j).mono hV)
        ((serreChartCoordinates g k).mono hV') W hj hk =
      resO (le_inf (hj.trans hV) (hk.trans hV')) (g.transition j k) := by
  change chartSections g j (hj.trans hV)
      ((chartSections g k (hk.trans hV')).symm 1) = _
  rw [chartSections_transition g j k
    (le_inf (hj.trans hV) (hk.trans hV')),
    LinearEquiv.apply_symm_apply, mul_one]

end
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
def serreTargetAmbientFrame (a : Fin (C.dimension + 1)) :
    (arithmeticAmbientCanonical C).restrict
        (C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension a).ι ≅
      SheafOfModules.unit
        (C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension a).toScheme.ringCatSheaf :=
  pullbackLocalFrame C.embedding (omegaPN (𝓞 K) C.dimension)
    (standardOpen (𝓞 K) C.dimension a)
    (PNTwist_restrict (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1)) a)

end ArithCoh.SerreLambda
namespace ArithCoh.Jorgenson.DeligneDualLine
def mulEquivOfInv {R : Type*} [CommRing R] (t t' : R) (h : t * t' = 1) : R ≃ₗ[R] R where
  toFun r := t * r
  invFun r := t' * r
  map_add' := mul_add t
  map_smul' a r := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv r := by
    change t' * (t * r) = r
    rw [← mul_assoc, mul_comm t' t, h, one_mul]
  right_inv r := by
    change t * (t' * r) = r
    rw [← mul_assoc, h, one_mul]

end ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.DeligneDualLine
section Scale
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

/-- A frame with its coordinate multiplied by a unit `t` (inverse `t'`). -/
def scaleFrame (A : ModuleTrivialOn F U) (t t' : Γ(X, U)) (h : t * t' = 1) : ModuleTrivialOn F U where
  e W hW := (A.e W hW).trans (mulEquivOfInv (resO hW t) (resO hW t')
    (by rw [← map_mul, h, map_one]))
  res W W' hW h' s := by
    change resO (h'.trans hW) t * A.e W' _ _ = resO h' (resO hW t * A.e W hW s)
    rw [A.res W W' hW h', map_mul, resO_resO]

theorem scaleFrame_e (A : ModuleTrivialOn F U) (t t' : Γ(X, U)) (h : t * t' = 1)
    (W : X.Opens) (hW : W ≤ U) (s : Γ(F, W)) :
    (scaleFrame A t t' h).e W hW s = resO hW t * A.e W hW s := rfl

theorem lineTransition_scaleFrame {V : X.Opens} (A : ModuleTrivialOn F U) (t t' : Γ(X, U))
    (h : t * t' = 1) (B : ModuleTrivialOn F V) (s s' : Γ(X, V)) (h' : s * s' = 1)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) :
    lineTransition (scaleFrame A t t' h) (scaleFrame B s s' h') W hU hV =
      resO hU t * resO hV s' * lineTransition A B W hU hV := by
  have hs : ((scaleFrame B s s' h').e W hV).symm 1 = resO hV s' • (B.e W hV).symm 1 := by
    rw [LinearEquiv.symm_apply_eq, scaleFrame_e, map_smul, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one, ← map_mul, h', map_one]
  change (scaleFrame A t t' h).e W hU (((scaleFrame B s s' h').e W hV).symm 1) = _
  rw [hs, scaleFrame_e, map_smul, smul_eq_mul]
  change _ = resO hU t * resO hV s' * A.e W hU ((B.e W hV).symm 1)
  ring

end Scale

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
theorem lineTransition_mono' {X : Scheme.{0}} {F : X.Modules} {U U' V V' : X.Opens}
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V) (h : U' ≤ U) (h' : V' ≤ V)
    (W : X.Opens) (hU : W ≤ U') (hV : W ≤ V') :
    lineTransition (A.mono h) (B.mono h') W hU hV = lineTransition A B W (hU.trans h) (hV.trans h') :=
  rfl

/-- The arithmetic frame of `omegaAdj` on `U_j ∩ D₊(x_a)`: normal-determinant chart frame
tensor the pulled-back chart generator of `omegaPN = O(-N-1)`. -/
def omegaAdjFrame (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) :
    ModuleTrivialOn (omegaAdj C) (conormalCover C j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension a) :=
  tensorFrame (arithmeticNormalDeterminant_locallyRankOne C)
    (arithmeticAmbientCanonical_locallyRankOne C)
    ((serreChartCoordinates (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
      j).mono inf_le_left)
    ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C a)).mono inf_le_right)


end ArithCoh.Jorgenson.OmegaAdjKaehler
