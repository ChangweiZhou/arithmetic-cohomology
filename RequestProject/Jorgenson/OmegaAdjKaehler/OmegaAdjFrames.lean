import RequestProject.Jorgenson.OmegaAdjKaehler.AdjunctionComparison
import RequestProject.Jorgenson.ForwardDeligneDualLineDerivative
import RequestProject.SerreLambda.SerreTargetFramesOmega
import RequestProject.SerreLambda.ExtAtlasFrameTransition

/-!
# Scaled frames and the arithmetic `omegaAdj` frames

`scaleFrame`: a frame with its coordinate multiplied by a unit; transitions
(`lineTransition_scaleFrame`). `omegaAdjFrame C j a`: the `omegaAdj` frame on
`U_j ∩ D₊(x_a)` (normal-determinant chart frame ⊗ pulled-back `O(-N-1)` generator), and
`omegaAdjFrame_transition`: on `X ∩ W` its transition is the image of
`T_{ab} · det A_{jk}` (`PNTwist (-N-1)` cocycle times atlas equation determinant), the same
factor as in `isAdjunctionDerivation_compare`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves ArithCoh.Jorgenson.DeligneDualLine

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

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

section OmegaFrames

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)

local notation "P" => space (𝓞 K) C.dimension

local instance : IsClosedImmersion C.embedding := C.closed
local instance : (immersionIdealSheaf C.embedding).IsQuasicoherent :=
  arithmeticIdeal_isQuasicoherent C.toProjectiveFlatRelativeCurve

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

theorem omegaCoefficientTransition_eq (V : (P).Opens) (a b : Fin (C.dimension + 1))
    (ha : V ≤ standardOpen (𝓞 K) C.dimension a) (hb : V ≤ standardOpen (𝓞 K) C.dimension b) :
    omegaCoefficientTransition (𝓞 K) C.dimension V a b ha hb =
      resO (le_inf ha hb)
        ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) := by
  have hn : (-((C.dimension : ℤ) + 1)) = -((C.dimension + 1 : ℕ) : ℤ) := by push_cast; ring
  unfold omegaCoefficientTransition twistCoord twistChartSections
  have h := chartSections_transition (coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1)))
    a b (le_inf ha hb)
    ((chartSections (coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1))) b hb).symm 1)
  rw [LinearEquiv.apply_symm_apply, mul_one] at h
  rw [← hn]
  exact h

/-- **The `omegaAdj` frame transition** on `X ∩ W`: `T_{ab} · det A_{jk}` pulled back. -/
theorem omegaAdjFrame_transition (j k : C.regularImmersion.ι) (a b : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (hk : W ≤ C.regularImmersion.U k) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (hb : W ≤ standardOpen (𝓞 K) C.dimension b) :
    lineTransition (omegaAdjFrame C j a) (omegaAdjFrame C k b) (C.embedding ⁻¹ᵁ W)
        (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono ha))
        (le_inf (C.embedding.preimage_mono hk) (C.embedding.preimage_mono hb)) =
      C.embedding.app W (resO (le_inf ha hb)
          ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) *
        (atlasEquationMatrix C.regularImmersion j k hW hj hk).det) := by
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
      C.embedding.app W (atlasEquationMatrix C.regularImmersion j k hW hj hk).det := by
    rw [serreChartCoordinates_transition]
    rw [show (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition j k =
      (frameTransitionMatrix (conormalCover C) (conormalCoordinates C) k j
        (conormalCover C j ⊓ conormalCover C k) inf_le_right inf_le_left).det from rfl]
    rw [frameTransitionDet_res]
    have hm := atlasConormalFrameTransition_eq_matrix C.regularImmersion j k hj hk
      (atlasEquationMatrix C.regularImmersion j k hW hj hk)
      (atlasEquationMatrix_spec C.regularImmersion j k hW hj hk)
    rw [show frameTransitionMatrix (conormalCover C) (conormalCoordinates C) k j
        (C.embedding ⁻¹ᵁ W) _ _ = _ from hm]
    simpa only [RingHom.mapMatrix_apply, Matrix.det_transpose] using
      ((C.embedding.app W).hom.map_det (atlasEquationMatrix C.regularImmersion j k hW hj hk).transpose).symm
  have hω := serreTargetAmbientFrame_transition C a b W ha hb
  rw [hn, lineTransition_mono', hω, omegaCoefficientTransition_eq, map_mul, mul_comm]

end OmegaFrames

end ArithCoh.Jorgenson.OmegaAdjKaehler
