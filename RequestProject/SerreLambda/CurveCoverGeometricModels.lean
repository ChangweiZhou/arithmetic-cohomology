module

public import RequestProject.SerreLambda.CurveCechAnchorComparison
public import RequestProject.SerreLambda.CurveCoverModelLift

/-! An arbitrary genuine affine-cover model is realized on the original
geometric common Čech complex without changing its finite terms or differential.
The realization is obtained by actual common-cover restriction, a projective
lift, and the literal inverse section/convention equivalence. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

-- Rewrite finite identities and associativity propositionally before inserting
-- the large geometric section maps into a homotopy field.
theorem coverHom_comp_id
    {R A0 A1 B0 B1 : Type*} [CommRing R]
    [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
    [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
    {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} (f : TwoTermHom dA dB) :
    f.comp (TwoTermHom.id dA) = f := by
  apply TwoTermHom.ext' <;> simp only [TwoTermHom.comp_f0, TwoTermHom.comp_f1,
    TwoTermHom.id_f0, TwoTermHom.id_f1, LinearMap.comp_id]

theorem coverHom_comp_assoc
    {R A0 A1 B0 B1 D0 D1 E0 E1 : Type*} [CommRing R]
    [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
    [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
    [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
    [AddCommGroup E0] [Module R E0] [AddCommGroup E1] [Module R E1]
    {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}
    {dD : D0 →ₗ[R] D1} {dE : E0 →ₗ[R] E1}
    (f : TwoTermHom dA dB) (g : TwoTermHom dB dD) (h : TwoTermHom dD dE) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply TwoTermHom.ext' <;> rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
local instance curveCoverGeometricModels_isSeparated : C.X.IsSeparated :=
  arithmeticCurve_isSeparated C
local instance curveCoverGeometricModels_compactSpace : CompactSpace C.X :=
  arithmeticCurve_compactSpace C

attribute [local irreducible] cechRefineR curveAnchorOrderedEquiv curveCoverModelLiftMap

variable {𝔘 : FiniteAffineCover C.X}
  (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))

/-- Retain the actual finite complex and transport only its geometric
augmentation through a genuine affine-cover comparison. -/
def coverToCommonCechModel : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact {
    P0 := M.P0
    P1 := M.P1
    d := M.d
    toC := (curveAnchorOrderedEquiv C L).inv.comp
      (curveCoverModelLift L (baseHom C.f) (curveAnchorAffineCover C) M).toC
    quasiIso := (curveAnchorOrderedEquiv C L).symm.isQuasiIso.comp
      (curveCoverModelLift L (baseHom C.f) (curveAnchorAffineCover C) M).quasiIso
  }

/-- The finite identity relates the given model to its independently lifted
anchor realization, with the actual restriction homotopy as certificate. -/
def coverToCommonCechModel_witness :
    CurveCoverComparisonWitness L (baseHom C.f) M
      (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M))
      (TwoTermHom.id M.d) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact {
    cover := affineCommonRefinement 𝔘 (curveAnchorAffineCover C)
    sourceIndex := Prod.fst
    targetIndex := Prod.snd
    source_le _ := inf_le_left
    target_le _ := inf_le_right
    homotopy := by
      let A := curveCoverModelLift L (baseHom C.f) (curveAnchorAffineCover C) M
      have H := ((curveAnchorOrderedEquiv C L).invHomId.compRight (e := A.toC)).compLeft
        (e := cechRefineR (baseHom C.f)
          (𝔘 := curveAnchorAffineCover C)
          (𝔙 := affineCommonRefinement 𝔘 (curveAnchorAffineCover C))
          Prod.snd (fun _ => inf_le_right))
      exact H.trans (curveCoverModelLiftHomotopy L (baseHom C.f) (curveAnchorAffineCover C) M)
  }

set_option maxHeartbeats 800000 in
/-- Reversing that same identity certificate introduces no new comparison. -/
def coverToCommonCechModel_reverseWitness :
    CurveCoverComparisonWitness L (baseHom C.f)
      (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M)) M
      (TwoTermHom.id M.d) where
  cover := affineCommonRefinement 𝔘 (curveAnchorAffineCover C)
  sourceIndex := Prod.snd
  targetIndex := Prod.fst
  source_le _ := inf_le_right
  target_le _ := inf_le_left
  homotopy := by
    simpa only [coverHom_comp_id] using
      (coverToCommonCechModel_witness C L hL M).homotopy.symm

theorem curveAnchorOrderedModel_toC
    (A : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    (curveAnchorOrderedModel C L A).toC =
      (curveAnchorOrderedEquiv C L).hom.comp A.toC := rfl

set_option maxHeartbeats 800000 in
/-- A genuine S4 comparison on the original common complex also has an actual
cover certificate after the section/convention equivalence. -/
def curveAnchorModelComparison_witness
    (A B : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    CurveCoverComparisonWitness L (baseHom C.f)
      (curveAnchorOrderedModel C L A) (curveAnchorOrderedModel C L B)
      (projectiveModel_comparison A B) where
  cover := curveAnchorAffineCover C
  sourceIndex := id
  targetIndex := id
  source_le _ := le_rfl
  target_le _ := le_rfl
  homotopy := by
    have H := ((projectiveModel_comparison_spec A B).some.compLeft
      (e := (curveAnchorOrderedEquiv C L).hom)).compLeft
        (e := cechRefineR (baseHom C.f)
          (𝔘 := curveAnchorAffineCover C) (𝔙 := curveAnchorAffineCover C)
          id (fun _ => le_rfl))
    simpa only [curveAnchorOrderedModel_toC, coverHom_comp_assoc] using H

-- Each QC-dependent statement derives its class locally from hL.
-- The type-level letI is a definition, not an additional caller hypothesis.
/-- The original S4 comparison out of the lifted common realization is a
geometrically certified comparison of the original cover models. -/
theorem coverToCommonCechModel_sourceComparison
    (P : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    Nonempty (TwoTermHomotopy
      (projectiveModel_comparison (coverToCommonCechModel C L hL M) P)
      (curveCoverModelComparison L (baseHom C.f) M (curveAnchorOrderedModel C L P))) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelComparison_unique L (baseHom C.f) M (curveAnchorOrderedModel C L P) _
      ((curveAnchorModelComparison_witness C L (coverToCommonCechModel C L hL M) P).comp
        (coverToCommonCechModel_witness C L hL M))

/-- The original S4 comparison into the lifted realization has the reverse
actual cover certificate, on the same retained finite complex. -/
theorem coverToCommonCechModel_targetComparison
    (P : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    Nonempty (TwoTermHomotopy
      (projectiveModel_comparison P (coverToCommonCechModel C L hL M))
      (curveCoverModelComparison L (baseHom C.f) (curveAnchorOrderedModel C L P) M)) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelComparison_unique L (baseHom C.f) (curveAnchorOrderedModel C L P) M _
      ((coverToCommonCechModel_reverseWitness C L hL M).comp
        (curveAnchorModelComparison_witness C L P (coverToCommonCechModel C L hL M)))

section Determinants
variable
  (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)

/-- Passing to the common geometric realization leaves the integral line
literally fixed, because the finite complex itself was retained. -/
theorem coverToCommonCechModel_determinant :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    curveCoverModelDeterminant L (baseHom C.f) M
      (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M)) p0 p1 p0 p1 =
        LinearEquiv.refl (𝓞 K) (LambdaLine p0.lattice p1.lattice) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact (curveCoverModelDeterminant_unique L (baseHom C.f) M
      (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M)) p0 p1 p0 p1
      (TwoTermHom.id M.d) (isQuasiIso_id M.d)
      (coverToCommonCechModel_witness C L hL M)).symm.trans
        (twoTermDetTransport_id p0 p1 M.d)

theorem coverToCommonCechModel_reverseDeterminant :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    curveCoverModelDeterminant L (baseHom C.f)
      (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M)) M p0 p1 p0 p1 =
        LinearEquiv.refl (𝓞 K) (LambdaLine p0.lattice p1.lattice) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact (curveCoverModelDeterminant_unique L (baseHom C.f)
      (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M)) M p0 p1 p0 p1
      (TwoTermHom.id M.d) (isQuasiIso_id M.d)
      (coverToCommonCechModel_reverseWitness C L hL M)).symm.trans
        (twoTermDetTransport_id p0 p1 M.d)

/-- The anchor realization identifies original S4 determinant comparisons
with actual common-cover determinant comparisons. -/
theorem curveAnchorModelDeterminant_eq
    (A B : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
    (a0 : IntegralDeterminantData (𝓞 K) K A.P0)
    (a1 : IntegralDeterminantData (𝓞 K) K A.P1)
    (b0 : IntegralDeterminantData (𝓞 K) K B.P0)
    (b1 : IntegralDeterminantData (𝓞 K) K B.P1) :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    curveCoverModelDeterminant L (baseHom C.f) (curveAnchorOrderedModel C L A)
      (curveAnchorOrderedModel C L B) a0 a1 b0 b1 =
        modelDeterminantComparison A B a0 a1 b0 b1 := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact (curveCoverModelDeterminant_unique L (baseHom C.f)
      (curveAnchorOrderedModel C L A) (curveAnchorOrderedModel C L B) a0 a1 b0 b1
      (projectiveModel_comparison A B) (projectiveModel_comparison_isQuasiIso A B)
      (curveAnchorModelComparison_witness C L A B)).symm

variable (P : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (q0 : IntegralDeterminantData (𝓞 K) K P.P0)
  (q1 : IntegralDeterminantData (𝓞 K) K P.P1)

/-- Source-cover transport equals the comparison of its actual original
common-Čech realization, not an abstract cohomology comparison. -/
theorem coverToCommonCechModel_sourceDeterminant :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    curveCoverModelDeterminant L (baseHom C.f) M (curveAnchorOrderedModel C L P)
      p0 p1 q0 q1 =
    modelDeterminantComparison (coverToCommonCechModel C L hL M) P p0 p1 q0 q1 := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  have h := curveCoverModelDeterminant_comp L (baseHom C.f) M
    (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M))
    (curveAnchorOrderedModel C L P) p0 p1 p0 p1 q0 q1
  rw [coverToCommonCechModel_determinant, LinearEquiv.refl_trans,
    curveAnchorModelDeterminant_eq C L hL] at h
  exact h.symm

/-- The reverse comparison obeys the same identification on the target side. -/
theorem coverToCommonCechModel_targetDeterminant :
    letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
    curveCoverModelDeterminant L (baseHom C.f) (curveAnchorOrderedModel C L P) M
      q0 q1 p0 p1 =
    modelDeterminantComparison P (coverToCommonCechModel C L hL M) q0 q1 p0 p1 := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  have h := curveCoverModelDeterminant_comp L (baseHom C.f)
    (curveAnchorOrderedModel C L P)
    (curveAnchorOrderedModel C L (coverToCommonCechModel C L hL M)) M q0 q1 p0 p1 p0 p1
  rw [coverToCommonCechModel_reverseDeterminant, LinearEquiv.trans_refl,
    curveAnchorModelDeterminant_eq C L hL] at h
  exact h.symm

end Determinants
end ArithCoh.SerreLambda
