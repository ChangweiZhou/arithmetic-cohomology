import FaltingsRRVerticalOwnIndexHaar
import FaltingsRRVerticalOwnCoordinateMap
import FaltingsRRVerticalH1CoherentImage
import FaltingsRRVerticalCoherentCovolumes
import FaltingsRRVerticalGenericOriginalIso
import FaltingsRRVerticalOriginalMixedImage
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RequestProject.FiniteHermitian.DeterminantMap

/-! SOURCE ONLY. Exact next original-carrier vertical chi application.
This file fixes the original maps/bases and the density subtraction. It does
not postulate a Jacobian, a determinant isometry, or the chi increment.
The actual rank, original mixed-map equality and exact index-Haar application
are already checked. Only the following actual volume readback is tested here,
not any new geometry or generic Haar theorem. The exact carrier application is registered for a bounded check; no final increment is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct BigOperators Matrix
local macro "verticalChiCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalActualMixedIndices
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiCoherent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalCoherentCovolumes
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateMap
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnH1%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalH1CoherentImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnIndexHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnIndexHaar
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
elab "ownCovMarker " msg:str : command => do
  let err ← IO.getStderr
  err.putStrLn msg.getString
  err.flush
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "S" => directVerticalOriginalRow C hregular hdim x v hx N hN



private abbrev verticalOwnE (q : Fin 2) :=
  (verticalOwnMap% verticalOwnMixedEquiv) C hregular hdim x v hx N hN q
private abbrev verticalOwnJ (q : Fin 2) :=
  |LinearMap.det (originalHRMixedCoordinateMap C M q
    ((verticalOwnMap% verticalOwnMatrix) C hregular hdim x v hx N hN q))|
private abbrev verticalOwnL (q : Fin 2) :=
  (verticalChiCoordinates% originalHRMixedLattice) C N hN q
private def verticalOwnImage (q : Fin 2) :=
  ZLattice.comap ℝ (verticalOwnL C N hN q)
    (verticalOwnE C hregular hdim x v hx N hN q).symm.toLinearMap

ownCovMarker "OWN COV: reached private instance verticalOwnLowerDiscrete"
private instance verticalOwnLowerDiscrete (q : Fin 2) :
    DiscreteTopology (verticalOwnL C N hN q) :=
  (verticalChiDensity% originalHRMixedLattice_isDiscrete) C N hN q
private instance verticalOwnLowerLattice (q : Fin 2) :
    IsZLattice ℝ (E := originalHRMixedSpace C N q) (verticalOwnL C N hN q) :=
  (verticalChiDensity% originalHRMixedLattice_isZLattice) C N hN q
ownCovMarker "OWN COV: reached private instance verticalOwnImageDiscrete"
private instance verticalOwnImageDiscrete (q : Fin 2) :
    DiscreteTopology (verticalOwnImage C hregular hdim x v hx N hN q) := by
  unfold verticalOwnImage
  infer_instance
private instance verticalOwnImageLattice (q : Fin 2) :
    IsZLattice ℝ (E := originalHRMixedSpace C M q)
      (verticalOwnImage C hregular hdim x v hx N hN q) := by
  unfold verticalOwnImage
  infer_instance

ownCovMarker "OWN COV: reached private instance verticalOwnBorel"
private instance verticalOwnBorel (L : C.X.Modules) (q : ℕ) :
    BorelSpace (originalHRMixedSpace C L q) := by
  exact @Pi.borelSpace (Fin (originalHRRank C L q))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
private instance verticalOwnPlainHaar (L : C.X.Modules) (q : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C L q)) := by
  exact @Measure.pi.isAddHaarMeasure (Fin (originalHRRank C L q))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

ownCovMarker "OWN COV: reached private theorem verticalOwnJ_pos"
private theorem verticalOwnJ_pos (q : Fin 2) :
    0 < verticalOwnJ C hregular hdim x v hx N hN q :=
  abs_pos.mpr ((verticalOwnMap% verticalOwnReal_det_ne_zero)
    C hregular hdim x v hx N hN q)

/- Exact Jacobian of the ORIGINAL vertical cohomology map, retaining its
actual independent lower and upper mixed coordinates. -/
ownCovMarker "OWN COV: reached private theorem verticalOwn_measurePreserving"
private theorem verticalOwn_measurePreserving (q : Fin 2) :
    MeasurePreserving (verticalOwnE C hregular hdim x v hx N hN q)
      (ENNReal.ofReal (verticalOwnJ C hregular hdim x v hx N hN q) • volume) volume := by
  let f := originalHRMixedCoordinateMap C M q
    ((verticalOwnMap% verticalOwnMatrix) C hregular hdim x v hx N hN q)
  have hf : LinearMap.det f ≠ 0 :=
    (verticalOwnMap% verticalOwnReal_det_ne_zero) C hregular hdim x v hx N hN q
  have hm : MeasurePreserving
      ((verticalOwnMap% verticalOwnMatrixEquiv) C hregular hdim x v hx N hN q)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨((verticalOwnMap% verticalOwnMatrixEquiv)
      C hregular hdim x v hx N hN q).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hi := (verticalOwnIndexHaar% verticalOwnIndex_measurePreserving)
    C hregular hdim x v hx N hN q
  have hi' : MeasurePreserving
      ((verticalOwnMap% verticalOwnIndexEquiv) C hregular hdim x v hx N hN q)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hi.measurable, ?_⟩
    rw [Measure.map_smul, hi.map_eq]
  exact hm.comp hi'

ownCovMarker "OWN COV: reached private theorem verticalOwnImage_comap"
private theorem verticalOwnImage_comap (q : Fin 2) :
    ZLattice.comap ℝ (verticalOwnImage C hregular hdim x v hx N hN q)
      (verticalOwnE C hregular hdim x v hx N hN q).toLinearMap =
        verticalOwnL C N hN q := by
  ext z
  change (verticalOwnE C hregular hdim x v hx N hN q).symm
      ((verticalOwnE C hregular hdim x v hx N hN q) z) ∈
      verticalOwnL C N hN q ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]

ownCovMarker "OWN COV: reached private theorem verticalOwnImage_covolume"
private theorem verticalOwnImage_covolume (q : Fin 2) :
    ZLattice.covolume (E := originalHRMixedSpace C M q)
      (verticalOwnImage C hregular hdim x v hx N hN q) volume =
      verticalOwnJ C hregular hdim x v hx N hN q *
        ZLattice.covolume (E := originalHRMixedSpace C N q)
          (verticalOwnL C N hN q) volume := by
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal (verticalOwnJ C hregular hdim x v hx N hN q) •
        (volume : Measure (originalHRMixedSpace C N q))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr (verticalOwnJ_pos C hregular hdim x v hx N hN q))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap
    (verticalOwnImage C hregular hdim x v hx N hN q) volume
    (ENNReal.ofReal (verticalOwnJ C hregular hdim x v hx N hN q) • volume)
    (verticalOwn_measurePreserving C hregular hdim x v hx N hN q)
  rw [verticalOwnImage_comap] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _
    (verticalOwnJ_pos C hregular hdim x v hx N hN q)] at hc
  exact hc.symm

/- The image whose volume is evaluated is the ORIGINAL integral row image. -/
ownCovMarker "OWN COV: reached private theorem verticalOwnImage_eq_range"
private theorem verticalOwnImage_eq_range (q : Fin 2) :
    (verticalOwnImage C hregular hdim x v hx N hN q :
      Set (originalHRMixedSpace C M q)) =
    Set.range (fun a : HR (baseHom C.f) N q =>
      (verticalChiCoordinates% originalHRMixedMap) C M hM q
        ((verticalChiIndex% verticalF) C hregular hdim x v hx N hN q a)) := by
  let e := verticalOwnE C hregular hdim x v hx N hN q
  let jN := (verticalChiCoordinates% originalHRMixedMap) C N hN q
  let jM := (verticalChiCoordinates% originalHRMixedMap) C M hM q
  let f := (verticalChiIndex% verticalF) C hregular hdim x v hx N hN q
  have hmap (a : HR (baseHom C.f) N q) : e (jN a) = jM (f a) := by
    change e.toLinearMap (jN a) = _
    rw [(verticalOwnMap% verticalOwnMixedEquiv_eq)]
    exact (verticalOwnMixed% verticalOriginalMixedMap_integral)
      C hregular hdim x v hx N hN q a
  ext z
  change e.symm z ∈ Set.range jN ↔ z ∈ Set.range (fun a => jM (f a))
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change jM (f a) = z
    exact (hmap a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply z))
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    change jN a = e.symm (jM (f a))
    exact (e.symm_apply_apply (jN a)).symm.trans (congrArg e.symm (hmap a))

ownCovMarker "OWN COV: reached private theorem verticalOwnImage_eq_coherent0"
private theorem verticalOwnImage_eq_coherent0 :
    verticalOwnImage C hregular hdim x v hx N hN 0 =
      (verticalChiCoherent% verticalCoherentLower0) C hregular hdim x v hx N hN := by
  apply SetLike.coe_injective
  exact verticalOwnImage_eq_range C hregular hdim x v hx N hN 0

ownCovMarker "OWN COV: reached private theorem verticalOwnImage_eq_coherent1"
private theorem verticalOwnImage_eq_coherent1 :
    verticalOwnImage C hregular hdim x v hx N hN 1 =
      (verticalChiCoherent% verticalCoherentLower1) C hregular hdim x v hx N hN := by
  apply SetLike.coe_injective
  rw [verticalOwnImage_eq_range,
    (verticalOwnH1% verticalOriginalH1_coherent_image)]
  rfl

ownCovMarker "OWN COV: exact source complete; separate import audit required"
end ArithCoh.Faltings.RiemannRochConstruction
