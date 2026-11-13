import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import FaltingsOriginalArithmeticTorsionFinite

/-! literal original χ application. No new formal χ is defined.
The actual five-term lattice product is read back through the accepted original
H0/H1 Haar definition and its actual pointLambda density. No scalar compatibility,
isometry, volume equality, or desired increment is an input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct BigOperators Classical
local macro "chiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiBaseCovolume%" k:term:max : term => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalBaseHaarCovolume)
  `(@$id $k _ _)
local macro "chiCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiFirst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiLastVolume%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "chiProduct%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarProduct
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private abbrev originalChiPlainVolume (L : C.X.Modules) (hL : LocallyRankOne L) (q : ℕ) : ℝ :=
  ZLattice.covolume ((chiCoordinates% originalHRMixedLattice) C L hL q) volume
private abbrev originalChiTorsionOrder (L : C.X.Modules) (q : ℕ) : ℝ :=
  Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q))

private theorem originalChiPlainHaar (L : C.X.Modules) (q : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C L q)) := by
  exact @Measure.pi.isAddHaarMeasure (Fin (originalHRRank C L q))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private theorem originalChiPlainVolume_ne_zero (L : C.X.Modules)
    (hL : LocallyRankOne L) (q : ℕ) : originalChiPlainVolume C L hL q ≠ 0 := by
  letI := (chiDensity% originalHRMixedLattice_isDiscrete) C L hL q
  letI := (chiDensity% originalHRMixedLattice_isZLattice) C L hL q
  letI := originalChiPlainHaar C L q
  exact ZLattice.covolume_ne_zero (E := originalHRMixedSpace C L q) _ volume

private theorem originalChiTorsionOrder_ne_zero (L : C.X.Modules)
    (hL : LocallyRankOne L) (q : ℕ) : originalChiTorsionOrder C L q ≠ 0 := by
  letI := originalArithmeticHqTorsion_finite C L hL q
  exact_mod_cast (Nat.card_pos.ne' : Nat.card
    (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)) ≠ 0)

private theorem originalChiReferenceVolume (L : C.X.Modules)
    (hL : LocallyRankOne L) (q : ℕ) :
    ZLattice.covolume ((chiCoordinates% originalHRMixedLattice) C L hL q)
        ((chiDensity% originalHRReferenceHaar) C L q) =
      (2 : ℝ) ^ (InfinitePlace.nrComplexPlaces K * originalHRRank C L q) *
        originalChiPlainVolume C L hL q := by
  letI := (chiDensity% originalHRMixedLattice_isDiscrete) C L hL q
  letI := (chiDensity% originalHRMixedLattice_isZLattice) C L hL q
  letI := originalChiPlainHaar C L q
  exact ActualRR.actualHaarCovolume_smul (E := originalHRMixedSpace C L q) _ volume _
    (pow_pos (by norm_num) _)

/-- Expansion on the literal HR carriers; both torsion terms are retained. -/
private theorem originalReferenceHaarChi_unscaled (L : C.X.Modules)
    (hL : LocallyRankOne L) :
    (chiDensity% originalReferenceHaarChi) C L hL =
      -Real.log (originalChiPlainVolume C L hL 0) + Real.log (originalChiTorsionOrder C L 0) +
      Real.log (originalChiPlainVolume C L hL 1) - Real.log (originalChiTorsionOrder C L 1) +
      ((originalHRRank C L 0 : ℝ) - originalHRRank C L 1) *
        (Real.log (chiBaseCovolume% K) -
          (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log 2) := by
  have hv0 := originalChiPlainVolume_ne_zero C L hL 0
  have hv1 := originalChiPlainVolume_ne_zero C L hL 1
  have ht0 := originalChiTorsionOrder_ne_zero C L hL 0
  have ht1 := originalChiTorsionOrder_ne_zero C L hL 1
  have hp0 : (2 : ℝ) ^ (InfinitePlace.nrComplexPlaces K * originalHRRank C L 0) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hp1 : (2 : ℝ) ^ (InfinitePlace.nrComplexPlaces K * originalHRRank C L 1) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  change -Real.log (ZLattice.covolume ((chiCoordinates% originalHRMixedLattice) C L hL 0)
      ((chiDensity% originalHRReferenceHaar) C L 0) / originalChiTorsionOrder C L 0) +
    Real.log (ZLattice.covolume ((chiCoordinates% originalHRMixedLattice) C L hL 1)
      ((chiDensity% originalHRReferenceHaar) C L 1) / originalChiTorsionOrder C L 1) +
    ((originalHRRank C L 0 : ℝ) - originalHRRank C L 1) *
      Real.log (chiBaseCovolume% K) = _
  rw [originalChiReferenceVolume C L hL 0, originalChiReferenceVolume C L hL 1,
    Real.log_div (mul_ne_zero hp0 hv0) ht0, Real.log_div (mul_ne_zero hp1 hv1) ht1,
    Real.log_mul hp0 hv0, Real.log_mul hp1 hv1, Real.log_pow, Real.log_pow]
  push_cast
  ring

#print axioms originalReferenceHaarChi_unscaled

end ArithCoh.Faltings.RiemannRochConstruction
