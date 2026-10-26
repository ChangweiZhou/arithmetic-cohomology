import RequestProject.Faltings.OriginalInsertionHaarProduct
import RequestProject.Faltings.OriginalInsertionH0Torsion
import FaltingsOriginalArithmeticTorsionFinite

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY literal original χ application. No new formal χ is defined.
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

variable (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalInsertionHaarFactor : ℝ :=
  (chiProduct% originalInsertionFirstHaarFactor) C E N hN *
    (chiProduct% originalInsertionLastHaarFactor) C E N hN /
    (chiProduct% originalInsertionMiddleHaarFactor) C E N hN
private abbrev originalInsertionQuotientVolume : ℝ :=
  ZLattice.covolume ((chiMiddle% originalMiddleVolumeLattice) C E N hN) volume

include hN in
private theorem originalInsertionEulerRank :
    ((originalHRRank C N 0 : ℝ) - originalHRRank C N 1) -
      ((originalHRRank C (twistDown E.ι N) 0 : ℝ) - originalHRRank C (twistDown E.ι N) 1) =
      originalHRRank C (restrictQuot E.ι N) 0 := by
  letI := (chiActual% actualMiddleQ_finite) C E N hN
  letI := (chiActual% actualMiddleQ_projective) C E N hN
  have hf := (chiFirst% originalFirst_rank) C E N hN
  have hm := (chiDiagnostic% originalMiddle_rank) C E N hN
  have hl := (chiLast% originalLast_rank) C E N hN
  have hr : originalHRRank C N 0 + originalHRRank C (twistDown E.ι N) 1 =
      originalHRRank C (twistDown E.ι N) 0 + originalHRRank C N 1 +
        originalHRRank C (restrictQuot E.ι N) 0 := by omega
  have hr' : (originalHRRank C N 0 : ℝ) + originalHRRank C (twistDown E.ι N) 1 =
      originalHRRank C (twistDown E.ι N) 0 + originalHRRank C N 1 +
        originalHRRank C (restrictQuot E.ι N) 0 := by exact_mod_cast hr
  linarith

/-- Actual finite Haar readback, before the original point norm is evaluated. -/
private theorem originalReferenceHaarChi_insertion :
    (chiDensity% originalReferenceHaarChi) C N hN -
      (chiDensity% originalReferenceHaarChi) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) =
      -Real.log (originalInsertionHaarFactor C E N hN) -
        Real.log (originalInsertionQuotientVolume C E N hN) +
        (originalHRRank C (restrictQuot E.ι N) 0 : ℝ) *
          (Real.log (chiBaseCovolume% K) -
            (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log 2) := by
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let a₀ := originalChiPlainVolume C A hA 0
  let a₁ := originalChiPlainVolume C A hA 1
  let b₀ := originalChiPlainVolume C N hN 0
  let b₁ := originalChiPlainVolume C N hN 1
  let ta := originalChiTorsionOrder C A 1
  let tb := originalChiTorsionOrder C N 1
  let D := originalInsertionHaarFactor C E N hN
  let Q := originalInsertionQuotientVolume C E N hN
  have ha₀ : a₀ ≠ 0 := originalChiPlainVolume_ne_zero C A hA 0
  have ha₁ : a₁ ≠ 0 := originalChiPlainVolume_ne_zero C A hA 1
  have hb₀ : b₀ ≠ 0 := originalChiPlainVolume_ne_zero C N hN 0
  have hb₁ : b₁ ≠ 0 := originalChiPlainVolume_ne_zero C N hN 1
  have hta : ta ≠ 0 := originalChiTorsionOrder_ne_zero C A hA 1
  have htb : tb ≠ 0 := originalChiTorsionOrder_ne_zero C N hN 1
  have hp := originalInsertionHaarProduct C E N hN
  rw [(chiLastVolume% originalLastVolumeLattice_eq) C E N hN,
    (chiLastVolume% originalLastVolumeK_eq) C N hN] at hp
  change b₀ * a₁ * tb = D * a₀ * b₁ * ta * Q at hp
  have hleft : b₀ * a₁ * tb ≠ 0 := mul_ne_zero (mul_ne_zero hb₀ ha₁) htb
  have hD : D ≠ 0 := by
    intro hz
    have hz' := hp
    rw [hz, zero_mul, zero_mul, zero_mul, zero_mul] at hz'
    exact hleft hz'
  have hQ : Q ≠ 0 := by
    intro hz
    have hz' := hp
    rw [hz, mul_zero] at hz'
    exact hleft hz'
  have hlog := congrArg Real.log hp
  rw [Real.log_mul (mul_ne_zero hb₀ ha₁) htb, Real.log_mul hb₀ ha₁,
    Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hD ha₀) hb₁) hta) hQ,
    Real.log_mul (mul_ne_zero (mul_ne_zero hD ha₀) hb₁) hta,
    Real.log_mul (mul_ne_zero hD ha₀) hb₁, Real.log_mul hD ha₀] at hlog
  have hT0 : originalChiTorsionOrder C A 0 = originalChiTorsionOrder C N 0 := by
    exact_mod_cast originalInsertionH0Torsion_card C E N hN
  rw [originalReferenceHaarChi_unscaled C N hN, originalReferenceHaarChi_unscaled C A hA]
  change (-Real.log b₀ + Real.log (originalChiTorsionOrder C N 0) + Real.log b₁ - Real.log tb +
      ((originalHRRank C N 0 : ℝ) - originalHRRank C N 1) * _) -
    (-Real.log a₀ + Real.log (originalChiTorsionOrder C A 0) + Real.log a₁ - Real.log ta +
      ((originalHRRank C A 0 : ℝ) - originalHRRank C A 1) * _) = _
  rw [hT0]
  have hr := originalInsertionEulerRank C E N hN
  change ((originalHRRank C N 0 : ℝ) - originalHRRank C N 1) -
    ((originalHRRank C A 0 : ℝ) - originalHRRank C A 1) =
      originalHRRank C (restrictQuot E.ι N) 0 at hr
  nlinarith [congrArg (fun r : ℝ => r *
    (Real.log (chiBaseCovolume% K) -
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log 2)) hr]

/-- Literal original χ difference with its actual λ-density evaluations.
Only positivity axioms of the two original norms are inputs. In particular,
there is no independent scalar compatibility or horizontal increment premise. -/
theorem originalPointNormHaarChi_insertion_readback
    (νA : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding (twistDown E.ι N)) → ℝ)
    (νB : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
    (hνA : ∀ w x, x ≠ 0 → 0 < νA w x)
    (hνB : ∀ w x, x ≠ 0 → 0 < νB w x) :
    (chiDensity% originalPointNormHaarChi) C N hN νB -
      (chiDensity% originalPointNormHaarChi) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) νA =
      -Real.log (originalInsertionHaarFactor C E N hN) -
        Real.log (originalInsertionQuotientVolume C E N hN) +
        (originalHRRank C (restrictQuot E.ι N) 0 : ℝ) *
          (Real.log (chiBaseCovolume% K) -
            (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log 2) -
        ((∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
          (νB w ((chiDensity% originalPointVolumeElement) C N hN w.embedding))) -
         ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
          (νA w ((chiDensity% originalPointVolumeElement) C (twistDown E.ι N)
            (locallyRankOne_twistDown E.ι N E.cartier hN) w.embedding))) := by
  rw [(chiDensity% originalPointNormHaarChi_density) C N hN νB hνB,
    (chiDensity% originalPointNormHaarChi_density) C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) νA hνA]
  have h := originalReferenceHaarChi_insertion C E N hN
  linarith

#print axioms originalPointNormHaarChi_insertion_readback
end ArithCoh.Faltings.RiemannRochConstruction
