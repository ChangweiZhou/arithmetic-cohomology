import FaltingsRRSuffixInsertionAbsolute
import FaltingsRRRetainedSupportEvaluationN
import FaltingsRROriginalOrderedRetainedGenerator
import FaltingsRRActualHorizontalHeadGram
import FaltingsRRActualHorizontalHeadDownReadback
import FaltingsRRActualHorizontalPowerHeadTransport
import FaltingsRRActualHaarChiIsoTransport
import FaltingsRRHorizontalUnitConstant

/-! Short route for the horizontal insertion step. Per place, the absolute
suffix insertion, the retained generator, the retained support evaluation and
the lower-packet readback give
`‖σ S_N‖ · ηB(vol_N) = ηA(vol_A) · ‖σ c_N‖ · Q_N · V`.
Summing logarithms against the original Haar readback gives
`χ(N) − χ(N(−P)) = deg R̂ + b_E`; no unit χ is computed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (headLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" =>
  (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" =>
  (headLines% actualRRPrimePower) C hregular hdim p s n

local macro "logActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

private theorem actualRRDirectInsertionScalar_ne_zero
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalInsertionGenericRowScalar C E N hN ≠ 0 := by
  letI := (logActual% actualMiddleQ_finite) C E N hN
  letI := (logActual% actualMiddleQ_projective) C E N hN
  rw [← originalInsertionGenericRowScalar_detCoordinates C E N hN]
  exact div_ne_zero (mul_ne_zero (determinantScalar_ne_zero _ _ _)
    (determinantScalar_ne_zero _ _ _)) (determinantScalar_ne_zero _ _ _)

/-- The two spellings of the original ordered quotient exterior map agree. -/
theorem actualRROrderedQuotientExterior_eq_fullSupport (σ : K →+* ℂ)
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D] (N : C.X.Modules) (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    arithmeticOriginalOrderedQuotientExteriorEquiv C σ E N hN =
      actualRRFullSupportQuotientExterior C E σ N hN := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold arithmeticOriginalOrderedQuotientExteriorEquiv actualRRFullSupportQuotientExterior
    actualRRFullSupportQuotientH0
  rfl

/-- Pure real algebra of the per-place identity. -/
theorem actualRRDirect_point_algebra {X X' Y0 s b D F G c M Q K' a : ℝ}
    (h0 : X' = X) (h1 : X' = Y0) (h2 : Y0 = s * b) (h3 : X = D * F * G) (h4 : F = c * M)
    (h5 : Q = M) (h6 : D = K') (h7 : a = K') : s * b = a * (c * Q) * G := by
  rw [← h2, ← h1, h0, h3, h4, h6, h5, h7]

private theorem actualRRDirect_core_ext {V : Type*} [AddCommGroup V] [Module ℂ V]
    (u v : InnerProductSpace.Core ℂ V) (hi : u.inner = v.inner) : u = v := by
  obtain ⟨⟨⟨iu⟩, _, _, _, _⟩, _⟩ := u
  obtain ⟨⟨⟨iv⟩, _, _, _, _⟩, _⟩ := v
  change iu = iv at hi
  subst hi
  rfl

section Pointwise
variable (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local macro "headGreenDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))



/-- Equality of the already constructed core and its stored datum. -/
theorem actualRRHorizontalHeadUpperCore_datum (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) (q : ComplexRationalPoint C σ) :
    let a := actualRRHorizontalHeadUpperGreenDatum C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q
    actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q = geometricFibreWeightedHermitianCore _ q.val
        ((headGreenDatum% ActualRRPointGreenDatum.coordinate) a)
        ((headGreenDatum% ActualRRPointGreenDatum.coefficient) a)
        ((headGreenDatum% ActualRRPointGreenDatum.coefficient_pos) a) := by
  apply actualRRDirect_core_ext
  funext x y
  exact actualRRHorizontalHeadUpperCore_inner C hregular hdim σ hSmooth P A hConnected
    p positive d ps n q x y

variable
  (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
  (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)

set_option maxHeartbeats 1000000 in
/-- The per-place absolute insertion identity on the actual signed head:
`‖σ S_N‖ · ηB(vol_N) = ηA(vol_A) · (‖σ c_N‖ · Q_N) · V`. -/
theorem actualRRHorizontalHeadInsertion_point
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
    letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
    let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
    let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
    let ηA := actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n
    let ηB := actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n
    ‖σ (originalInsertionGenericRowScalar C E N hN)‖ *
        ηB.val ((headHaar% originalPointVolumeElement) C N hN σ) =
      ηA.val ((headHaar% originalPointVolumeElement) C (twistDown E.ι N)
          (locallyRankOne_twistDown E.ι N E.cartier hN) σ) *
        (‖σ (originalSupportedBasisChangeScalar C E N hN)‖ *
          actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim σ hSmooth P A hConnected
            p hp positive d ps n) *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected
          (primeHorizontalOrderedPoints C E σ) := by
  intro E N hN ηA ηB
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : FiniteDimensional K (primeHorizontalGenericField C E) :=
    primeHorizontalGenericField_finite C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
    primeHorizontalGenericField_separable C E
  let ss := primeHorizontalOrderedPoints C E σ
  let hss := (headOrdered% primeHorizontalOrderedPoints_nodup) C E σ
  let aN := fun q : ComplexRationalPoint C σ => actualRRHorizontalHeadUpperGreenDatum
    C hregular hdim σ hSmooth P A hConnected p positive d ps n q
  let cN := fun q => (headGreenDatum% ActualRRPointGreenDatum.coordinate) (aN q)
  let wN := fun q => (headGreenDatum% ActualRRPointGreenDatum.coefficient) (aN q)
  let hwN := fun q => (headGreenDatum% ActualRRPointGreenDatum.coefficient_pos) (aN q)
  let hAN := locallyRankOne_twistDown E.ι N E.cartier hN
  let vA := (headHaar% originalPointVolumeElement) C (twistDown E.ι N) hAN σ
  let zN := arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN vA
  let v := topDetVector (originalSupportedRetainedPointBasis C E N hN σ)
  let qN := (actualRRFullSupportQuotientExterior C E σ N hN).symm v
  have hab := actualRRSuffixInsertion_absolute C σ hSmooth P A hConnected
    (complexLine C σ N) (complexLine_locallyRankOne C σ N hN) cN wN hwN ηB ss hss zN qN
  have hgen := arithmeticOriginalOrderedInsertion_retainedGenerator C σ E N hN hSmooth
  have hbr : (arithmeticOriginalOrderedQuotientExteriorEquiv C σ E N hN).symm v = qN := by
    rw [actualRROrderedQuotientExterior_eq_fullSupport]
    rfl
  have h0 := congrArg (fun u => ηB.val (actualRRSuffixInsertion C σ hSmooth (complexLine C σ N)
    (complexLine_locallyRankOne C σ N hN) ss (zN ⊗ₜ[ℂ] u))) hbr
  have h1 := congrArg ηB.val hgen
  have h2 := ηB.property.1 (σ (originalInsertionGenericRowScalar C E N hN))
    ((headHaar% originalPointVolumeElement) C N hN σ)
  have hev := actualRRRetainedSupportEvaluation C E σ hSmooth N hN cN wN hwN
  have hQ := actualRRHorizontalHeadRestrictionFrameNorm_eq_det
    C hregular hdim σ hSmooth P A hConnected p hp positive d ps n
  have hcore : (fun q : ComplexRationalPoint C σ => geometricFibreWeightedHermitianCore
      (complexLine C σ N) q.val (cN q) (wN q) (hwN q)) =
      actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
        p positive d ps n := by
    funext q
    exact (actualRRHorizontalHeadUpperCore_datum C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q).symm
  have hD := congrArg (fun c => ((headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
    (complexLine C σ N) (complexLine_locallyRankOne C σ N hN) c ηB ss hss).val zN) hcore
  have hdown := actualRRHorizontalHeadLowerPacket_down C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n vA
  sia_close actualRRDirect_point_algebra h0 h1 h2 hab hev hQ hD hdown
end Pointwise

/-- Logarithm of the per-place identity. -/
theorem actualRRDirect_log_point {s b a c q v : ℝ} (hs : 0 < s) (hb : 0 < b) (ha : 0 < a)
    (hc : 0 < c) (hq : 0 < q) (hv : 0 < v) (h : s * b = a * (c * q) * v) :
    Real.log s + Real.log b = Real.log a + Real.log c + Real.log q + Real.log v := by
  have hl := congrArg Real.log h
  rw [Real.log_mul hs.ne' hb.ne', Real.log_mul (mul_pos ha (mul_pos hc hq)).ne' hv.ne',
    Real.log_mul ha.ne' (mul_pos hc hq).ne', Real.log_mul hc.ne' hq.ne'] at hl
  linarith only [hl]

/-- The power step from the head readback and the insertion identity. -/
theorem actualRRDirect_step_algebra {L s X Y : ℝ} (h1 : L = s * X) (h2 : X = Y) :
    L = s * Y := by
  rw [h1, h2]

section AllPlaces
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

set_option maxHeartbeats 1000000 in
/-- Full original horizontal insertion on the actual signed-head packets:
`χ(N) − χ(N(−P)) = deg R̂ + b_E`, by the original Haar readback and the
per-place absolute insertion identity (no unit χ). -/
theorem actualRRHorizontalHeadHaar_full_insertion
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
    let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
    let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
    let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
      C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
        (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
    let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
      C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
        (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
    (headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) -
      (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val) =
      (actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
        p hp positive d ps n).arakelovDegree +
        actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp := by
  intro E N hN ηA ηB
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  have hS (w : InfinitePlace K) :
      0 < ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ :=
    norm_pos_iff.mpr ((map_ne_zero w.embedding).mpr
      (actualRRDirectInsertionScalar_ne_zero C E N hN))
  have hcN (w : InfinitePlace K) :
      0 < ‖w.embedding (originalSupportedBasisChangeScalar C E N hN)‖ :=
    norm_pos_iff.mpr ((map_ne_zero w.embedding).mpr
      (originalSupportedBasisChangeScalar_ne_zero C E N hN))
  have hcU (w : InfinitePlace K) :
      0 < ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ :=
    norm_pos_iff.mpr ((map_ne_zero w.embedding).mpr
      (originalSupportedUnitBasisChangeScalar_ne_zero C E))
  have hpt (w : InfinitePlace K) :
      Real.log ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ +
        Real.log ((ηB w).val ((headHaar% originalPointVolumeElement) C N hN w.embedding)) =
      Real.log ((ηA w).val ((headHaar% originalPointVolumeElement) C (twistDown E.ι N)
          (locallyRankOne_twistDown E.ι N E.cartier hN) w.embedding)) +
        Real.log ‖w.embedding (originalSupportedBasisChangeScalar C E N hN)‖ +
        Real.log (actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim w.embedding
          hSmooth (P w) (A w) (hConnected w) p hp positive d ps n) +
        Real.log (actualRRUnitOrderedGreenFactor C w.embedding hSmooth (P w) (A w)
          (hConnected w) (primeHorizontalOrderedPoints C E w.embedding)) := by
    have h := actualRRHorizontalHeadInsertion_point C hregular hdim w.embedding hSmooth
      (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
    have hb := (ηB w).property.2 _
      ((headHaar% originalPointVolumeElement_ne_zero) C N hN w.embedding)
    have ha := (ηA w).property.2 _
      ((headHaar% originalPointVolumeElement_ne_zero) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) w.embedding)
    have hq := actualRRHorizontalHeadRestrictionFrameNorm_pos C hregular hdim w.embedding
      hSmooth (P w) (A w) (hConnected w) p hp positive d ps n
    have hv := actualRRUnitOrderedGreenFactor_pos C w.embedding hSmooth (P w) (A w)
      (hConnected w) (primeHorizontalOrderedPoints C E w.embedding)
      ((headOrdered% primeHorizontalOrderedPoints_nodup) C E w.embedding)
    sia_close actualRRDirect_log_point (hS w) hb ha (hcN w) hq hv h
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun w _ => congrArg (fun x : ℝ => (w.mult : ℝ) * x) (hpt w))
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hr := originalPointNormHaarChi_insertion_normLine_finite C E N hN
    (fun w => (ηA w).val) (fun w => (ηB w).val)
    (fun w => (ηA w).property.2) (fun w => (ηB w).property.2)
  have hH : Real.log ((headFiniteReadback% originalInsertionHaarFactor) C E N hN) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ := by
    have hsN : (∏ w : InfinitePlace K,
        ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ ^ w.mult) =
        (headFiniteReadback% originalInsertionHaarFactor) C E N hN :=
      originalInsertionGenericRowScalar_weightedNorm C E N hN
    rw [← hsN, Real.log_prod (fun w _ => pow_ne_zero _ (hS w).ne')]
    simp only [Real.log_pow]
  have hc (w : InfinitePlace K) : w (originalSupportedNormLineBasisChangeScalar C E N hN) =
      ‖w.embedding (originalSupportedBasisChangeScalar C E N hN)‖ /
        ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, originalSupportedNormLineBasisChangeScalar,
      map_div₀, norm_div]
  have hW : Real.log (∏ w : InfinitePlace K,
      (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log ‖w.embedding (originalSupportedBasisChangeScalar C E N hN)‖) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ := by
    rw [Real.log_prod (fun w _ => pow_ne_zero _ (by rw [hc]; exact (div_pos (hcN w) (hcU w)).ne'))]
    simp only [Real.log_pow, hc, Real.log_div (hcN _).ne' (hcU _).ne', mul_sub,
      Finset.sum_sub_distrib]
  let IQ := (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
    FractionalIdeal (𝓞 K)⁰ K)
  have hIQ : (FractionalIdeal.absNorm IQ : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero
      (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice)))
  have hU := congrArg Real.log (actualRRUnitCanonical_absNorm C E)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hcU w).ne')) hIQ,
    Real.log_prod (fun w _ => pow_ne_zero _ (hcU w).ne')] at hU
  simp only [Real.log_pow] at hU
  have hR : (actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
      p hp positive d ps n).arakelovDegree =
      -Real.log (FractionalIdeal.absNorm
        (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
      ((∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.log (actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim w.embedding
            hSmooth (P w) (A w) (hConnected w) p hp positive d ps n)) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding)) := by
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rfl
  have hb : actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp =
      (-Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalSupportedUnitDetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding)) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
        (actualRRUnitOrderedGreenFactor C w.embedding hSmooth (P w) (A w) (hConnected w)
          (primeHorizontalOrderedPoints C E w.embedding)) := rfl
  rw [hR, hb]
  linarith only [hr, hsum, hH, hW, hU]

/-- Single signed power successor, with its independent b_E evaluated. -/
theorem actualRRHorizontalPowerTailChi_full_step
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      p hp positive d ps (n+1) -
      actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        p hp positive d ps n =
    (if positive then (1 : ℝ) else -1) *
      ((actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
        p hp positive d ps n).arakelovDegree +
        actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp) := by
  have h1 := actualRRHorizontalPowerTailChi_head C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  have h2 := actualRRHorizontalHeadHaar_full_insertion C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  sia_close actualRRDirect_step_algebra h1 h2

/-- The power-zero packet is the actual tail packet through the original
left unit iso, including the native original H0/H1 lattice transport. -/
theorem actualRRHorizontalPowerTailChi_zero
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      p hp positive d ps 0 =
    (headHaar% originalPointNormHaarChi) C (Tail[d,ps])
      ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
      (fun w => ((headNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d ps).val) := by
  let hT := (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
  let η := fun w : InfinitePlace K => (headNorm% actualRRFiniteSignedNormList)
    C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim
      (ν0 w) (hν0Hom w) (hν0Pos w) d ps
  have h := originalPointNormHaarChi_arithmeticIso C
    (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) (Tail[d,ps])) (Tail[d,ps])
    (sheafTensor_locallyRankOne _ _ ((headLines% actualRRUnit_locallyRankOne) C) hT) hT
    (sheafTensorLeftUnitIso (Tail[d,ps]))
    (fun w => (η w).val) (fun w => (η w).property.1) (fun w => (η w).property.2)
  exact h
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
