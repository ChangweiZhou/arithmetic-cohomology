import FaltingsRRHorizontalTraceRestrictionIntersection
import FaltingsRRVerticalFixedHeadIncrement
import FaltingsRRHorizontalHeadInsertionDirect
import FaltingsRRActualTerminalFold

/-! Line-bundle κ_ω horizontal quadratic head (copy of
`FaltingsRRHorizontalQuadraticHead` rewired to the trace product formula).
The b_E relation is `actualRRHorizontalConstant_trace_intersection`
(2 b_E + I.pair E E + (I.pair E ω + δ(E)) = 0); there is no `hcanonical`.
The A3 metric identity `ActualRRTraceAdjunctionIdentity` is the only input
beyond the built producers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators
local macro "horizontalQuadraticLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalQuadraticNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalQuadraticTerminal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualTerminalFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalQuadraticHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Prime" => (horizontalQuadraticLines% actualRRPrime) C₀
local notation "Divisor" => (horizontalQuadraticLines% actualRRDivisor) C₀
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "κ" => actualRRPrimeIntersectionKernel C₀ hregular hdim hSmooth P A hConnected

private theorem lbHorizontalSingle_pair_single (p q : Prime) (z t : ℤ) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z))
      (includeFinite Prime (InfinitePlace K) (Finsupp.single q t)) =
      (z : ℝ) * (t : ℝ) * κ p q := by
  rw [traceRRSinglePrime_pair C hregular hdim hSmooth P A hConnected]
  simp only [includeFinite, Prod.fst, Prod.snd, Finsupp.sum_single_index,
    Int.cast_zero, zero_mul, archFibreMass, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  ring

private theorem lbHorizontalSingle_pair_word (p : Prime) (z : ℤ)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z))
      (actualRRFixedWordDivisor C d ps) =
      (z : ℝ) * (ps.map (fun q => (d q : ℝ) * κ p q)).sum := by
  induction ps with
  | nil =>
      have hzero : actualRRFixedWordDivisor C d [] = 0 := by
        simp [actualRRFixedWordDivisor, includeFinite]
      rw [hzero, (I).zero_right]
      simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons q qs ih =>
      rw [(horizontalQuadraticTerminal% actualRRFixedWordDivisor_cons) C d q qs,
        (I).add_right, ih, lbHorizontalSingle_pair_single]
      simp only [List.map_cons, List.sum_cons]
      ring

private theorem lbHorizontalSingle_pair_multiple (p : Prime) (z : ℤ) (D : Divisor) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z)) D =
      (z : ℝ) * (I).pair (finitePrime Prime (InfinitePlace K) p) D := by
  rw [traceRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p z D]
  change _ = (z : ℝ) * (I).pair
    (includeFinite Prime (InfinitePlace K) (Finsupp.single p 1)) D
  rw [traceRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p 1 D]
  simp only [Int.cast_one, one_mul]

variable
  (ν0 : ∀ w : InfinitePlace K, pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((horizontalQuadraticLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (horizontalQuadraticLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (d : ((horizontalQuadraticLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) →₀ ℤ) (ps : List ((horizontalQuadraticLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))) (p : ((horizontalQuadraticLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))) (hp : (C.f p.1).asIdeal = ⊥)
  (hA3 : ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp)
local notation "tailK" => (ps.map (fun q => (d q : ℝ) * κ p q)).sum
local notation "omegaK" => ((I).pair (finitePrime Prime (InfinitePlace K) p) omega_rel +
  actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp)
local notation "bE" => actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp
local notation "χP" s:arg n:arg => actualRRHorizontalPowerTailChi C₀ hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos p hp s d ps n
local notation "χWord" qs:arg => actualRRFixedWordChi C hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos d qs
local notation "χ" => actualRRGreenHaarChi C₀ hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos

include hA3 in
/-- Same signed-power telescope, now with actual restriction and genuine
canonical b_E values. Both signs use the unchanged original power packets. -/
private theorem lbHorizontalPower_quadratic (positive : Bool) (n : ℕ) :
    χP positive n - χP positive 0 =
      (if positive then (n : ℝ) else -(n : ℝ)) * tailK +
        (n : ℝ)^2 / 2 * κ p p -
        (if positive then (n : ℝ) else -(n : ℝ)) / 2 * omegaK := by
  have hb := actualRRHorizontalConstant_trace_intersection C hregular hdim hSmooth
    P A hConnected omega_rel eOmega p hp hA3
  have hself : (I).pair (finitePrime Prime (InfinitePlace K) p)
      (finitePrime Prime (InfinitePlace K) p) = κ p p := by
    simpa only [finitePrime, Int.cast_one, one_mul] using
      lbHorizontalSingle_pair_single C hregular hdim hSmooth P A hConnected p p 1 1
  rw [hself] at hb
  cases positive with
  | false =>
      change χP false n - χP false 0 = -(n : ℝ) * tailK +
        (n : ℝ)^2 / 2 * κ p p - (-(n : ℝ)) / 2 * omegaK
      induction n with
      | zero => simp
      | succ n ih =>
          have hs := actualRRHorizontalPowerTailChi_full_step C₀ hregular hdim hSmooth
            P A hConnected ν0 hν0Hom hν0Pos p hp false d ps n
          rw [actualRRHorizontalHeadRestrictionLine_degree] at hs
          change χP false (n+1) - χP false n =
            (-1 : ℝ) * (tailK + (-(n : ℝ)) * κ p p + bE) at hs
          rw [neg_one_mul] at hs
          push_cast
          nlinarith only [hs, ih, hb]
  | true =>
      change χP true n - χP true 0 = (n : ℝ) * tailK +
        (n : ℝ)^2 / 2 * κ p p - (n : ℝ) / 2 * omegaK
      induction n with
      | zero => simp
      | succ n ih =>
          have hs := actualRRHorizontalPowerTailChi_full_step C₀ hregular hdim hSmooth
            P A hConnected ν0 hν0Hom hν0Pos p hp true d ps n
          rw [actualRRHorizontalHeadRestrictionLine_degree] at hs
          change χP true (n+1) - χP true n =
            (1 : ℝ) * (tailK + ((n : ℝ)+1) * κ p p + bE) at hs
          rw [one_mul] at hs
          push_cast
          nlinarith only [hs, ih, hb]

private theorem lbVal_mpr_heq {M : Type 1} (Pk : M → Type) (Λ : M → Type)
    (val : ∀ m, Pk m → (Λ m → ℝ)) {a b : M} (hab : b = a) (e : Pk b = Pk a) (x : Pk a) :
    HEq (val b (e.mpr x)) (val a x) := by
  subst hab
  rfl

private theorem lbFun_heq_congr {M : Type 1} {ι : Type} (Lr : M → Prop) (Λ : ι → M → Type)
    (F : ∀ m : M, Lr m → (∀ i, Λ i m → ℝ) → ℝ) {a b : M} (hab : b = a)
    (hb : Lr b) (ha : Lr a) (νb : ∀ i, Λ i b → ℝ) (νa : ∀ i, Λ i a → ℝ)
    (hν : ∀ i, HEq (νb i) (νa i)) : F b hb νb = F a ha νa := by
  subst hab
  have : νb = νa := funext fun i => eq_of_heq (hν i)
  subst this
  rfl

/-- The original norm list on the cons word, read back at a nonnegative head
coefficient: it is the literal signed-power tail packet (up to the carrier
equation of the cons sheaf). -/
theorem lbHeadPacket_ofNat (w : InfinitePlace K) (n : ℕ) (hz : d p = Int.ofNat n) :
    HEq ((horizontalQuadraticNorm% actualRRFiniteSignedNormList) C₀ w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d (p :: ps)).val
      ((horizontalQuadraticNorm% actualRRHorizontalPowerTailNorm) C₀ w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim p hp true d ps
        ((horizontalQuadraticNorm% actualRRFiniteSignedNormList) C₀ w.embedding hSmooth
          (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d ps) n).val := by
  simp only [(horizontalQuadraticNorm% actualRRFiniteSignedNormList.eq_2), dif_pos hp]
  split
  · rename_i m heq
    obtain rfl : m = n := Int.ofNat.inj (heq.symm.trans hz)
    have hab : (horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d (p :: ps) =
        sheafTensor ((horizontalQuadraticLines% actualRRPrimePower) C₀ hregular hdim p true m)
          ((horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d ps) := by
      rw [(horizontalQuadraticLines% actualRRFiniteSheafList.eq_2), hz]
      rfl
    exact lbVal_mpr_heq
      (fun N => (horizontalQuadraticNorm% actualRRNormPacket) C₀ w.embedding (complexLine C₀ w.embedding N))
      (fun N => pointLambda C₀ w.embedding (complexLine C₀ w.embedding N))
      (fun _ x => x.val) hab _ _
  · rename_i m heq
    exact absurd (heq.symm.trans hz) (by simp)

/-- Same readback at a negative head coefficient. -/
theorem lbHeadPacket_negSucc (w : InfinitePlace K) (n k : ℕ) (hk : k = n + 1)
    (hz : d p = Int.negSucc n) :
    HEq ((horizontalQuadraticNorm% actualRRFiniteSignedNormList) C₀ w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d (p :: ps)).val
      ((horizontalQuadraticNorm% actualRRHorizontalPowerTailNorm) C₀ w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim p hp false d ps
        ((horizontalQuadraticNorm% actualRRFiniteSignedNormList) C₀ w.embedding hSmooth
          (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d ps) k).val := by
  simp only [(horizontalQuadraticNorm% actualRRFiniteSignedNormList.eq_2), dif_pos hp]
  split
  · rename_i m heq
    exact absurd (heq.symm.trans hz) (by simp)
  · rename_i m heq
    obtain rfl : m = n := Int.negSucc.inj (heq.symm.trans hz)
    subst hk
    have hab : (horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d (p :: ps) =
        sheafTensor ((horizontalQuadraticLines% actualRRPrimePower) C₀ hregular hdim p false (m+1))
          ((horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d ps) := by
      rw [(horizontalQuadraticLines% actualRRFiniteSheafList.eq_2), hz]
      rfl
    exact lbVal_mpr_heq
      (fun N => (horizontalQuadraticNorm% actualRRNormPacket) C₀ w.embedding (complexLine C₀ w.embedding N))
      (fun N => pointLambda C₀ w.embedding (complexLine C₀ w.embedding N))
      (fun _ x => x.val) hab _ _

/-- χ of the cons word at a nonnegative head coefficient is the signed-power tail χ. -/
theorem lbFixedWordChi_cons_ofNat (n : ℕ) (hz : d p = Int.ofNat n) :
    χWord (p :: ps) = χP true n := by
  have hab : (horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d (p :: ps) =
      sheafTensor ((horizontalQuadraticLines% actualRRPrimePower) C₀ hregular hdim p true n)
        ((horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d ps) := by
    rw [(horizontalQuadraticLines% actualRRFiniteSheafList.eq_2), hz]
    rfl
  exact lbFun_heq_congr LocallyRankOne
    (fun (w : InfinitePlace K) N => pointLambda C₀ w.embedding (complexLine C₀ w.embedding N))
    (fun N hN ν => (horizontalQuadraticHaar% originalPointNormHaarChi) C₀ N hN ν) hab _ _ _ _
    (fun w => lbHeadPacket_ofNat C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      d ps p hp w n hz)

/-- χ of the cons word at a negative head coefficient is the signed-power tail χ. -/
theorem lbFixedWordChi_cons_negSucc (n : ℕ) (hz : d p = Int.negSucc n) :
    χWord (p :: ps) = χP false (n+1) := by
  have hab : (horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d (p :: ps) =
      sheafTensor ((horizontalQuadraticLines% actualRRPrimePower) C₀ hregular hdim p false (n+1))
        ((horizontalQuadraticLines% actualRRFiniteSheafList) C₀ hregular hdim d ps) := by
    rw [(horizontalQuadraticLines% actualRRFiniteSheafList.eq_2), hz]
    rfl
  exact lbFun_heq_congr LocallyRankOne
    (fun (w : InfinitePlace K) N => pointLambda C₀ w.embedding (complexLine C₀ w.embedding N))
    (fun N hN ν => (horizontalQuadraticHaar% originalPointNormHaarChi) C₀ N hN ν) hab _ _ _ _
    (fun w => lbHeadPacket_negSucc C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      d ps p hp w n (n+1) rfl hz)

include hA3 in
/-- Whole integer head on the literal fixed list, with original χ torsions. -/
theorem lbRRFixedHorizontalWholeHeadHaarChi_intersection :
    χWord (p :: ps) - χWord ps =
      (d p : ℝ) * tailK + (d p : ℝ)^2 / 2 * κ p p - (d p : ℝ) / 2 * omegaK := by
  have h0 : χP true 0 = χWord ps :=
    actualRRHorizontalPowerTailChi_zero C₀ hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps
  have h0' : χP false 0 = χWord ps :=
    actualRRHorizontalPowerTailChi_zero C₀ hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp false d ps
  cases hz : d p with
  | ofNat n =>
      have h := lbHorizontalPower_quadratic C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos omega_rel eOmega d ps p hp hA3 true n
      rw [h0] at h
      rw [lbFixedWordChi_cons_ofNat C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        d ps p hp n hz]
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, if_true, ↓reduceIte] using h
  | negSucc n =>
      have h := lbHorizontalPower_quadratic C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos omega_rel eOmega d ps p hp hA3 false (n+1)
      rw [h0'] at h
      rw [lbFixedWordChi_cons_negSucc C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        d ps p hp n hz]
      have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n+1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      simpa only [neg_sq, Bool.false_eq_true, ↓reduceIte] using h

include hA3 in
/-- Horizontal whole-head increment for the line-bundle κ_ω: the old quadratic
increment, corrected by the pointwise ω-metric defect δ(E) of the head prime. -/
theorem lbRRFixedHorizontalWholeHead_quadratic_increment :
    χWord (p :: ps) - χWord ps =
      rrQuadratic I omega_rel (χ 0) (actualRRFixedWordDivisor C d (p :: ps)) -
        rrQuadratic I omega_rel (χ 0) (actualRRFixedWordDivisor C d ps) -
        (d p : ℝ) / 2 *
          actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp := by
  rw [lbRRFixedHorizontalWholeHeadHaarChi_intersection C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos omega_rel eOmega d ps p hp hA3]
  rw [(horizontalQuadraticTerminal% actualRRFixedWordDivisor_cons) C d p ps,
    rrQuadratic_add, (I).symm (actualRRFixedWordDivisor C d ps)
      (includeFinite Prime (InfinitePlace K) (Finsupp.single p (d p))), (I).sub_right,
    lbHorizontalSingle_pair_word C hregular hdim hSmooth P A hConnected p (d p) d ps,
    lbHorizontalSingle_pair_single C hregular hdim hSmooth P A hConnected p p (d p) (d p),
    lbHorizontalSingle_pair_multiple C hregular hdim hSmooth P A hConnected p (d p) omega_rel]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
