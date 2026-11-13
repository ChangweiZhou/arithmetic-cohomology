import FaltingsPrincipalClosed
import FaltingsRRHorizontalFixedWordRestrictionDegree
import FaltingsRRHorizontalDatumScaleDegree
import FaltingsRRHorizontalRestrictionIsoDegree
import FaltingsOriginalSupportedQuotientRank

/-! # The in-support balance `hS` of M5b as the restriction degree of `Ô(div̂ f)`

Faltings §1–2 (pp. 389–392, row A05): for a horizontal prime `E` in the support of `D`,
`(D, E) = deg Ô(D)|_E`, and `(div̂ f, E) = 0` because `Ô(div̂ f) ≅ Ô` isometrically.

Proved here (no new Prop is used inside the proofs):

* `RR.arakelovPrincipalRow_eq_restrictionDegree`: for EVERY horizontal prime `p` (in the support
  of `div f` or not), the row of `div̂ f` at `p` is the Arakelov degree of the restricted metrized
  line `Ô(div̂ f)|_p` (`actualRRMetrizedHorizontalRestriction (div̂ f) p`). The finite part is
  `actualRRFiniteWordRestrictionDegree_eq_intersection` (which contains the diagonal
  `κ(p,p) = deg Ô(p)|_p` of `actualRRIntersection`), the `F_w` part is the exponential scaling of
  the canonical restriction Gram matrix by `c_w(f)` (rank `deg p`).
* `RR.arakelovPrincipal_inSupportBalance_iff`: `hS ↔ ArakelovPrincipalRestrictionDegreeZero`
  (the A05 form `deg Ô(div̂ f)|_p = 0` at the horizontal primes of the support).
* `RR.arakelovPrincipal_restrictionDegreeZero_of_isometry`: the A05 form follows from the
  pointwise isometry `ArakelovPrincipalGreenIsometry`: some iso `e : O(div f) ≅ O_X` carries the
  Green metric of `O(div f)`, scaled by `e^{-c_w(f)}`, to the trivial metric at every complex
  point. (Through `actualRRDatumRestrictionDegree_iso`, a frame-norm comparison of data with
  equal norms, and `actualRRDatumRestrictionDegree_unit`: the product formula is inside the
  unit degree `0`.)
* M5b and Theorem 7(a) at genus one with `hS` replaced by these Props.

## What remains

`ArakelovPrincipalGreenIsometry` (equivalently, for this file's purpose, the A05 form) is NOT
proved. Off the support it is Green's expansion (proved pointwise in
`FaltingsArakelovPrincipalLocal`); at the support points of `div f` it is the regularised
(limit) form of that expansion in the chosen Cartier charts of the datum
(`complexFibreCartierGreenNormCoefficient`), together with the identification of an iso
`O(div f) ≅ O_X` (only known to exist, `actualRRDivisorSheaf_principal`) with multiplication by
`f` at the complex points.

Private names of other modules used (via local macros): `actualRRFiniteSheafList`,
`actualRRFiniteSheafList_locallyRankOne`, `actualRRDivisorSheaf_locallyRankOne`
(`FaltingsRRActualSignedDivisorLines`); `ActualRRPointGreenDatum` and its fields,
`actualRRFiniteSheafListPointGreenDatum`, `actualRRUnitPointGreenDatum`
(`FaltingsRRActualFiniteSignedPointGreenNorm`); `actualRRPrimeGenericDegree_eq_original_unitRank`
(`FaltingsActualNativeSignedEuler`).
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open scoped Classical BigOperators TensorProduct

local macro "uncLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "uncDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "uncEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Generic pieces -/

/-- The canonical restriction rank of a line is the unit rank (same proof as
`originalSupportedCanonical_rank_eq_unit`, whose module is not built). -/
theorem arakelovUncCanonicalRank_eq_unit
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalSupportedCanonicalDetData C E N hN).rank =
      (originalSupportedUnitDetData C E).rank := by
  calc
    _ = Module.finrank K (K ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
      simpa only [Fintype.card_fin] using
        (Module.finrank_eq_card_basis (originalSupportedCanonicalDetData C E N hN).basis).symm
    _ = originalHRRank C (restrictQuot E.ι N) 0 :=
      (LinearEquiv.baseChange (𝓞 K) K _ _ (originalSupportedQuotientEquiv C E N)).finrank_eq.symm
    _ = _ := originalSupportedQuotientRank_eq_unit C E N hN

/-- `coreNorm` of a weighted Hermitian fibre core. -/
theorem arakelovUnc_coreNorm_weighted {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (c : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ) (H : ℝ) (hH : 0 < H)
    (x : GeometricComplexPointFibre F p) :
    coreNorm (geometricFibreWeightedHermitianCore F p c H hH) x = ‖c x‖ / H := by
  have h := geometricFibreWeightedHermitianCore_norm F p c H hH x
  letI := geometricFibreWeightedHermitianCore F p c H hH
  letI : NormedAddCommGroup (GeometricComplexPointFibre F p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  rw [← h]
  rfl

/-- Two linear coordinates of the same line differ by a scalar. -/
theorem arakelovUnc_coord_ratio {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c c' : V ≃ₗ[ℂ] ℂ) (x : V) : c' x = c' (c.symm 1) * c x := by
  have hx : x = c x • c.symm 1 := by
    apply c.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [map_smul, smul_eq_mul, mul_comm]

section FrameNorm
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (N : C.X.Modules) (hN : LocallyRankOne N)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

local notation "dCoord" => (uncDatum% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (uncDatum% ActualRRPointGreenDatum.coefficient)
local notation "dCoeffPos" => (uncDatum% ActualRRPointGreenDatum.coefficient_pos)

/-- **The frame norm only sees the point norms.** Two point data on the same line whose norms
`‖coord v‖ / coeff` agree at the support points have the same restriction frame norm. -/
theorem arakelovUnc_datumFrameNorm_congr (σ : K →+* ℂ)
    (d d' : ∀ q : ComplexRationalPoint C σ, (uncDatum% ActualRRPointGreenDatum) C σ N q)
    (h : ∀ (q : ComplexRationalPoint C σ) v,
      ‖dCoord (d q) v‖ / dCoeff (d q) = ‖dCoord (d' q) v‖ / dCoeff (d' q)) :
    actualRRDatumRestrictionFrameNorm C E N hN σ d =
      actualRRDatumRestrictionFrameNorm C E N hN σ d' := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  let c := fun j => dCoord (d (primeHorizontalOriginalPoint C E σ j))
  let w := fun j => dCoeff (d (primeHorizontalOriginalPoint C E σ j))
  let hw := fun j => dCoeffPos (d (primeHorizontalOriginalPoint C E σ j))
  let c' := fun j => dCoord (d' (primeHorizontalOriginalPoint C E σ j))
  let w' := fun j => dCoeff (d' (primeHorizontalOriginalPoint C E σ j))
  let hw' := fun j => dCoeffPos (d' (primeHorizontalOriginalPoint C E σ j))
  let μ := fun j => c' j ((c j).symm 1) * (w j : ℂ) / (w' j : ℂ)
  have hμ : ∀ j, ‖μ j‖ = 1 := by
    intro j
    have hj := h (primeHorizontalOriginalPoint C E σ j) ((c j).symm 1)
    change ‖c j ((c j).symm 1)‖ / w j = ‖c' j ((c j).symm 1)‖ / w' j at hj
    rw [LinearEquiv.apply_symm_apply, norm_one] at hj
    have hwj : 0 < w j := hw j
    have hwj' : 0 < w' j := hw' j
    rw [div_eq_div_iff (ne_of_gt hwj) (ne_of_gt hwj'), one_mul] at hj
    change ‖c' j ((c j).symm 1) * (w j : ℂ) / (w' j : ℂ)‖ = 1
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hwj, abs_of_pos hwj', div_eq_one_iff_eq (ne_of_gt hwj')]
    linarith
  let idx := actualRRSupportFramePointIndex C E σ N hN c w hw
  have hM : actualRRSupportFrameMetricMatrix C E σ N hN c' w' hw' =
      Matrix.diagonal (fun i => μ (idx i)) * actualRRSupportFrameMetricMatrix C E σ N hN c w hw := by
    ext i k
    have hidx : actualRRSupportFramePointIndex C E σ N hN c' w' hw' = idx := rfl
    rw [Matrix.diagonal_mul, actualRRSupportFrameMetricMatrix_apply,
      actualRRSupportFrameMetricMatrix_apply, hidx]
    change c' (idx i) _ / _ = μ (idx i) * (c (idx i) _ / _)
    rw [arakelovUnc_coord_ratio (c (idx i)) (c' (idx i))]
    have hwi : (w (idx i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hw (idx i)))
    have hwi' : (w' (idx i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hw' (idx i)))
    change _ = c' (idx i) ((c (idx i)).symm 1) * (w (idx i) : ℂ) / (w' (idx i) : ℂ) * _
    field_simp
    exact (mul_div_cancel_left₀ _ hwi).symm
  unfold actualRRDatumRestrictionFrameNorm
  change ‖(actualRRSupportFrameMetricMatrix C E σ N hN c w hw).det‖ =
    ‖(actualRRSupportFrameMetricMatrix C E σ N hN c' w' hw').det‖
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
  simp only [hμ, Finset.prod_const_one, one_mul]

theorem arakelovUnc_datumDegree_congr
    (d d' : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (uncDatum% ActualRRPointGreenDatum) C w.embedding N q)
    (h : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding) v,
      ‖dCoord (d w q) v‖ / dCoeff (d w q) = ‖dCoord (d' w q) v‖ / dCoeff (d' w q)) :
    actualRRDatumRestrictionDegree C E N hN d = actualRRDatumRestrictionDegree C E N hN d' := by
  unfold actualRRDatumRestrictionDegree
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [arakelovUnc_datumFrameNorm_congr C E N hN w.embedding (d w) (d' w) (h w)]

end FrameNorm

/-! ### The canonical restriction Gram matrix at `t` -/

section Gram
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (D : (uncLines% actualRRDivisor) C)

theorem arakelovUnc_canonicalFrameGram_scale (t : ℝ) :
    actualRRRestrictionCanonicalFrameGram C E σ hregular hdim hSmooth P A hConnected D t =
      (Real.exp (-2 * t) : ℂ) •
        actualRRRestrictionCanonicalFrameGram C E σ hregular hdim hSmooth P A hConnected D 0 := by
  ext k l
  simp only [actualRRRestrictionCanonicalFrameGram, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- `log ‖frame‖_t = log ‖frame‖_0 − rank · t`. -/
theorem arakelovUnc_canonicalFrameNorm_log (t : ℝ) :
    Real.log (actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected
      D t) =
      Real.log (actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected
        D 0) -
        ((originalSupportedCanonicalDetData C E ((uncLines% actualRRDivisorSheaf) C hregular hdim D)
          ((uncLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank : ℝ) * t := by
  have h0 := actualRRRestrictionCanonicalFrameNorm_pos C hregular hdim E σ hSmooth P A
    hConnected D
  unfold actualRRRestrictionCanonicalFrameNorm at h0 ⊢
  rw [arakelovUnc_canonicalFrameGram_scale, Matrix.det_smul, Fintype.card_fin,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Real.sqrt_mul (by positivity)]
  have h2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity),
    Real.log_mul (pow_ne_zero _ (Real.exp_ne_zero _)) (ne_of_gt h0), Real.log_pow, Real.log_exp]
  ring

end Gram

end ArithCoh.Faltings.RiemannRochConstruction

/-! ### The row of `div̂ f` at a horizontal prime -/

namespace ArithCoh.Faltings.RR
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local instance arakelovUncTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

variable (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

local notation "dv" => actualRRFiniteOrdDivisor C hregular
local notation "Tail" f => (uncLines% actualRRFiniteSheafList) C hregular hdim (dv f) (dv f).support.toList
local notation "hTail" f => (uncLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim
  (dv f) (dv f).support.toList
local notation "dTail" f => fun (w : InfinitePlace K) =>
  actualRRDatumExpScale C ((uncLines% actualRRFiniteSheafList) C hregular hdim (dv f) (dv f).support.toList)
    w.embedding (arakelovPrincipalFibreCoeff C hSmooth P A f w)
    ((uncDatum% actualRRFiniteSheafListPointGreenDatum) C hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) (dv f) (dv f).support.toList)

/-- **The row is the datum restriction degree of `Ô(div̂ f)` along `p`.** -/
theorem arakelovPrincipalRow_eq_datumDegree (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) :
    letI := RR.horizontalCartier_isIntegral C hregular hdim p hp
    arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p =
      actualRRDatumRestrictionDegree C (RR.horizontalCartier C hregular hdim p hp) (Tail f)
        (hTail f) (dTail f) := by
  letI := RR.horizontalCartier_isIntegral C hregular hdim p hp
  rw [actualRRDatumRestrictionDegree_expScale,
    actualRRFiniteWordRestrictionDegree_eq_intersection C hregular hdim hSmooth P A hConnected p hp,
    arakelovUncCanonicalRank_eq_unit,
    ← (uncEuler% actualRRPrimeGenericDegree_eq_original_unitRank) C hregular hdim p hp]
  unfold arakelovPrincipalRow
  rw [Finsupp.sum, ← Finset.sum_map_toList, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **(i) The row at a horizontal prime is `deg Ô(div̂ f)|_p`** (Faltings' A05 restriction),
for every horizontal `p`. -/
theorem arakelovPrincipalRow_eq_restrictionDegree (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) :
    arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p =
      (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected
        (arakelovPrincipal C hregular hSmooth P A f) p hp).arakelovDegree := by
  letI := RR.horizontalCartier_isIntegral C hregular hdim p hp
  rw [arakelovPrincipalRow_eq_datumDegree C hregular hdim hSmooth P A hConnected f p hp]
  unfold actualRRMetrizedHorizontalRestriction MetrizedFractionalLine.arakelovDegree
    actualRRDatumRestrictionDegree
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold actualRRRestrictionNormLogScale
  rw [arakelovUnc_canonicalFrameNorm_log, actualRRRestrictionCanonicalFrameNorm_eq_datum C hregular
    hdim hSmooth P A hConnected _ w, actualRRDatumRestrictionFrameNorm_expScale_log]
  rfl

/-- **The A05 form of the in-support balance**: `deg Ô(div̂ f)|_p = 0` at every horizontal
prime `p` of the support of `div f`. -/
def ArakelovPrincipalRestrictionDegreeZero (f : C.X.functionFieldˣ) : Prop :=
  ∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥), p ∈ (dv f).support →
    (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected
      (arakelovPrincipal C hregular hSmooth P A f) p hp).arakelovDegree = 0

/-- `hS` is exactly the A05 form. -/
theorem arakelovPrincipal_inSupportBalance_iff (f : C.X.functionFieldˣ) :
    (∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ → p ∈ (dv f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0) ↔
      ArakelovPrincipalRestrictionDegreeZero C hregular hdim hSmooth P A hConnected f := by
  refine ⟨fun h p hp hpf => ?_, fun h p hp hpf => ?_⟩
  · rw [← arakelovPrincipalRow_eq_restrictionDegree]; exact h p hp hpf
  · rw [arakelovPrincipalRow_eq_restrictionDegree]; exact h p hp hpf

/-- **Pointwise isometry `Ô(div̂ f) ≅ Ô`** (named Prop): some iso `e : O(div f) ≅ O_X` carries
the Green metric of `O(div f)`, scaled by `e^{-c_w(f)}`, to the trivial metric at every complex
point of every `X_w`. -/
def ArakelovPrincipalGreenIsometry (f : C.X.functionFieldˣ) : Prop :=
  ∃ e : RR.finiteSheafList C hregular hdim (dv f) (dv f).support.toList ≅
      SheafOfModules.unit C.X.ringCatSheaf,
    ∀ (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding)
      (v : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj
        (RR.finiteSheafList C hregular hdim (dv f) (dv f).support.toList)) t.val),
      Real.exp (-arakelovPrincipalFibreCoeff C hSmooth P A f w) *
          coreNorm (actualRRFiniteSheafListPointCore C hregular hdim w.embedding hSmooth (P w)
            (A w) (hConnected w) (dv f) (dv f).support.toList t) v =
        coreNorm (actualRRUnitGreenCore C w.embedding t)
          (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
            ((Scheme.Modules.pullback t.val).mapIso
              ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso e))).toLinearEquiv v)

/-- **(ii) The pointwise isometry gives `deg Ô(div̂ f)|_p = 0`** at every horizontal prime. -/
theorem arakelovPrincipal_restrictionDegree_eq_zero_of_isometry (f : C.X.functionFieldˣ)
    (hI : ArakelovPrincipalGreenIsometry C hregular hdim hSmooth P A hConnected f)
    (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected
      (arakelovPrincipal C hregular hSmooth P A f) p hp).arakelovDegree = 0 := by
  letI := RR.horizontalCartier_isIntegral C hregular hdim p hp
  obtain ⟨e, he⟩ := hI
  rw [← arakelovPrincipalRow_eq_restrictionDegree,
    arakelovPrincipalRow_eq_datumDegree C hregular hdim hSmooth P A hConnected f p hp]
  rw [arakelovUnc_datumDegree_congr C (RR.horizontalCartier C hregular hdim p hp) _ (hTail f)
    (dTail f) (fun w => actualRRDatumPullback C e w.embedding
      (fun t => (uncDatum% actualRRUnitPointGreenDatum) C w.embedding t)) ?_,
    actualRRDatumRestrictionDegree_iso C _ _ _ (hTail f) (locallyRankOne_unit C.X) e,
    actualRRDatumRestrictionDegree_unit]
  intro w t v
  have h := he w t v
  unfold actualRRFiniteSheafListPointCore actualRRUnitGreenCore at h
  rw [(uncDatum% actualRRPointGreenDatumCore.eq_1), (uncDatum% actualRRPointGreenDatumCore.eq_1),
    arakelovUnc_coreNorm_weighted, arakelovUnc_coreNorm_weighted] at h
  simp only [actualRRDatumPullback, actualRRDatumExpScale, LinearEquiv.trans_apply]
  rw [← h, Real.exp_neg]
  field_simp

theorem arakelovPrincipal_restrictionDegreeZero_of_isometry (f : C.X.functionFieldˣ)
    (hI : ArakelovPrincipalGreenIsometry C hregular hdim hSmooth P A hConnected f) :
    ArakelovPrincipalRestrictionDegreeZero C hregular hdim hSmooth P A hConnected f :=
  fun p hp _ => arakelovPrincipal_restrictionDegree_eq_zero_of_isometry C hregular hdim hSmooth
    P A hConnected f hI p hp

/-! ### M5b without `hS` -/

/-- **M5b** from the A05 form `deg Ô(div̂ f)|_p = 0` at the horizontal primes of `div f`. -/
theorem arakelovPrincipal_pair_eq_zero_restrictionDegree
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (h0 : ArakelovPrincipalRestrictionDegreeZero C hregular hdim hSmooth P A hConnected f)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_closed C hregular hdim hSmooth P A hConnected S f
    ((arakelovPrincipal_inSupportBalance_iff C hregular hdim hSmooth P A hConnected f).mpr h0) D

/-- **M5b** from the pointwise isometry `Ô(div̂ f) ≅ Ô`. -/
theorem arakelovPrincipal_pair_eq_zero_isometry
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hI : ArakelovPrincipalGreenIsometry C hregular hdim hSmooth P A hConnected f)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_restrictionDegree C hregular hdim hSmooth P A hConnected S f
    (arakelovPrincipal_restrictionDegreeZero_of_isometry C hregular hdim hSmooth P A hConnected f
      hI) D

end ArithCoh.Faltings.RR

namespace ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RR

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **Theorem 7(a) at genus one** from the A05 form of the in-support balance. -/
theorem faltingsTheorem7a_genusOne_restrictionDegree (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (h0 : ∀ f : X.C₀.X.functionFieldˣ, ArakelovPrincipalRestrictionDegreeZero X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_genusOne_principalClosed N X hmin hgen fun f =>
    (arakelovPrincipal_inSupportBalance_iff X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected f).mpr (h0 f)

/-- **Theorem 7(a) at genus one** from the pointwise isometry `Ô(div̂ f) ≅ Ô`. -/
theorem faltingsTheorem7a_genusOne_isometry (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hI : ∀ f : X.C₀.X.functionFieldˣ, ArakelovPrincipalGreenIsometry X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_genusOne_restrictionDegree N X hmin hgen fun f =>
    arakelovPrincipal_restrictionDegreeZero_of_isometry X.C₀ X.regular X.dim X.smooth (N.P K X)
      (N.A K X) X.connected f (hI f)

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.RR.arakelovPrincipalRow_eq_restrictionDegree
#print axioms ArithCoh.Faltings.RR.arakelovPrincipal_inSupportBalance_iff
#print axioms ArithCoh.Faltings.RR.arakelovPrincipal_restrictionDegree_eq_zero_of_isometry
#print axioms ArithCoh.Faltings.RR.arakelovPrincipal_pair_eq_zero_restrictionDegree
#print axioms ArithCoh.Faltings.RR.arakelovPrincipal_pair_eq_zero_isometry
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne_restrictionDegree
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne_isometry
