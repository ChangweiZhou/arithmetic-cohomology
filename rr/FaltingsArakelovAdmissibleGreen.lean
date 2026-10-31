import FaltingsIfaceAdmissible
import RequestProject.Archimedean.ComplexFibreNormalizedGreenPotential
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
import RequestProject.Archimedean.ComplexFibreHausdorff

/-! # G04. Admissible metrics from the Green function (arch lane, M14)

Faltings p. 393–394 (and p. 390–391): `G(P,Q) = ‖1‖(P)` for the metric on `O(Q)`; for a divisor
`D` on `X_σ` there is a metric on `O(D)` such that `D = P` gives the `G(P,·)` and the
isomorphisms `O(D₁ + D₂) ≅ O(D₁) ⊗ O(D₂)` are isometries; these metrics are admissible.

For an arbitrary smooth area density `A` (μ_Ar is M3) and the HEAD Green function `G_A`:

* `arakelovGreenLogNorm D q = Σ_P n_P log G_A(P, q)` is `log ‖1_D‖(q)` for the canonical
  section `1_D` of `O(D)`; `arakelovGreenLogNorm_single` (`‖1‖_{O(P)} = G(P, ·)`) and
  `arakelovGreenLogNorm_add` (the tensor law, as an exact identity).
* `arakelovGlobalAreaMeasure_singleton`: `μ_A {p} = 0`.
* **Curvature as a current** (`arakelovGreenLogNorm_current`): for every smooth `φ`,
  `∫ log ‖1_D‖ · Δ_F φ dμ_A = -Σ_P n_P φ(P) + (deg D / V) ∫ φ dμ_A`, i.e.
  `c₁(O(D), ‖·‖) - δ_D = deg D · μ_A / V` (Poincaré–Lelong form of admissibility).
* `arakelovGreenLogNorm_admissibleOn`: the frame `1_D` on `X_σ ∖ supp D` is d6-admissible of
  degree `deg D`.
* `arakelovGreenFramedMetric D`: the framed metric (frame `1_D` off the support, frames
  `z_P^{n_P} 1_D` near the support points); `arakelovGreenFramedMetric_admissible`: it is
  d6-admissible of degree `deg D` GIVEN the named chart Prop
  `ArakelovChartLogPoincareLelong` (∫ log|z_P - z_P(P)| Δ_F φ dμ_A = -φ(P)), which is NOT
  proved here.
* The fibre metric on `O(P)[P]` through the regular part is HEAD
  `complexFibreMultiplicativeGreen_ratio_limit`; chart covariance is HEAD
  `actualGreenResidue_chart_change`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovGreenAdmPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovGreenAdmPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovGreenAdmPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance arakelovGreenAdmPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

/-- Points have area zero. -/
theorem arakelovGlobalAreaMeasure_singleton (p : Pt) : μA {p} = 0 := by
  unfold complexFibreGlobalAreaMeasure
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  let φ := complexFibreLineFrameChart C σ hSmooth O i.val
  rw [Measure.map_apply_of_aemeasurable
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i) (measurableSet_singleton p)]
  unfold complexFibreChartAreaMeasure
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' φ.open_target.measurableSet]
  apply measure_mono_null (t := {φ p})
  · rintro z ⟨hz, hzt⟩
    have hz' : φ.symm z = p := hz
    rw [Set.mem_singleton_iff, ← hz', φ.right_inv hzt]
  · exact measure_singleton _

/-- `log ‖1_D‖` for the Green metric on `O(D)`, `D = Σ n_P P` a divisor on `X_σ`. -/
def arakelovGreenLogNorm (D : Pt →₀ ℤ) (q : Pt) : ℝ :=
  D.sum fun p n => (n : ℝ) * Real.log (GA p q)

variable {C σ} in
/-- The degree of a divisor on `X_σ`. -/
def arakelovDivisorDegree (D : Pt →₀ ℤ) : ℝ := D.sum fun _ n => (n : ℝ)

/-- `‖1‖_{O(P)}(Q) = G(P, Q)`. -/
theorem arakelovGreenLogNorm_single (p q : Pt) :
    arakelovGreenLogNorm C σ hSmooth P A hConnected (Finsupp.single p 1) q = Real.log (GA p q) := by
  rw [arakelovGreenLogNorm, Finsupp.sum_single_index] <;> simp

/-- **Tensor law**: `‖1_{D₁+D₂}‖ = ‖1_{D₁}‖ · ‖1_{D₂}‖`. -/
theorem arakelovGreenLogNorm_add (D₁ D₂ : Pt →₀ ℤ) (q : Pt) :
    arakelovGreenLogNorm C σ hSmooth P A hConnected (D₁ + D₂) q =
      arakelovGreenLogNorm C σ hSmooth P A hConnected D₁ q +
        arakelovGreenLogNorm C σ hSmooth P A hConnected D₂ q := by
  unfold arakelovGreenLogNorm
  rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring

/-- One point: `∫ log G(p,·) Δ_F φ dμ_A = -φ(p) + V⁻¹ ∫ φ dμ_A`. -/
theorem arakelovGreenLog_current (p : Pt) (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun q => ((Real.log (GA p q) : ℝ) : ℂ) * (LF φ).val q) μA ∧
      (∫ q, ((Real.log (GA p q) : ℝ) : ℂ) * (LF φ).val q ∂μA) =
        -φ.val p + (((Measure.real μA univ)⁻¹ : ℝ) : ℂ) * ∫ q, φ.val q ∂μA := by
  have hw := complexFibreNormalizedLogPotential_faltings_weak_identity C σ hSmooth P A hConnected p φ
  have hae : (fun q => ((Real.log (GA p q) : ℝ) : ℂ) * (LF φ).val q) =ᵐ[μA]
      fun q => -(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected p q * (LF φ).val q) := by
    have hnull : ∀ᵐ q ∂μA, q ≠ p := by
      rw [ae_iff]
      simpa using arakelovGlobalAreaMeasure_singleton C σ hSmooth P A p
    filter_upwards [hnull] with q hq
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected p q hq, Real.log_exp]
    have him := complexFibreNormalizedLogPotential_im C σ hSmooth P A hConnected p q
    have hre : ((-(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected p q).re : ℝ) : ℂ) =
        -complexFibreNormalizedLogPotential C σ hSmooth P A hConnected p q := by
      apply Complex.ext <;> simp [him]
    rw [hre, neg_mul]
  refine ⟨(hw.1.neg).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_neg, hw.2]
  ring

/-- **Curvature of the Green metric on `O(D)` as a current** (Poincaré–Lelong form):
`∫ log ‖1_D‖ Δ_F φ dμ_A = -Σ_P n_P φ(P) + (deg D / V) ∫ φ dμ_A`. -/
theorem arakelovGreenLogNorm_current (D : Pt →₀ ℤ)
    (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun q => ((arakelovGreenLogNorm C σ hSmooth P A hConnected D q : ℝ) : ℂ) *
        (LF φ).val q) μA ∧
      (∫ q, ((arakelovGreenLogNorm C σ hSmooth P A hConnected D q : ℝ) : ℂ) * (LF φ).val q ∂μA) =
        -(D.sum fun p n => (n : ℂ) * φ.val p) +
          ((arakelovDivisorDegree D / Measure.real μA univ : ℝ) : ℂ) * ∫ q, φ.val q ∂μA := by
  have hfun : (fun q => ((arakelovGreenLogNorm C σ hSmooth P A hConnected D q : ℝ) : ℂ) *
      (LF φ).val q) = fun q => ∑ p ∈ D.support,
        (D p : ℂ) * (((Real.log (GA p q) : ℝ) : ℂ) * (LF φ).val q) := by
    funext q
    rw [arakelovGreenLogNorm, Finsupp.sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [hfun]
  have hint : ∀ p ∈ D.support, Integrable
      (fun q => (D p : ℂ) * (((Real.log (GA p q) : ℝ) : ℂ) * (LF φ).val q)) μA :=
    fun p _ => (arakelovGreenLog_current C σ hSmooth P A hConnected p φ).1.const_mul _
  refine ⟨integrable_finset_sum _ hint, ?_⟩
  rw [integral_finset_sum _ hint]
  simp_rw [integral_const_mul, (arakelovGreenLog_current C σ hSmooth P A hConnected _ φ).2]
  simp only [arakelovDivisorDegree, Finsupp.sum]
  push_cast
  rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **G04 via d6** off the support: the frame `1_D` on `X_σ ∖ supp D` is admissible of degree
`deg D`. -/
theorem arakelovGreenLogNorm_admissibleOn (D : Pt →₀ ℤ) :
    ArakelovAdmissibleOn C σ hSmooth P A ((D.support : Set Pt)ᶜ)
      (arakelovGreenLogNorm C σ hSmooth P A hConnected D) (arakelovDivisorDegree D) := by
  intro φ hφ
  obtain ⟨hi, he⟩ := arakelovGreenLogNorm_current C σ hSmooth P A hConnected D φ
  refine ⟨hi, ?_⟩
  rw [he]
  have hz : (D.sum fun p n => (n : ℂ) * φ.val p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have : φ.val p = 0 := image_eq_zero_of_notMem_tsupport fun h => hφ h (Finset.mem_coe.mpr hp)
    show (D p : ℂ) * φ.val p = 0
    rw [this, mul_zero]
  rw [hz, neg_zero, zero_add]

/-! ### Frames at the support points -/

/-- The canonical chart at `p` (the HEAD Green chart). -/
abbrev arakelovGreenPoleChart (p : Pt) : OpenPartialHomeomorph Pt ℂ :=
  complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)

/-- **Named Prop (NOT proved here): chart Poincaré–Lelong.** For the canonical coordinate
`z_p` at `p` and every smooth `φ` supported in its chart,
`∫ log |z_p - z_p(p)| · Δ_F φ dμ_A = -φ(p)` (with integrability). Since
`Δ_F φ dμ_A = -(2π)⁻¹ Δ_Euclid φ dx dy` in the chart this is `Δ_E log|z| = 2π δ₀`. -/
def ArakelovChartLogPoincareLelong : Prop :=
  ∀ (p : Pt) (φ : complexFibreSmoothScalarSubmodule C σ hSmooth),
    tsupport φ.val ⊆ (arakelovGreenPoleChart C σ hSmooth p).source →
      Integrable (fun q => ((Real.log ‖arakelovGreenPoleChart C σ hSmooth p q -
          arakelovGreenPoleChart C σ hSmooth p p‖ : ℝ) : ℂ) * (LF φ).val q) μA ∧
        (∫ q, ((Real.log ‖arakelovGreenPoleChart C σ hSmooth p q -
          arakelovGreenPoleChart C σ hSmooth p p‖ : ℝ) : ℂ) * (LF φ).val q ∂μA) = -φ.val p

/-- **The Green framed metric on `O(D)`**: the frame `1_D` off the support, and near each
support point `p` the frame `z_p^{-n_p}`-twisted `1_D` with log-norm
`log ‖1_D‖ - n_p log |z_p - z_p(p)|`. -/
def arakelovGreenFramedMetric (D : Pt →₀ ℤ) : ArakelovFramedMetric C σ where
  ι := Option D.support
  dom
    | none => ((D.support : Set Pt)ᶜ)
    | some p => (arakelovGreenPoleChart C σ hSmooth p.1).source ∩
        ((D.support.erase p.1 : Finset Pt) : Set Pt)ᶜ
  isOpen_dom
    | none => (D.support.finite_toSet).isClosed.isOpen_compl
    | some p => (arakelovGreenPoleChart C σ hSmooth p.1).open_source.inter
        (D.support.erase p.1).finite_toSet.isClosed.isOpen_compl
  cover q := by
    classical
    by_cases hq : q ∈ D.support
    · refine ⟨some ⟨q, hq⟩, complexFibreLineFrameChart_mem_source C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ q), ?_⟩
      simp
    · exact ⟨none, by simpa using hq⟩
  logNorm
    | none => arakelovGreenLogNorm C σ hSmooth P A hConnected D
    | some p => fun q => arakelovGreenLogNorm C σ hSmooth P A hConnected D q -
        (D p.1 : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth p.1 q -
          arakelovGreenPoleChart C σ hSmooth p.1 p.1‖

/-- **G04 through d6** (conditional on the named chart Prop): the Green metric on `O(D)` is
admissible of degree `deg D`. -/
theorem arakelovGreenFramedMetric_admissibleOfDegree
    (hPL : ArakelovChartLogPoincareLelong C σ hSmooth P A) (D : Pt →₀ ℤ) :
    (arakelovGreenFramedMetric C σ hSmooth P A hConnected D).AdmissibleOfDegree P A
      (arakelovDivisorDegree D) := by
  rintro (_ | ⟨p, hp⟩)
  · exact arakelovGreenLogNorm_admissibleOn C σ hSmooth P A hConnected D
  · intro φ hφ
    have hφ1 : tsupport φ.val ⊆ (arakelovGreenPoleChart C σ hSmooth p).source :=
      hφ.trans Set.inter_subset_left
    obtain ⟨hi1, he1⟩ := arakelovGreenLogNorm_current C σ hSmooth P A hConnected D φ
    obtain ⟨hi2, he2⟩ := hPL p φ hφ1
    have hfun : (fun q => ((((arakelovGreenFramedMetric C σ hSmooth P A hConnected D).logNorm
        (some ⟨p, hp⟩) q) : ℝ) : ℂ) * (LF φ).val q) =
        fun q => ((arakelovGreenLogNorm C σ hSmooth P A hConnected D q : ℝ) : ℂ) * (LF φ).val q -
          (D p : ℂ) * (((Real.log ‖arakelovGreenPoleChart C σ hSmooth p q -
            arakelovGreenPoleChart C σ hSmooth p p‖ : ℝ) : ℂ) * (LF φ).val q) := by
      funext q
      change (((arakelovGreenLogNorm C σ hSmooth P A hConnected D q -
        (D p : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth p q -
          arakelovGreenPoleChart C σ hSmooth p p‖ : ℝ)) : ℂ) * (LF φ).val q = _
      push_cast
      ring
    rw [hfun]
    refine ⟨hi1.sub (hi2.const_mul _), ?_⟩
    rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul, he1, he2]
    have hsum : (D.sum fun r n => (n : ℂ) * φ.val r) = (D p : ℂ) * φ.val p := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hp]
      rw [Finset.sum_eq_zero, add_zero]
      intro r hr
      have hr' : r ∉ tsupport φ.val := fun h =>
        (hφ h).2 (Finset.mem_coe.mpr hr)
      rw [image_eq_zero_of_notMem_tsupport hr', mul_zero]
    rw [hsum]
    ring

theorem arakelovGreenFramedMetric_admissible
    (hPL : ArakelovChartLogPoincareLelong C σ hSmooth P A) (D : Pt →₀ ℤ) :
    (arakelovGreenFramedMetric C σ hSmooth P A hConnected D).Admissible P A :=
  ⟨_, arakelovGreenFramedMetric_admissibleOfDegree C σ hSmooth P A hConnected hPL D⟩

end ArithCoh.Faltings.RiemannRochConstruction
