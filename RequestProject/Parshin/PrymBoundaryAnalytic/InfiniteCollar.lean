import RequestProject.Parshin.PrymBoundaryAnalytic.CollarLogRadius
import RequestProject.Parshin.PrymBoundaryAnalytic.PairingSeries
import RequestProject.Parshin.PrymBoundaryAnalytic.AnalyticCoefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal NNReal
open Filter Topology MeasureTheory

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

def positiveCollarTerm (f : ℕ → ℂ) (x θ : ℝ) (n : ℕ) : ℂ :=
  f n * (Real.exp ((n+1)*x) : ℂ) * angularMode (n+1) θ

def negativeCollarTerm (g : ℕ → ℂ) (s x θ : ℝ) (n : ℕ) : ℂ :=
  g n * (Real.exp (-(n+1)*(s+x)) : ℂ) * angularMode (-(n+1)) θ

/-- The actual infinite Laurent function on the polar cylinder, not an
expression assigned as its norm. Summability is established below. -/
def infiniteCollar (c : ℂ) (f g : ℕ → ℂ) (s x θ : ℝ) : ℂ :=
  c + (∑' n, positiveCollarTerm f x θ n) + (∑' n, negativeCollarTerm g s x θ n)

def partialCollar (c : ℂ) (f g : ℕ → ℂ) (s : ℝ) (N : ℕ) (x θ : ℝ) : ℂ :=
  c + (∑ n ∈ Finset.range N, positiveCollarTerm f x θ n) +
    (∑ n ∈ Finset.range N, negativeCollarTerm g s x θ n)

def collarSeriesBound (c : ℂ) (f g : ℕ → ℂ) : ℝ :=
  ‖c‖ + (∑' n, ‖f n‖) + (∑' n, ‖g n‖)

theorem angularMode_norm (n : ℤ) (θ : ℝ) : ‖angularMode n θ‖ = 1 := by
  simp [angularMode,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem positiveCollarTerm_norm_le (f : ℕ → ℂ) (x θ : ℝ) (n : ℕ) (hx : x ≤ 0) :
    ‖positiveCollarTerm f x θ n‖ ≤ ‖f n‖ := by
  simp only [positiveCollarTerm,norm_mul,angularMode_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx)

theorem negativeCollarTerm_norm_le (g : ℕ → ℂ) (s x θ : ℝ) (n : ℕ)
    (hx : -s ≤ x) : ‖negativeCollarTerm g s x θ n‖ ≤ ‖g n‖ := by
  simp only [negativeCollarTerm,norm_mul,angularMode_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show 0 ≤ (n : ℝ)+1 by positivity])
    (by linarith)

theorem positiveCollarTerm_summable (f : ℕ → ℂ) (x θ : ℝ)
    (hf : Summable (fun n => ‖f n‖)) (hx : x ≤ 0) :
    Summable (positiveCollarTerm f x θ) :=
  hf.of_norm_bounded (fun n => positiveCollarTerm_norm_le f x θ n hx)

theorem negativeCollarTerm_summable (g : ℕ → ℂ) (s x θ : ℝ)
    (hg : Summable (fun n => ‖g n‖)) (hx : -s ≤ x) :
    Summable (negativeCollarTerm g s x θ) :=
  hg.of_norm_bounded (fun n => negativeCollarTerm_norm_le g s x θ n hx)

theorem partialCollar_tendsto (c : ℂ) (f g : ℕ → ℂ) (s x θ : ℝ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hx : x ∈ Set.Icc (-s) 0) :
    Tendsto (fun N => partialCollar c f g s N x θ) atTop
      (𝓝 (infiniteCollar c f g s x θ)) := by
  exact (tendsto_const_nhds.add
    (positiveCollarTerm_summable f x θ hf hx.2).tendsto_sum_tsum_nat).add
      (negativeCollarTerm_summable g s x θ hg hx.1).tendsto_sum_tsum_nat

theorem partialCollar_norm_le (c : ℂ) (f g : ℕ → ℂ) (s x θ : ℝ) (N : ℕ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hx : x ∈ Set.Icc (-s) 0) : ‖partialCollar c f g s N x θ‖ ≤ collarSeriesBound c f g := by
  have hpos : ‖∑ n ∈ Finset.range N, positiveCollarTerm f x θ n‖ ≤ ∑' n, ‖f n‖ := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖positiveCollarTerm f x θ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖f n‖ := Finset.sum_le_sum
        (fun n _ => positiveCollarTerm_norm_le f x θ n hx.2)
      _ ≤ ∑' n, ‖f n‖ := hf.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hneg : ‖∑ n ∈ Finset.range N, negativeCollarTerm g s x θ n‖ ≤ ∑' n, ‖g n‖ := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖negativeCollarTerm g s x θ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖g n‖ := Finset.sum_le_sum
        (fun n _ => negativeCollarTerm_norm_le g s x θ n hx.1)
      _ ≤ ∑' n, ‖g n‖ := hg.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  unfold partialCollar collarSeriesBound
  calc
    _ ≤ ‖c + ∑ n ∈ Finset.range N, positiveCollarTerm f x θ n‖ +
        ‖∑ n ∈ Finset.range N, negativeCollarTerm g s x θ n‖ := norm_add_le _ _
    _ ≤ ‖c‖ + ‖∑ n ∈ Finset.range N, positiveCollarTerm f x θ n‖ +
        ‖∑ n ∈ Finset.range N, negativeCollarTerm g s x θ n‖ :=
      add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add (le_refl ‖c‖) hpos) hneg

theorem partialCollar_eq_polynomial (c : ℂ) (f g : ℕ → ℂ) (s x θ : ℝ) (N : ℕ) :
    partialCollar c f g s N x θ =
      collarPolynomial c (fun n : Fin N => f n.val) (fun n : Fin N => g n.val) s x θ := by
  simp only [partialCollar,collarPolynomial,Fintype.sum_option,Fintype.sum_sum_type,
    collarCoefficient,collarFrequency]
  simp only [angularMode,Int.cast_zero,zero_mul,Complex.exp_zero,mul_one]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  simp [positiveCollarTerm,negativeCollarTerm,angularMode,
    Int.cast_add,Int.cast_one,Int.cast_natCast,Int.cast_neg,add_assoc]

theorem partialCollar_continuous (c : ℂ) (f g : ℕ → ℂ) (s : ℝ) (N : ℕ) :
    Continuous (fun p : ℝ × ℝ => partialCollar c f g s N p.1 p.2) := by
  unfold partialCollar positiveCollarTerm negativeCollarTerm angularMode
  fun_prop

/-- The actual infinite Gram integral of two infinite Laurent functions. -/
def infiniteCollarGram (c d : ℂ) (f g F G : ℕ → ℂ) (s : ℝ) : ℂ :=
  ∫ x in (-s)..(0 : ℝ), ∫ θ in (0 : ℝ)..(2*Real.pi),
    infiniteCollar c f g s x θ * star (infiniteCollar d F G s x θ)

def partialAngularGram (c d : ℂ) (f g F G : ℕ → ℂ) (s : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2*Real.pi),
    partialCollar c f g s N x θ * star (partialCollar d F G s N x θ)

theorem collarSeriesBound_nonneg (c : ℂ) (f g : ℕ → ℂ) :
    0 ≤ collarSeriesBound c f g := by
  unfold collarSeriesBound
  positivity

theorem partialCollar_pairing_bound (c d : ℂ) (f g F G : ℕ → ℂ)
    (s x θ : ℝ) (N : ℕ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hF : Summable (fun n => ‖F n‖)) (hG : Summable (fun n => ‖G n‖))
    (hx : x ∈ Set.Icc (-s) 0) :
    ‖partialCollar c f g s N x θ * star (partialCollar d F G s N x θ)‖ ≤
      collarSeriesBound c f g * collarSeriesBound d F G := by
  rw [norm_mul,norm_star]
  exact mul_le_mul (partialCollar_norm_le c f g s x θ N hf hg hx)
    (partialCollar_norm_le d F G s x θ N hF hG hx)
    (norm_nonneg _) (collarSeriesBound_nonneg c f g)

/-- Dominated convergence applies to actual angular integrals of the infinite
series. The common bound is proved from coefficient summability. -/
theorem partialAngularGram_tendsto (c d : ℂ) (f g F G : ℕ → ℂ) (s x : ℝ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hF : Summable (fun n => ‖F n‖)) (hG : Summable (fun n => ‖G n‖))
    (hx : x ∈ Set.Icc (-s) 0) :
    Tendsto (fun N => partialAngularGram c d f g F G s N x) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2*Real.pi),
        infiniteCollar c f g s x θ * star (infiniteCollar d F G s x θ))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => collarSeriesBound c f g * collarSeriesBound d F G)
  · apply Eventually.of_forall
    intro N
    have hc : Continuous (fun θ => partialCollar c f g s N x θ *
        star (partialCollar d F G s N x θ)) := by
      unfold partialCollar positiveCollarTerm negativeCollarTerm angularMode
      fun_prop
    exact hc.aestronglyMeasurable
  · exact Eventually.of_forall (fun N => Eventually.of_forall
      (fun θ _ => partialCollar_pairing_bound c d f g F G s x θ N hf hg hF hG hx))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun θ _ =>
      (partialCollar_tendsto c f g s x θ hf hg hx).mul
        (partialCollar_tendsto d F G s x θ hF hG hx).star)

theorem partialAngularGram_continuous (c d : ℂ) (f g F G : ℕ → ℂ)
    (s : ℝ) (N : ℕ) : Continuous (partialAngularGram c d f g F G s N) := by
  unfold partialAngularGram
  simp_rw [partialCollar_eq_polynomial,collar_angular_gram]
  fun_prop

theorem partialAngularGram_norm_le (c d : ℂ) (f g F G : ℕ → ℂ)
    (s x : ℝ) (N : ℕ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hF : Summable (fun n => ‖F n‖)) (hG : Summable (fun n => ‖G n‖))
    (hx : x ∈ Set.Icc (-s) 0) :
    ‖partialAngularGram c d f g F G s N x‖ ≤
      (collarSeriesBound c f g * collarSeriesBound d F G) * |2*Real.pi-(0 : ℝ)| := by
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun θ _ => partialCollar_pairing_bound c d f g F G s x θ N hf hg hF hG hx)

/-- Both nested integrals are genuine Bochner interval integrals. Two dominated
convergence steps justify replacing polynomial collars by the infinite series. -/
theorem collarGram_prefix_tendsto (c d : ℂ) (f g F G : ℕ → ℂ) (s : ℝ)
    (hs : 0 ≤ s)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hF : Summable (fun n => ‖F n‖)) (hG : Summable (fun n => ‖G n‖)) :
    Tendsto (fun N => collarGram c d (fun n : Fin N => f n.val)
      (fun n : Fin N => g n.val) (fun n : Fin N => F n.val) (fun n : Fin N => G n.val) s)
      atTop (𝓝 (infiniteCollarGram c d f g F G s)) := by
  have hxmem (x : ℝ) (hx : x ∈ Set.uIoc (-s) 0) : x ∈ Set.Icc (-s) 0 := by
    rw [Set.uIoc_of_le (by linarith : -s ≤ 0)] at hx
    exact ⟨hx.1.le,hx.2⟩
  have ht : Tendsto (fun N => ∫ x in (-s)..(0 : ℝ), partialAngularGram c d f g F G s N x)
      atTop (𝓝 (infiniteCollarGram c d f g F G s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (collarSeriesBound c f g * collarSeriesBound d F G) *
        |2*Real.pi-(0 : ℝ)|)
    · exact Eventually.of_forall (fun N =>
        (partialAngularGram_continuous c d f g F G s N).aestronglyMeasurable)
    · exact Eventually.of_forall (fun N => Eventually.of_forall (fun x hx =>
        partialAngularGram_norm_le c d f g F G s x N hf hg hF hG (hxmem x hx)))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall (fun x hx =>
        partialAngularGram_tendsto c d f g F G s x hf hg hF hG (hxmem x hx))
  simpa only [collarGram,←partialCollar_eq_polynomial,partialAngularGram] using ht

theorem finiteRegularEnergy_of_summable_norm (f : ℕ → ℂ)
    (hf : Summable (fun n => ‖f n‖)) : finiteRegularEnergy f := by
  let M := ∑' n, ‖f n‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hbound (n : ℕ) : ‖f n‖ ≤ M := hf.le_tsum n (fun _ _ => norm_nonneg _)
  apply (hf.mul_left M).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖f n‖^2/(n+1))]
  calc
    _ ≤ ‖f n‖^2 := div_le_self (sq_nonneg _) (by norm_cast; omega)
    _ ≤ M * ‖f n‖ := by nlinarith [mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg (f n))]

theorem collarGram_prefix_log_formula (c d : ℂ) (f g F G : ℕ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    collarGram c d (fun n : Fin N => f n.val) (fun n : Fin N => g n.val)
      (fun n : Fin N => F n.val) (fun n : Fin N => G n.val) (-Real.log ρ) =
    (2*Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d) +
      (Real.pi : ℂ) *
        ((∑ n ∈ Finset.range N, (radialWeight ρ n : ℂ) * pairedCoefficients f F n) +
         (∑ n ∈ Finset.range N, (radialWeight ρ n : ℂ) * pairedCoefficients g G n)) := by
  rw [collarGram_log_radius c d _ _ _ _ ρ hρ]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp [radialWeight,pairedCoefficients]
  ring

/-- Infinite Parseval for the actual nested collar integral. The logarithmic
residue and the regular-energy remainder are derived from finite integration
and dominated convergence; neither is the definition of this integral. -/
theorem infiniteCollarGram_exact (c d : ℂ) (f g F G : ℕ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hF : Summable (fun n => ‖F n‖)) (hG : Summable (fun n => ‖G n‖)) :
    infiniteCollarGram c d f g F G (-Real.log ρ) =
      (2*Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d) +
        (Real.pi : ℂ) * (regularEnergy ρ (pairedCoefficients f F) +
          regularEnergy ρ (pairedCoefficients g G)) := by
  have hp := regularEnergy_summable ρ (pairedCoefficients f F)
    (pairedCoefficients_summable f F (finiteRegularEnergy_of_summable_norm f hf)
      (finiteRegularEnergy_of_summable_norm F hF)) hρ.le hρ₁
  have hn := regularEnergy_summable ρ (pairedCoefficients g G)
    (pairedCoefficients_summable g G (finiteRegularEnergy_of_summable_norm g hg)
      (finiteRegularEnergy_of_summable_norm G hG)) hρ.le hρ₁
  have hlim := (tendsto_const_nhds (x :=
      (2*Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d))).add
    ((tendsto_const_nhds (x := (Real.pi : ℂ))).mul
      (hp.tendsto_sum_tsum_nat.add hn.tendsto_sum_tsum_nat))
  have hfinite := collarGram_prefix_tendsto c d f g F G (-Real.log ρ)
    (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ₁)) hf hg hF hG
  have he : (fun N => collarGram c d (fun n : Fin N => f n.val) (fun n : Fin N => g n.val)
      (fun n : Fin N => F n.val) (fun n : Fin N => G n.val) (-Real.log ρ)) =
      (fun N => (2*Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d) +
        (Real.pi : ℂ) * ((∑ n ∈ Finset.range N, (radialWeight ρ n : ℂ)*pairedCoefficients f F n) +
          (∑ n ∈ Finset.range N, (radialWeight ρ n : ℂ)*pairedCoefficients g G n))) := by
    funext N
    exact collarGram_prefix_log_formula c d f g F G ρ hρ N
  rw [he] at hfinite
  exact tendsto_nhds_unique hfinite hlim

/-- Geometric coefficient decay proves the absolute summability needed for
the actual-function dominated-convergence calculation. -/
theorem summable_norm_of_geometric_bound (f : ℕ → ℂ) (M r : ℝ)
    (hr : 0 ≤ r) (hr₁ : r < 1) (hbound : ∀ n, ‖f n‖ ≤ M*r^n) :
    Summable (fun n => ‖f n‖) := by
  apply ((summable_geometric_of_lt_one hr hr₁).mul_left M).of_norm_bounded
  intro n
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hbound n

/-- Actual squared-norm integral of the infinite Laurent function. -/
def infiniteCollarEnergy (c : ℂ) (f g : ℕ → ℂ) (s : ℝ) : ℝ :=
  ∫ x in (-s)..(0 : ℝ), ∫ θ in (0 : ℝ)..(2*Real.pi),
    Complex.normSq (infiniteCollar c f g s x θ)

theorem infiniteCollarEnergy_eq_gram (c : ℂ) (f g : ℕ → ℂ) (s : ℝ) :
    (infiniteCollarEnergy c f g s : ℂ) = infiniteCollarGram c c f g f g s := by
  unfold infiniteCollarEnergy infiniteCollarGram
  rw [←intervalIntegral.integral_ofReal]
  congr 1
  funext x
  rw [←intervalIntegral.integral_ofReal]
  simp only [Complex.star_def,Complex.mul_conj]

theorem infiniteCollarEnergy_exact (c : ℂ) (f g : ℕ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖)) :
    infiniteCollarEnergy c f g (-Real.log ρ) =
      2*Real.pi*(-Real.log ρ)*Complex.normSq c +
        Real.pi*(regularEnergy ρ (pairedCoefficients f f) +
          regularEnergy ρ (pairedCoefficients g g)).re := by
  have he := congrArg Complex.re (infiniteCollarEnergy_eq_gram c f g (-Real.log ρ))
  rw [infiniteCollarGram_exact c c f g f g ρ hρ hρ₁ hf hg hf hg] at he
  simpa [Complex.mul_re,Complex.star_def,Complex.mul_conj] using he

theorem analyticTail_summable_norm (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : (1 : ℝ≥0∞) < p.radius) :
    Summable (fun n => ‖analyticTailCoefficients p n‖) := by
  obtain ⟨M,r,hM,hr,hr₁,hbound⟩ := analyticTail_geometric_bound p hp
  exact summable_norm_of_geometric_bound _ M r hr.le hr₁ hbound

/-- For genuine analytic coefficient data with radius exceeding the outer
circle, absolute summability is proved rather than assumed. -/
theorem analytic_infiniteCollarGram_exact (c d : ℂ)
    (p q P Q : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : (1 : ℝ≥0∞) < p.radius) (hq : (1 : ℝ≥0∞) < q.radius)
    (hP : (1 : ℝ≥0∞) < P.radius) (hQ : (1 : ℝ≥0∞) < Q.radius)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    infiniteCollarGram c d (analyticTailCoefficients p) (analyticTailCoefficients q)
      (analyticTailCoefficients P) (analyticTailCoefficients Q) (-Real.log ρ) =
      (2*Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d) +
        (Real.pi : ℂ) *
          (regularEnergy ρ (pairedCoefficients (analyticTailCoefficients p) (analyticTailCoefficients P)) +
           regularEnergy ρ (pairedCoefficients (analyticTailCoefficients q) (analyticTailCoefficients Q))) :=
  infiniteCollarGram_exact _ _ _ _ _ _ ρ hρ hρ₁
    (analyticTail_summable_norm p hp) (analyticTail_summable_norm q hq)
    (analyticTail_summable_norm P hP) (analyticTail_summable_norm Q hQ)

/-- Pinching-limit continuity for the regular remainder of the actual infinite
Gram integral, not merely for the coefficient-energy expression. -/
theorem infiniteCollarGram_regular_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (c d : ℂ) (f g F G : ℕ → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hF : Summable (fun n => ‖F n‖)) (hG : Summable (fun n => ‖G n‖)) :
    Tendsto (fun x => infiniteCollarGram c d f g F G (-Real.log (ρ x)) -
      (2*Real.pi : ℂ) * (-Real.log (ρ x) : ℝ) * (c * star d)) l
      (𝓝 ((Real.pi : ℂ) *
        ((∑' n : ℕ, (1/(n+1) : ℝ) * pairedCoefficients f F n) +
         (∑' n : ℕ, (1/(n+1) : ℝ) * pairedCoefficients g G n)))) := by
  have hclosed : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1 := hrange.mono (fun x hx => ⟨hx.1.le,hx.2⟩)
  have hlim := (tendsto_const_nhds (x := (Real.pi : ℂ))).mul
    ((regular_pairing_tendsto ρ f F hρ hclosed
      (finiteRegularEnergy_of_summable_norm f hf) (finiteRegularEnergy_of_summable_norm F hF)).add
     (regular_pairing_tendsto ρ g G hρ hclosed
      (finiteRegularEnergy_of_summable_norm g hg) (finiteRegularEnergy_of_summable_norm G hG)))
  have he : (fun x => infiniteCollarGram c d f g F G (-Real.log (ρ x)) -
      (2*Real.pi : ℂ) * (-Real.log (ρ x) : ℝ) * (c * star d)) =ᶠ[l]
      (fun x => (Real.pi : ℂ) * (regularEnergy (ρ x) (pairedCoefficients f F) +
        regularEnergy (ρ x) (pairedCoefficients g G))) := by
    filter_upwards [hrange] with x hx
    rw [infiniteCollarGram_exact c d f g F G (ρ x) hx.1 hx.2 hf hg hF hG,
      add_sub_cancel_left]
  exact hlim.congr' he.symm

/-- Matrix of actual infinite collar integrals after subtracting the computed
rank-one residue term. -/
def infiniteCollarRegularMatrix {d : ℕ} (ρ : ℝ) (c : Fin d → ℂ)
    (f g : Fin d → ℕ → ℂ) : Matrix (Fin d) (Fin d) ℂ := fun i j =>
  infiniteCollarGram (c i) (c j) (f i) (g i) (f j) (g j) (-Real.log ρ) -
    (2*Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c i * star (c j))

theorem infiniteCollarRegularMatrix_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (ρ : X → ℝ) (c : Fin d → ℂ) (f g : Fin d → ℕ → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf : ∀ i, Summable (fun n => ‖f i n‖)) (hg : ∀ i, Summable (fun n => ‖g i n‖)) :
    Tendsto (fun x => infiniteCollarRegularMatrix (ρ x) c f g) l
      (𝓝 (collarRegularLimit f g)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact infiniteCollarGram_regular_tendsto ρ (c i) (c j) (f i) (g i) (f j) (g j)
    hρ hrange (hf i) (hg i) (hf j) (hg j)

end ArithCoh.Parshin.PrymBoundaryAnalytic
