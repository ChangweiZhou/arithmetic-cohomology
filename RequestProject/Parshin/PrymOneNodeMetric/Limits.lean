module
public import RequestProject.Parshin.PrymOneNodeMetric.SymmetricSquare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymOneNodeMetric

def quotientCometric {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (G : Matrix (Fin m) (Fin m) ℂ) := A * G⁻¹ * A.conjTranspose

/-- The geometric determinant quotient norm when the supplied quotient
cometric is positive. Values outside that domain are totalized by real sqrt. -/
def determinantQuotientNorm {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (Real.sqrt Q.det.re)⁻¹

def nodeScale (L : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then (L : ℂ) else 1)

theorem nodeScale_det (L : ℝ) : (nodeScale L).det = (L : ℂ) := by
  simp [nodeScale,Matrix.det_diagonal]

theorem nodeScale_conjTranspose (L : ℝ) : (nodeScale L).conjTranspose = nodeScale L := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [nodeScale,Matrix.conjTranspose_apply,Matrix.diagonal,hi]
  · simp [nodeScale,Matrix.conjTranspose_apply,Matrix.diagonal,hij,Ne.symm hij]

theorem node_rescale_det (L : ℝ) (Q : Matrix (Fin 6) (Fin 6) ℂ) :
    (nodeScale L * Q * nodeScale L).det.re = L^2 * Q.det.re := by
  rw [Matrix.det_mul,Matrix.det_mul,nodeScale_det]
  simp [Complex.mul_re]
  ring

/-- Exact coordinate identity: the original source metric is retained. -/
theorem normalized_quotient_identity {m : ℕ}
    (A : Matrix (Fin 6) (Fin m) ℂ) (G D : Matrix (Fin m) (Fin m) ℂ)
    (L : ℝ) (hD : IsUnit D) (hstar : D.conjTranspose = D) :
    quotientCometric (nodeScale L * A * D) (D * G * D) =
      nodeScale L * quotientCometric A G * nodeScale L := by
  have hd := (Matrix.isUnit_iff_isUnit_det D).mp hD
  unfold quotientCometric
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hstar,nodeScale_conjTranspose]
  calc
    _ = nodeScale L * A * (D * D⁻¹) * G⁻¹ * (D⁻¹ * D) *
        A.conjTranspose * nodeScale L := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv D hd,Matrix.nonsing_inv_mul D hd]
      simp [Matrix.mul_assoc]

/-- A genuine nonsingular selected minor supplies the needed limiting rank. -/
theorem vecMul_injective_of_selected_minor {r m : ℕ}
    (Z : Matrix (Fin r) (Fin m) ℂ) (s : Fin r → Fin m)
    (hs : IsUnit (Z.submatrix id s)) : Function.Injective Z.vecMul := by
  intro u v he
  apply (Matrix.vecMul_injective_iff_isUnit.mpr hs)
  ext j
  have hj := congrFun he (s j)
  simpa [Matrix.vecMul,dotProduct,Matrix.submatrix_apply] using hj

theorem quotientCometric_limit {X : Type*} {l : Filter X} {r m : ℕ}
    (A : X → Matrix (Fin r) (Fin m) ℂ) (G : X → Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin r) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hA : Tendsto A l (𝓝 Z)) (hG : Tendsto G l (𝓝 G₀)) (hunit : IsUnit G₀) :
    Tendsto (fun x => quotientCometric (A x) (G x)) l (𝓝 (quotientCometric Z G₀)) := by
  have hi := matrix_inverse_tendsto G G₀ hG hunit
  have hc : Continuous (fun p : (Matrix (Fin r) (Fin m) ℂ) ×
      (Matrix (Fin m) (Fin m) ℂ) => p.1 * p.2 * p.1.conjTranspose) := by
    exact (continuous_fst.matrix_mul continuous_snd).matrix_mul
      continuous_fst.matrix_conjTranspose
  have hp : Tendsto (fun x => (A x,(G x)⁻¹)) l (𝓝 (Z,G₀⁻¹)) := hA.prodMk_nhds hi
  have ht := (hc.tendsto (Z,G₀⁻¹)).comp hp
  simpa only [Function.comp_def,quotientCometric] using ht

/-- Derive the scaled determinant limit from normalized multiplication and
source-Gram limits. The final determinant exponent is a conclusion. -/
theorem scaled_determinant_limit {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (L : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ)
    (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hA : Tendsto (fun x => nodeScale (L x) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀)) (hunit : IsUnit G₀) :
    Tendsto (fun x => L x ^ 2 * (quotientCometric (A x) (G x)).det.re) l
      (𝓝 (quotientCometric Z G₀).det.re) := by
  have hq := quotientCometric_limit _ _ Z G₀ hA hG hunit
  have hd := (continuous_id.matrix_det.tendsto (quotientCometric Z G₀)).comp hq
  have hr := (Complex.continuous_re.tendsto _).comp hd
  simpa only [Function.comp_def,id_eq,
    normalized_quotient_identity _ _ _ _ (hD _) (hstar _),node_rescale_det] using hr

/-- Positivity of the leading constant follows from a positive source limit
and an actual nonzero limiting minor, rather than being assumed separately. -/
theorem leading_determinant_pos {m : ℕ}
    (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hG : G₀.PosDef) (s : Fin 6 → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    0 < (quotientCometric Z G₀).det.re := by
  exact PrymIndependent.sourceCometricGram_det_re_pos Z G₀⁻¹ hG.inv
    (vecMul_injective_of_selected_minor Z s hs)

theorem inverse_sqrt_scaled (L q : ℝ) (hL : 0 < L) :
    (Real.sqrt (L^2*q))⁻¹ = (Real.sqrt q)⁻¹ / L := by
  rw [Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq hL.le,mul_inv_rev]
  rfl

/-- Converts a derived scaled determinant limit to the quotient norm limit. -/
theorem quotient_norm_limit {X : Type*} {l : Filter X}
    (Q : X → Matrix (Fin 6) (Fin 6) ℂ) (L : X → ℝ) (c : ℝ)
    (hc : 0 < c) (hL : ∀ᶠ x in l, 0 < L x)
    (hdet : Tendsto (fun x => L x ^ 2 * (Q x).det.re) l (𝓝 c)) :
    Tendsto (fun x => determinantQuotientNorm (Q x) / L x) l
      (𝓝 ((Real.sqrt c)⁻¹)) := by
  have hs := (Real.continuous_sqrt.tendsto c).comp hdet
  have hi := hs.inv₀ (ne_of_gt (Real.sqrt_pos.2 hc))
  apply hi.congr'
  filter_upwards [hL] with x hx
  exact inverse_sqrt_scaled (L x) (Q x).det.re hx

/-- Stronger than a bounded error: the logarithmic correction converges. -/
theorem quotient_log_correction_limit {X : Type*} {l : Filter X}
    (Q : X → Matrix (Fin 6) (Fin 6) ℂ) (L : X → ℝ) (c : ℝ)
    (hc : 0 < c) (hL : ∀ᶠ x in l, 0 < L x)
    (hdet : Tendsto (fun x => L x ^ 2 * (Q x).det.re) l (𝓝 c)) :
    Tendsto (fun x => Real.log (determinantQuotientNorm (Q x)) - Real.log (L x)) l
      (𝓝 (-(1/2)*Real.log c)) := by
  have hn := quotient_norm_limit Q L c hc hL hdet
  have hcp : 0 < (Real.sqrt c)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 hc)
  have hl := (Real.continuousAt_log (ne_of_gt hcp)).tendsto.comp hn
  have hev : ∀ᶠ x in l, 0 < determinantQuotientNorm (Q x) / L x :=
    hn.eventually (eventually_gt_nhds hcp)
  have heq : (fun x => Real.log (determinantQuotientNorm (Q x) / L x)) =ᶠ[l]
      (fun x => Real.log (determinantQuotientNorm (Q x)) - Real.log (L x)) := by
    filter_upwards [hev,hL] with x hx hxl
    have hnz : determinantQuotientNorm (Q x) ≠ 0 := by
      intro hz
      simp [hz] at hx
    exact Real.log_div hnz (ne_of_gt hxl)
  have hconst : Real.log ((Real.sqrt c)⁻¹) = -(1/2)*Real.log c := by
    rw [Real.log_inv,Real.log_sqrt hc.le]
    ring
  rw [hconst] at hl
  exact hl.congr' heq

end ArithCoh.Parshin.PrymOneNodeMetric
