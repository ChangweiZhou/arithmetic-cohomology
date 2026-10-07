module
public import RequestProject.Parshin.PrymBoundaryAnalytic.WeightedLimits
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

open PrymOneNodeMetric

/-- The auxiliary parameter is `r = sqrt L`; this avoids fractional powers.
Identifying any profile with a geometric boundary family is an external task. -/
def fullDelta0Weights (r : ℝ) : Fin 6 → ℝ := ![1,1,1,1,1,r^2]
def ordinaryDelta0Weights (r : ℝ) : Fin 6 → ℝ := ![1,1,1,r,r,r^2]
def delta1Weights (r : ℝ) : Fin 6 → ℝ := ![1,1,1,1,r,r^2]

theorem fullDelta0Weights_pos (r : ℝ) (hr : 0 < r) : ∀ i, 0 < fullDelta0Weights r i := by
  intro i
  fin_cases i <;> simp [fullDelta0Weights,pow_pos hr]

theorem ordinaryDelta0Weights_pos (r : ℝ) (hr : 0 < r) :
    ∀ i, 0 < ordinaryDelta0Weights r i := by
  intro i
  fin_cases i <;> simp [ordinaryDelta0Weights,pow_pos hr,hr]

theorem delta1Weights_pos (r : ℝ) (hr : 0 < r) : ∀ i, 0 < delta1Weights r i := by
  intro i
  fin_cases i <;> simp [delta1Weights,pow_pos hr,hr]

theorem fullDelta0Weights_product (r : ℝ) : scaleProduct (fullDelta0Weights r) = r^2 := by
  simp [scaleProduct,fullDelta0Weights,Fin.prod_univ_succ]

theorem ordinaryDelta0Weights_product (r : ℝ) :
    scaleProduct (ordinaryDelta0Weights r) = r^4 := by
  simp [scaleProduct,ordinaryDelta0Weights,Fin.prod_univ_succ]
  ring

theorem delta1Weights_product (r : ℝ) : scaleProduct (delta1Weights r) = r^3 := by
  simp [scaleProduct,delta1Weights,Fin.prod_univ_succ]
  ring

theorem fullDelta0Scale_det (r : ℝ) : (targetScale (fullDelta0Weights r)).det = (r^2 : ℝ) := by
  rw [targetScale_det,fullDelta0Weights_product]

theorem ordinaryDelta0Scale_det (r : ℝ) :
    (targetScale (ordinaryDelta0Weights r)).det = (r^4 : ℝ) := by
  rw [targetScale_det,ordinaryDelta0Weights_product]

theorem delta1Scale_det (r : ℝ) : (targetScale (delta1Weights r)).det = (r^3 : ℝ) := by
  rw [targetScale_det,delta1Weights_product]

/-- Translation back to `L`: full, ordinary and separating norm scales are
respectively `L`, `L²`, and `L * sqrt L`. -/
theorem fullDelta0Weights_sqrt_product (L : ℝ) (hL : 0 ≤ L) :
    scaleProduct (fullDelta0Weights (Real.sqrt L)) = L := by
  rw [fullDelta0Weights_product,Real.sq_sqrt hL]

theorem ordinaryDelta0Weights_sqrt_product (L : ℝ) (hL : 0 ≤ L) :
    scaleProduct (ordinaryDelta0Weights (Real.sqrt L)) = L^2 := by
  rw [ordinaryDelta0Weights_product]
  calc
    (Real.sqrt L)^4 = ((Real.sqrt L)^2)^2 := by ring
    _ = L^2 := by rw [Real.sq_sqrt hL]

theorem delta1Weights_sqrt_product (L : ℝ) (hL : 0 ≤ L) :
    scaleProduct (delta1Weights (Real.sqrt L)) = L * Real.sqrt L := by
  rw [delta1Weights_product]
  calc
    (Real.sqrt L)^3 = (Real.sqrt L)^2 * Real.sqrt L := by ring
    _ = L * Real.sqrt L := by rw [Real.sq_sqrt hL]

theorem metricProfile_log_in_L (r : ℝ) (k : ℕ) :
    (k : ℝ) * Real.log r = ((k : ℝ)/2) * Real.log (r^2) := by
  rw [Real.log_pow]
  ring

/-- All leading coefficients are computed from the limiting actual matrices.
The exponent is the determinant of the supplied target-coordinate profile. -/
def MetricProfileConclusion {X : Type*} (l : Filter X) {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (k : ℕ) : Prop :=
  let c := (quotientCometric Z G₀).det.re
  0 < c ∧
  Tendsto (fun x => r x ^ (k*2) * (quotientCometric (A x) (G x)).det.re) l (𝓝 c) ∧
  Tendsto (fun x => determinantQuotientNorm (quotientCometric (A x) (G x)) / r x^k)
    l (𝓝 ((Real.sqrt c)⁻¹)) ∧
  Tendsto (fun x => Real.log (determinantQuotientNorm (quotientCometric (A x) (G x))) -
    (k : ℝ) * Real.log (r x)) l (𝓝 (-(1/2)*Real.log c))

theorem metric_profile_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (w : X → Fin 6 → ℝ) (r : X → ℝ) (k : ℕ)
    (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hw : ∀ᶠ x in l, ∀ i, 0 < w x i)
    (hprod : ∀ x, scaleProduct (w x) = r x ^ k)
    (hA : Tendsto (fun x => targetScale (w x) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    MetricProfileConclusion l A G r Z G₀ k := by
  have h := weighted_metric_asymptotics A G D w Z G₀ hD hstar hw hA hG hpositive s hs
  simpa only [MetricProfileConclusion,hprod,←pow_mul,Real.log_pow] using h

/-- Conditional full-packet Delta0 conclusion: determinant order `r⁻⁴`,
norm order `r² = L`. The required matrix limits are explicit hypotheses. -/
theorem full_delta0_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hA : Tendsto (fun x => targetScale (fullDelta0Weights (r x)) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    MetricProfileConclusion l A G r Z G₀ 2 := by
  apply metric_profile_asymptotics A G D (fun x => fullDelta0Weights (r x)) r 2 Z G₀
    hD hstar _ (fun x => fullDelta0Weights_product (r x)) hA hG hpositive s hs
  filter_upwards [hr] with x hx
  exact fullDelta0Weights_pos _ hx

/-- Conditional ordinary-root Delta0 conclusion: determinant order `r⁻⁸`,
norm order `r⁴ = L²`, distinct from the full packet's exponent. -/
theorem ordinary_delta0_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hA : Tendsto (fun x => targetScale (ordinaryDelta0Weights (r x)) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    MetricProfileConclusion l A G r Z G₀ 4 := by
  apply metric_profile_asymptotics A G D (fun x => ordinaryDelta0Weights (r x)) r 4 Z G₀
    hD hstar _ (fun x => ordinaryDelta0Weights_product (r x)) hA hG hpositive s hs
  filter_upwards [hr] with x hx
  exact ordinaryDelta0Weights_pos _ hx

/-- Conditional Delta1 conclusion: determinant order `r⁻⁶`,
norm order `r³ = L^(3/2)`. This theorem does not supply separating plumbing. -/
theorem delta1_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (r : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hA : Tendsto (fun x => targetScale (delta1Weights (r x)) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin 6 → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    MetricProfileConclusion l A G r Z G₀ 3 := by
  apply metric_profile_asymptotics A G D (fun x => delta1Weights (r x)) r 3 Z G₀
    hD hstar _ (fun x => delta1Weights_product (r x)) hA hG hpositive s hs
  filter_upwards [hr] with x hx
  exact delta1Weights_pos _ hx

end ArithCoh.Parshin.PrymBoundaryAnalytic
