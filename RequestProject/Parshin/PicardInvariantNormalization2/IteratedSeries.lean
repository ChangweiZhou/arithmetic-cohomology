import RequestProject.Parshin.PicardInvariantNormalization2.QuadraticModel
import RequestProject.Parshin.PicardToricIntegration.CompletedChart
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization2
open PicardToricIntegration
variable {R : Type*} [CommRing R]
def pairExponent (m n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m,n]
@[simp] lemma pairExponent_zero (m n : ℕ) : pairExponent m n 0 = m := by
  simp [pairExponent]
@[simp] lemma pairExponent_one (m n : ℕ) : pairExponent m n 1 = n := by
  simp [pairExponent]
lemma pairExponent_eta (d : Fin 2 →₀ ℕ) : pairExponent (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

def iterateSeries (p : BivariateSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n => PowerSeries.mk fun m => MvPowerSeries.coeff (pairExponent m n) p

def uniterateSeries (p : PowerSeries (PowerSeries R)) : BivariateSeries R :=
  fun d => PowerSeries.coeff (d 0) (PowerSeries.coeff (d 1) p)

@[simp] lemma iterate_coeff (p : BivariateSeries R) (m n : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff n (iterateSeries p)) =
      MvPowerSeries.coeff (pairExponent m n) p := by
  simp [iterateSeries]
@[simp] lemma uniterate_coeff (p : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (uniterateSeries p) =
      PowerSeries.coeff (d 0) (PowerSeries.coeff (d 1) p) := rfl
@[simp] lemma uniterate_iterate (p : BivariateSeries R) :
    uniterateSeries (iterateSeries p) = p := by
  ext d
  simp [pairExponent_eta]
@[simp] lemma iterate_uniterate (p : PowerSeries (PowerSeries R)) :
    iterateSeries (uniterateSeries p) = p := by
  ext n m
  simp

def iteratedSeriesLinearEquiv : BivariateSeries R ≃ₗ[R] PowerSeries (PowerSeries R) where
  toFun := iterateSeries
  invFun := uniterateSeries
  left_inv := uniterate_iterate
  right_inv := iterate_uniterate
  map_add' p q := by
    ext n m
    simp
  map_smul' r p := by
    ext n m
    simp

def antidiagonalCoordinates :
    ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) ≃ ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun a := ((a.1 1, a.2 1), (a.1 0, a.2 0))
  invFun a := (pairExponent a.2.1 a.1.1, pairExponent a.2.2 a.1.2)
  left_inv a := by simp [pairExponent_eta]
  right_inv a := by simp

lemma antidiagonal_coordinates_mem (m n : ℕ) (a : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :
    a ∈ Finset.antidiagonal (pairExponent m n) ↔
    antidiagonalCoordinates a ∈
      (Finset.antidiagonal n).product (Finset.antidiagonal m) := by
  change a ∈ Finset.antidiagonal (pairExponent m n) ↔
    ((a.1 1, a.2 1), (a.1 0, a.2 0)) ∈ _
  simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_antidiagonal]
  constructor
  · intro h
    constructor
    · simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    · simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  · rintro ⟨h₁,h₀⟩
    ext i
    fin_cases i <;> simp_all

lemma iterate_mul (p q : BivariateSeries R) :
    iterateSeries (p*q) = iterateSeries p * iterateSeries q := by
  ext n m
  rw [iterate_coeff, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  simp only [PowerSeries.coeff_mul]
  simp only [iterate_coeff]
  change _ = ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal m,
    (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      MvPowerSeries.coeff (pairExponent a.2.1 a.1.1) p *
      MvPowerSeries.coeff (pairExponent a.2.2 a.1.2) q) (x,y)
  rw [← Finset.sum_product (Finset.antidiagonal n) (Finset.antidiagonal m)
    (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      MvPowerSeries.coeff (pairExponent a.2.1 a.1.1) p *
      MvPowerSeries.coeff (pairExponent a.2.2 a.1.2) q)]
  apply Finset.sum_equiv antidiagonalCoordinates (antidiagonal_coordinates_mem m n)
  intro a ha
  simp [antidiagonalCoordinates, pairExponent_eta]

def iteratedSeriesRingEquiv : BivariateSeries R ≃+* PowerSeries (PowerSeries R) where
  __ := iteratedSeriesLinearEquiv.toAddEquiv
  map_mul' := iterate_mul
end ArithCoh.Parshin.PicardInvariantNormalization2

