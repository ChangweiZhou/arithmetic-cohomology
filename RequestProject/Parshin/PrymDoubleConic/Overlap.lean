import RequestProject.Parshin.PrymDoubleConic.ChartPieces

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! The actual coordinate-ring overlap, after the two chart producers.
Only s*r=1 is required. No desired matrix, rank, divisor, or line degree
is supplied as a hypothesis. -/

namespace ArithCoh.Parshin.PrymDoubleConic

noncomputable section
open MvPolynomial

variable {R : Type*} [CommRing R]

theorem chartQuotient_C {σ : Type*} (I : Ideal (MvPolynomial σ R)) (a : R) :
    Ideal.Quotient.mk I (C a) = algebraMap R (MvPolynomial σ R ⧸ I) a := by
  simpa only [MvPolynomial.algebraMap_eq] using (Ideal.Quotient.mkₐ R I).commutes a

def finiteChartVariable (s : R) (i : Fin 4) : WeightedPencilRing s :=
  Ideal.Quotient.mk (weightedPencilIdeal s) (X i)

def infinityChartVariable (r : R) (i : Fin 3) : InfinityPencilRing r :=
  Ideal.Quotient.mk (infinityPencilIdeal r) (X i)

def finiteChartConic (s : R) : WeightedPencilRing s :=
  finiteChartVariable s 0 * finiteChartVariable s 2 - finiteChartVariable s 1 ^ 2

def finiteChartQuartic (s : R) : WeightedPencilRing s :=
  Ideal.Quotient.mk (weightedPencilIdeal s) pencilQuartic

def infinityChartConic (r : R) : InfinityPencilRing r :=
  infinityChartVariable r 0 * infinityChartVariable r 2 - infinityChartVariable r 1 ^ 2

def infinityChartQuartic (r : R) : InfinityPencilRing r :=
  Ideal.Quotient.mk (infinityPencilIdeal r) infinityQuartic

theorem finiteChart_conic_relation (s : R) :
    finiteChartConic s = algebraMap R (WeightedPencilRing s) s * finiteChartVariable s 3 := by
  have h : Ideal.Quotient.mk (weightedPencilIdeal s) (quadraticEquation s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply sub_eq_zero.mp
  simpa [quadraticEquation, finiteChartConic, finiteChartVariable] using h

theorem finiteChart_quartic_relation (s : R) :
    finiteChartVariable s 3 ^ 2 = finiteChartQuartic s := by
  have h : Ideal.Quotient.mk (weightedPencilIdeal s) (quarticEquation (R := R)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply sub_eq_zero.mp
  simpa [quarticEquation, finiteChartQuartic, finiteChartVariable] using h

theorem infinityChart_quartic_relation (r : R) :
    infinityChartQuartic r =
      algebraMap R (InfinityPencilRing r) (r^2) * infinityChartConic r ^ 2 := by
  have h : Ideal.Quotient.mk (infinityPencilIdeal r) (infinityEquation r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply sub_eq_zero.mp
  simpa [infinityEquation, infinityChartQuartic, infinityChartConic,
    infinityChartVariable, infinityConic] using h

/-- On the overlap, w is sent to r*q, with the ordinary variables unchanged. -/
def finiteToInfinityPolynomial (r : R) :
    MvPolynomial (Fin 4) R →ₐ[R] InfinityPencilRing r :=
  MvPolynomial.aeval ![infinityChartVariable r 0, infinityChartVariable r 1,
    infinityChartVariable r 2, algebraMap R (InfinityPencilRing r) r * infinityChartConic r]

theorem finiteToInfinityPolynomial_quartic (r : R) :
    finiteToInfinityPolynomial r pencilQuartic = infinityChartQuartic r := by
  simp [finiteToInfinityPolynomial, pencilQuartic, infinityChartQuartic,
    infinityQuartic, infinityChartVariable, chartQuotient_C]

theorem finiteToInfinityPolynomial_quadratic_zero (s r : R) (hsr : s*r=1) :
    finiteToInfinityPolynomial r (quadraticEquation s) = 0 := by
  have hu : algebraMap R (InfinityPencilRing r) s *
      algebraMap R (InfinityPencilRing r) r = 1 := by
    rw [← map_mul, hsr, map_one]
  simp only [quadraticEquation, map_sub, map_mul, map_pow,
    finiteToInfinityPolynomial, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  change infinityChartConic r -
    algebraMap R (InfinityPencilRing r) s *
      (algebraMap R (InfinityPencilRing r) r * infinityChartConic r) = 0
  rw [← mul_assoc, hu, one_mul, sub_self]

theorem finiteToInfinityPolynomial_quartic_zero (r : R) :
    finiteToInfinityPolynomial r (quarticEquation (R := R)) = 0 := by
  rw [quarticEquation, map_sub, map_pow, finiteToInfinityPolynomial_quartic]
  have hw : finiteToInfinityPolynomial r (X (3 : Fin 4)) =
      algebraMap R (InfinityPencilRing r) r * infinityChartConic r := by
    simp [finiteToInfinityPolynomial]
  rw [hw]
  change (algebraMap R (InfinityPencilRing r) r * infinityChartConic r)^2 -
    infinityChartQuartic r = 0
  rw [infinityChart_quartic_relation]
  simp only [mul_pow, map_pow, sub_self]

theorem finiteToInfinityPolynomial_kills_ideal (s r : R) (hsr : s*r=1)
    (z : MvPolynomial (Fin 4) R) (hz : z ∈ weightedPencilIdeal s) :
    finiteToInfinityPolynomial r z = 0 := by
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hz
  rw [← hab, map_add, map_mul, map_mul,
    finiteToInfinityPolynomial_quadratic_zero s r hsr,
    finiteToInfinityPolynomial_quartic_zero, mul_zero, mul_zero, add_zero]

def finiteToInfinity (s r : R) (hsr : s*r=1) :
    WeightedPencilRing s →ₐ[R] InfinityPencilRing r :=
  Ideal.Quotient.liftₐ (weightedPencilIdeal s) (finiteToInfinityPolynomial r)
    (finiteToInfinityPolynomial_kills_ideal s r hsr)

@[simp] theorem finiteToInfinity_mk (s r : R) (hsr : s*r=1)
    (z : MvPolynomial (Fin 4) R) :
    finiteToInfinity s r hsr (Ideal.Quotient.mk (weightedPencilIdeal s) z) =
      finiteToInfinityPolynomial r z := rfl

def infinityToFinitePolynomial (s : R) :
    MvPolynomial (Fin 3) R →ₐ[R] WeightedPencilRing s :=
  MvPolynomial.aeval (fun i => finiteChartVariable s (Fin.castSucc i))

theorem infinityToFinitePolynomial_conic (s : R) :
    infinityToFinitePolynomial s infinityConic = finiteChartConic s := by
  simp [infinityToFinitePolynomial, infinityConic, finiteChartConic]

theorem infinityToFinitePolynomial_quartic (s : R) :
    infinityToFinitePolynomial s infinityQuartic = finiteChartQuartic s := by
  simp [infinityToFinitePolynomial, infinityQuartic, finiteChartQuartic,
    pencilQuartic, finiteChartVariable, chartQuotient_C]

theorem infinityToFinitePolynomial_equation_zero (s r : R) (hsr : s*r=1) :
    infinityToFinitePolynomial s (infinityEquation r) = 0 := by
  have hu : algebraMap R (WeightedPencilRing s) r *
      algebraMap R (WeightedPencilRing s) s = 1 := by
    rw [← map_mul, mul_comm r s, hsr, map_one]
  have hC : infinityToFinitePolynomial s (C r) =
      algebraMap R (WeightedPencilRing s) r := by
    simp [infinityToFinitePolynomial]
  rw [infinityEquation, map_sub, map_mul]
  simp only [map_pow, hC]
  rw [infinityToFinitePolynomial_quartic, infinityToFinitePolynomial_conic,
    ← finiteChart_quartic_relation, finiteChart_conic_relation]
  simp only [map_pow, mul_pow]
  calc
    _ = (1 - (algebraMap R (WeightedPencilRing s) r *
        algebraMap R (WeightedPencilRing s) s)^2) * finiteChartVariable s 3 ^ 2 := by ring
    _ = 0 := by rw [hu]; ring

theorem infinityToFinitePolynomial_kills_ideal (s r : R) (hsr : s*r=1)
    (z : MvPolynomial (Fin 3) R) (hz : z ∈ infinityPencilIdeal r) :
    infinityToFinitePolynomial s z = 0 := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hz
  rw [← ha, map_mul, infinityToFinitePolynomial_equation_zero s r hsr, mul_zero]

def infinityToFinite (s r : R) (hsr : s*r=1) :
    InfinityPencilRing r →ₐ[R] WeightedPencilRing s :=
  Ideal.Quotient.liftₐ (infinityPencilIdeal r) (infinityToFinitePolynomial s)
    (infinityToFinitePolynomial_kills_ideal s r hsr)

@[simp] theorem infinityToFinite_mk (s r : R) (hsr : s*r=1)
    (z : MvPolynomial (Fin 3) R) :
    infinityToFinite s r hsr (Ideal.Quotient.mk (infinityPencilIdeal r) z) =
      infinityToFinitePolynomial s z := rfl

theorem infinityToFinite_finite_variable (s r : R) (hsr : s*r=1) (i : Fin 3) :
    infinityToFinite s r hsr (infinityChartVariable r i) =
      finiteChartVariable s (Fin.castSucc i) := by
  simp [infinityChartVariable, infinityToFinitePolynomial]

theorem finiteToInfinity_infinity_variable (s r : R) (hsr : s*r=1) (i : Fin 3) :
    finiteToInfinity s r hsr (finiteChartVariable s (Fin.castSucc i)) =
      infinityChartVariable r i := by
  fin_cases i <;> simp [finiteChartVariable, finiteToInfinityPolynomial]

theorem finiteToInfinity_w (s r : R) (hsr : s*r=1) :
    finiteToInfinity s r hsr (finiteChartVariable s 3) =
      algebraMap R (InfinityPencilRing r) r * infinityChartConic r := by
  simp [finiteChartVariable, finiteToInfinityPolynomial]

theorem infinityToFinite_conic (s r : R) (hsr : s*r=1) :
    infinityToFinite s r hsr (infinityChartConic r) = finiteChartConic s := by
  simp [infinityChartConic, finiteChartConic, infinityToFinite_finite_variable]

theorem finiteToInfinity_conic (s r : R) (hsr : s*r=1) :
    finiteToInfinity s r hsr (finiteChartConic s) = infinityChartConic r := by
  simp [finiteChartConic, infinityChartConic, finiteChartVariable, finiteToInfinityPolynomial]

theorem infinityToFinite_comp_finiteToInfinity (s r : R) (hsr : s*r=1) :
    (infinityToFinite s r hsr).comp (finiteToInfinity s r hsr) =
      AlgHom.id R (WeightedPencilRing s) := by
  have hu : algebraMap R (WeightedPencilRing s) r *
      algebraMap R (WeightedPencilRing s) s = 1 := by
    rw [← map_mul, mul_comm r s, hsr, map_one]
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  change infinityToFinite s r hsr (finiteToInfinity s r hsr (finiteChartVariable s i)) =
    finiteChartVariable s i
  fin_cases i
  · simp [finiteChartVariable, finiteToInfinityPolynomial, infinityChartVariable,
      infinityToFinitePolynomial]
  · simp [finiteChartVariable, finiteToInfinityPolynomial, infinityChartVariable,
      infinityToFinitePolynomial]
  · simp [finiteChartVariable, finiteToInfinityPolynomial, infinityChartVariable,
      infinityToFinitePolynomial]
  · change infinityToFinite s r hsr (finiteToInfinity s r hsr (finiteChartVariable s 3)) =
      finiteChartVariable s 3
    rw [finiteToInfinity_w, map_mul, AlgHom.commutes, infinityToFinite_conic,
      finiteChart_conic_relation, ← mul_assoc, hu, one_mul]

theorem finiteToInfinity_comp_infinityToFinite (s r : R) (hsr : s*r=1) :
    (finiteToInfinity s r hsr).comp (infinityToFinite s r hsr) =
      AlgHom.id R (InfinityPencilRing r) := by
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  change finiteToInfinity s r hsr (infinityToFinite s r hsr (infinityChartVariable r i)) =
    infinityChartVariable r i
  rw [infinityToFinite_finite_variable, finiteToInfinity_infinity_variable]

/-- An actual isomorphism of the two displayed quotient rings on s*r=1.
The substitution w=r*q and both inverse laws are proved from the ideals. -/
def weightedPencilOverlapEquiv (s r : R) (hsr : s*r=1) :
    WeightedPencilRing s ≃ₐ[R] InfinityPencilRing r :=
  AlgEquiv.ofAlgHom (finiteToInfinity s r hsr) (infinityToFinite s r hsr)
    (finiteToInfinity_comp_infinityToFinite s r hsr)
    (infinityToFinite_comp_finiteToInfinity s r hsr)

end

end ArithCoh.Parshin.PrymDoubleConic
