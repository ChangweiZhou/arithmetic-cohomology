module
public import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
public import RequestProject.Parshin.FermatTameNormalization.Arithmetic
public import RequestProject.Parshin.FermatTameNormalization.TraceMatrix
public import RequestProject.Parshin.FermatTameNormalization.Lattice
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Actual trace of the complete tame Kummer fibre algebra

The trace in this file is `Algebra.trace` on the actual rank-`n` quotient
algebra. No domain or irreducibility assumption on that algebra is used.
Its actual cyclic rotation forces vanishing of the nontrivial characters.
The resulting trace matrix, together with the computed floor sum, determines
the discriminant of the normalized power family.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace ArithCoh.Parshin.FermatTameNormalization

section KummerTrace

variable {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (c ζ : F)
  (hζ : IsPrimitiveRoot ζ n)

include hn ζ hζ in
/-- Character vanishing for the actual algebra trace, obtained from the
actual quotient rotation automorphism. -/
theorem kummer_trace_pow_of_not_dvd (k : ℕ) (hk : ¬ n ∣ k) :
    Algebra.trace F (KummerAlgebra F n c) (kummerRoot F n c ^ k) = 0 := by
  have h := Algebra.trace_eq_of_algEquiv
    (kummerRotation F n c hn ζ hζ.pow_eq_one) (kummerRoot F n c ^ k)
  rw [map_pow, kummerRotation_root, mul_pow, ← map_pow, ← Algebra.smul_def, map_smul] at h
  simp only [smul_eq_mul] at h
  have hne : ζ ^ k - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro he
    exact hk ((hζ.pow_eq_one_iff_dvd k).mp he))
  have hz : (ζ ^ k - 1) *
      Algebra.trace F (KummerAlgebra F n c) (kummerRoot F n c ^ k) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left hne

include hn in
/-- The multiples of `n` are scalar elements; their actual trace is rank
times that scalar. This proof uses the constructed rank-`n` quotient basis. -/
theorem kummer_trace_pow_of_dvd (k : ℕ) (hk : n ∣ k) :
    Algebra.trace F (KummerAlgebra F n c) (kummerRoot F n c ^ k) =
      (n : F) * c ^ (k / n) := by
  obtain ⟨l, rfl⟩ := hk
  rw [pow_mul, kummerRoot_pow, ← map_pow,
    Algebra.trace_algebraMap_of_basis (kummerBasis F n c hn)]
  simp [Fintype.card_fin, nsmul_eq_mul, Nat.mul_div_right _ hn]

include hn ζ hζ in
/-- Complete actual Kummer power trace, valid for split fibres as well as fields. -/
theorem kummer_trace_pow (k : ℕ) :
    Algebra.trace F (KummerAlgebra F n c) (kummerRoot F n c ^ k) =
      if n ∣ k then (n : F) * c ^ (k / n) else 0 := by
  by_cases hk : n ∣ k
  · rw [if_pos hk]
    exact kummer_trace_pow_of_dvd hn c k hk
  · rw [if_neg hk]
    exact kummer_trace_pow_of_not_dvd hn c ζ hζ k hk

include ζ hζ in
/-- The actual power trace matrix is supported on the trace-partner permutation. -/
theorem kummer_power_traceMatrix :
    Algebra.traceMatrix F (fun i : Fin n => kummerRoot F n c ^ i.val) =
      (Matrix.diagonal (fun i : Fin n => if i.val = 0 then (n : F) else (n : F) * c)).submatrix
        id (tracePartnerEquiv hn) := by
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add,
    Matrix.submatrix_apply, id_eq, tracePartnerEquiv_apply, Matrix.diagonal_apply]
  by_cases hpair : i = tracePartner hn j
  · rw [if_pos hpair]
    rcases (tracePartner_eq_iff hn i j).mp hpair with hzero | hsum
    · have hi : i.val = 0 := by omega
      rw [hzero]
      simp only [pow_zero, hi, ite_true]
      simpa using kummer_trace_pow_of_dvd hn c 0 (dvd_zero n)
    · have hi : i.val ≠ 0 := by omega
      rw [hsum, kummerRoot_pow, if_neg hi,
        Algebra.trace_algebraMap_of_basis (kummerBasis F n c hn)]
      simp [Fintype.card_fin, nsmul_eq_mul]
  · rw [if_neg hpair]
    apply kummer_trace_pow_of_not_dvd hn c ζ hζ
    intro hd
    apply hpair
    exact (tracePartner_eq_iff hn i j).mpr ((dvd_fin_add_iff hn i j).mp hd)

include ζ hζ in
/-- Actual discriminant of the full power family, computed from the trace matrix. -/
theorem kummer_power_discr :
    Algebra.discr F (fun i : Fin n => kummerRoot F n c ^ i.val) =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : F) *
        (n : F) ^ n * c ^ (n - 1) := by
  rw [Algebra.discr_def, kummer_power_traceMatrix hn c ζ hζ,
    det_partner_diagonal hn, prod_kummer_diagonal hn]
  ring

end KummerTrace

section NormalizedFamily

variable {F E : Type*} [Field F] [CommRing E] [Algebra F E] {n : ℕ}

/-- The normalization family obtained from the actual power elements by
the computed floor weights. -/
def normalizedPowerFamily (α : E) (π : F) (m : ℕ) (i : Fin n) : E :=
  (π ^ floorWeight n m i.val)⁻¹ • α ^ i.val

/-- The trace product after scalar normalization, with the actual trace
still present on the right. -/
theorem normalizedPower_trace_entry (α : E) (π : F) (m : ℕ) (i j : Fin n) :
    Algebra.trace F E (normalizedPowerFamily α π m i * normalizedPowerFamily α π m j) =
      ((π ^ floorWeight n m i.val)⁻¹ * (π ^ floorWeight n m j.val)⁻¹) *
        Algebra.trace F E (α ^ (i.val + j.val)) := by
  simp [normalizedPowerFamily, smul_smul, map_smul, smul_eq_mul, ← pow_add, mul_comm]

theorem traceMatrix_scale_family (b : Fin n → E) (d : Fin n → F) :
    Algebra.traceMatrix F (fun i => d i • b i) =
      Matrix.diagonal d * Algebra.traceMatrix F b * Matrix.diagonal d := by
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hmul : (d i • b i) * (d j • b j) = (d i * d j) • (b i * b j) := by
    simp [Algebra.smul_def, mul_mul_mul_comm]
  rw [hmul, map_smul]
  simp only [smul_eq_mul]
  ring

theorem discr_scale_family (b : Fin n → E) (d : Fin n → F) :
    Algebra.discr F (fun i => d i • b i) =
      (∏ i, d i) ^ 2 * Algebra.discr F b := by
  rw [Algebra.discr_def, traceMatrix_scale_family, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, Algebra.discr_def]
  ring

theorem sum_fin_floorWeight (n m : ℕ) :
    (∑ i : Fin n, floorWeight n m i.val) = normalizationIndex n m := by
  rw [← @Finset.sum_range ℕ _ n (floorWeight n m)]
  rfl

theorem prod_normalizingScalars (π : F) (n m : ℕ) :
    (∏ i : Fin n, (π ^ floorWeight n m i.val)⁻¹) = (π ^ normalizationIndex n m)⁻¹ := by
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_floorWeight]

/-- Discriminant transformation for the computed normalized family. -/
theorem normalizedPower_discr (α : E) (π : F) (m : ℕ) :
    Algebra.discr F (normalizedPowerFamily (n := n) α π m) =
      ((π ^ normalizationIndex n m)⁻¹) ^ 2 *
        Algebra.discr F (fun i : Fin n => α ^ i.val) := by
  change Algebra.discr F (fun i : Fin n => (π ^ floorWeight n m i.val)⁻¹ • α ^ i.val) = _
  rw [discr_scale_family, prod_normalizingScalars]

end NormalizedFamily

/-- Integral diagonal representatives of the actual normalized trace entries. -/
def normalizedTraceDiagonal {R : Type*} [CommRing R] (n m : ℕ) (a π : R)
    (i : Fin n) : R :=
  if i.val = 0 then (n : R) else
    (n : R) * a * π ^ (if n ∣ i.val * m then 0 else 1)

section NormalizedKummer

variable {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (a π ζ : F)
  (hπ : π ≠ 0) (hζ : IsPrimitiveRoot ζ n) (m : ℕ)

include ζ hπ hζ

/-- The actual normalized trace matrix has `n` at zero and unit-or-uniformizer
entries on its remaining trace anti-diagonal. Its exponent is computed from
the floor-complement identity. -/
theorem kummer_normalized_traceMatrix :
    Algebra.traceMatrix F
        (normalizedPowerFamily (n := n) (kummerRoot F n (a * π ^ m)) π m) =
      (Matrix.diagonal (normalizedTraceDiagonal n m a π)).submatrix
        id (tracePartnerEquiv hn) := by
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, normalizedPower_trace_entry]
  simp only [Matrix.submatrix_apply, id_eq, tracePartnerEquiv_apply, Matrix.diagonal_apply]
  by_cases hpair : i = tracePartner hn j
  · rw [if_pos hpair]
    rcases (tracePartner_eq_iff hn i j).mp hpair with hzero | hsum
    · have hi : i.val = 0 := by omega
      have hj : j.val = 0 := by omega
      rw [hzero, kummer_trace_pow_of_dvd hn (a * π ^ m) 0 (dvd_zero n)]
      simp [normalizedTraceDiagonal, floorWeight, hi, hj]
    · have hi : i.val ≠ 0 := by omega
      have hj : j.val = n - i.val := by omega
      rw [hsum, kummer_trace_pow_of_dvd hn (a * π ^ m) n (dvd_refl n)]
      simp only [Nat.div_self hn, pow_one, normalizedTraceDiagonal, if_neg hi]
      have hf := floor_pair hn m i.val (by omega : i.val ≤ n)
      have he : m = floorWeight n m i.val + floorWeight n m j.val +
          (if n ∣ i.val * m then 0 else 1) := by
        rw [hj]
        split_ifs with hd
        · simp only [hd, if_true] at hf
          omega
        · simp only [hd, if_false] at hf
          omega
      have hp : π ^ m = π ^ floorWeight n m i.val * π ^ floorWeight n m j.val *
          π ^ (if n ∣ i.val * m then 0 else 1) := by
        calc
          π ^ m = π ^ (floorWeight n m i.val + floorWeight n m j.val +
              (if n ∣ i.val * m then 0 else 1)) := congrArg (fun r : ℕ => π ^ r) he
          _ = _ := by rw [pow_add, pow_add]
      rw [hp]
      field_simp [pow_ne_zero _ hπ]
  · rw [if_neg hpair]
    have hd : ¬ n ∣ i.val + j.val := by
      intro hd
      apply hpair
      exact (tracePartner_eq_iff hn i j).mpr ((dvd_fin_add_iff hn i j).mp hd)
    rw [kummer_trace_pow_of_not_dvd hn (a * π ^ m) ζ hζ _ hd, mul_zero]

/-- The discriminant exponent is derived by combining the actual power trace
matrix with the computed normalizing scalars and floor-sum identity. -/
theorem kummer_normalized_discr :
    Algebra.discr F
        (normalizedPowerFamily (n := n) (kummerRoot F n (a * π ^ m)) π m) =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : F) *
        (n : F) ^ n * a ^ (n - 1) * π ^ (n - Nat.gcd n m) := by
  rw [normalizedPower_discr, kummer_power_discr hn (a * π ^ m) ζ hζ, mul_pow]
  have ht := twice_normalizationIndex hn m
  have hg : Nat.gcd n m ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)
  have he : 2 * normalizationIndex n m + (n - Nat.gcd n m) = (n - 1) * m := by omega
  have hp : (π ^ m) ^ (n - 1) =
      (π ^ normalizationIndex n m) ^ 2 * π ^ (n - Nat.gcd n m) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    simpa [Nat.mul_comm] using he.symm
  rw [hp]
  field_simp [pow_ne_zero _ hπ]

/-- The same calculation on the actual fractionally rescaled vector-space
basis constructed by the lattice module. -/
theorem kummer_normalizingBasis_discr :
    Algebra.discr F
        (normalizingBasis (kummerBasis F n (a * π ^ m) hn) π hπ
          (fun i : Fin n => floorWeight n m i.val)) =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : F) *
        (n : F) ^ n * a ^ (n - 1) * π ^ (n - Nat.gcd n m) := by
  have hb :
      (normalizingBasis (kummerBasis F n (a * π ^ m) hn) π hπ
          (fun i : Fin n => floorWeight n m i.val) : Fin n → KummerAlgebra F n (a * π ^ m)) =
        normalizedPowerFamily (n := n) (kummerRoot F n (a * π ^ m)) π m := by
    funext i
    simp only [normalizingBasis_apply, kummerBasis_apply, normalizedPowerFamily]
  rw [hb]
  exact kummer_normalized_discr hn a π ζ hπ hζ m

end NormalizedKummer

/-- An R-matrix whose entries are proved below to represent the actual
F-trace pairing, rather than supplied as a desired trace formula. -/
def integralKummerTraceMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (m : ℕ) (a π : R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.diagonal (normalizedTraceDiagonal n m a π)).submatrix id (tracePartnerEquiv hn)

/-- The trace-partner row permutation puts the integral representatives
of the actual trace matrix into diagonal form. -/
theorem integralKummerTraceMatrix_permute {R : Type*} [CommRing R] {n : ℕ}
    (hn : 0 < n) (m : ℕ) (a π : R) :
    (integralKummerTraceMatrix hn m a π).submatrix id (tracePartnerEquiv hn) =
      Matrix.diagonal (normalizedTraceDiagonal n m a π) := by
  ext i j
  simp only [integralKummerTraceMatrix, Matrix.submatrix_apply, id_eq,
    tracePartnerEquiv_apply]
  rw [tracePartner_involutive hn j]

/-- Unit scalings isolate the zero-or-one powers of the uniformizer in
the diagonalized trace matrix. The zero-index coefficient is included. -/
theorem normalizedTraceDiagonal_unitFactors {R : Type*} [CommRing R]
    (n m : ℕ) (a π : R) (hnunit : IsUnit (n : R)) (haunit : IsUnit a) :
    ∃ u : Fin n → Rˣ, ∀ i : Fin n,
      normalizedTraceDiagonal n m a π i =
        (u i : R) * π ^ (if n ∣ i.val * m then 0 else 1) := by
  let u : Fin n → Rˣ := fun i => if i.val = 0 then hnunit.unit else (hnunit.mul haunit).unit
  refine ⟨u, ?_⟩
  intro i
  by_cases hi : i.val = 0
  · simp [normalizedTraceDiagonal, u, hi]
  · simp [normalizedTraceDiagonal, u, hi]

section IntegralTraceMatrix

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  {n : ℕ} (hn : 0 < n) (m : ℕ) (a π : R) (ζ : F)
  (hinj : Function.Injective (algebraMap R F))
  (hπ : π ≠ 0) (hζ : IsPrimitiveRoot ζ n)

include ζ hinj hπ hζ

omit [IsDomain R] in
/-- Entrywise transport identifies the integral matrix with the actual trace
matrix of the normalized family in the complete Kummer fibre algebra. -/
theorem map_integralKummerTraceMatrix :
    (integralKummerTraceMatrix hn m a π).map (algebraMap R F) =
      Algebra.traceMatrix F
        (normalizedPowerFamily (n := n)
          (kummerRoot F n (algebraMap R F (a * π ^ m))) (algebraMap R F π) m) := by
  have hπF : algebraMap R F π ≠ 0 := by
    intro h
    exact hπ (hinj (by simpa only [map_zero] using h))
  rw [map_mul, map_pow,
    kummer_normalized_traceMatrix hn (algebraMap R F a) (algebraMap R F π) ζ hπF hζ m]
  ext i j
  simp only [integralKummerTraceMatrix, Matrix.map_apply, Matrix.submatrix_apply,
    id_eq, tracePartnerEquiv_apply, Matrix.diagonal_apply, normalizedTraceDiagonal]
  split_ifs <;> simp_all

omit [IsDomain R] in
/-- The determinant in R is computed from its identified actual trace after
the injective scalar map, including the exact exponent `n-gcd(n,m)`. -/
theorem det_integralKummerTraceMatrix :
    (integralKummerTraceMatrix hn m a π).det =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R) *
        (n : R) ^ n * a ^ (n - 1) * π ^ (n - Nat.gcd n m) := by
  apply hinj
  rw [RingHom.map_det]
  change ((integralKummerTraceMatrix hn m a π).map (algebraMap R F)).det = _
  rw [map_integralKummerTraceMatrix hn m a π ζ hinj hπ hζ]
  change Algebra.discr F
    (normalizedPowerFamily (n := n)
      (kummerRoot F n (algebraMap R F (a * π ^ m))) (algebraMap R F π) m) = _
  have hπF : algebraMap R F π ≠ 0 := by
    intro h
    exact hπ (hinj (by simpa only [map_zero] using h))
  rw [map_mul, map_pow,
    kummer_normalized_discr hn (algebraMap R F a) (algebraMap R F π) ζ hπF hζ m]
  simp only [map_mul, map_pow, map_natCast, map_intCast]

end IntegralTraceMatrix

section TraceValuation

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] {n : ℕ}

/-- The actual normalized trace discriminant valuation. Tameness and the unit
Kummer parameter supply the unit coefficient; the exponent was computed above. -/
theorem addVal_integralKummerTraceMatrix (hn : 0 < n) (m : ℕ) (a π : R) (ζ : F)
    (hinj : Function.Injective (algebraMap R F)) (hπ : Irreducible π)
    (hζ : IsPrimitiveRoot ζ n) (hnunit : IsUnit (n : R)) (haunit : IsUnit a) :
    IsDiscreteValuationRing.addVal R (integralKummerTraceMatrix hn m a π).det =
      ((n - Nat.gcd n m : ℕ) : ℕ∞) := by
  have hsign : IsUnit (((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R)) :=
    (Equiv.Perm.sign (tracePartnerEquiv hn)).isUnit.map (Int.castRingHom R)
  have hu : IsUnit
      (((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R) *
        (n : R) ^ n * a ^ (n - 1)) := (hsign.mul (hnunit.pow n)).mul (haunit.pow (n - 1))
  rw [det_integralKummerTraceMatrix hn m a π ζ hinj hπ.ne_zero hζ,
    IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu,
    hπ.addVal_pow, zero_add]

end TraceValuation

end ArithCoh.Parshin.FermatTameNormalization
