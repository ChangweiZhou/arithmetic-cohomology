module

public import RequestProject.Parshin.FermatTameNormalization.Arithmetic
public import RequestProject.Parshin.FermatTameNormalization.Normalization

/-! The multiplication table of the actual normalized powers is derived from
the Kummer equation and the floor carry. The target algebra may split. No ring
multiplication on an assigned candidate lattice is supplied as a hypothesis. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

/-- The residual uniformizer exponent in a product of normalized powers. -/
def normalizationCarry (n m i j : ℕ) : ℕ :=
  floorWeight n m (i + j) - floorWeight n m i - floorWeight n m j

theorem normalizationCarry_identity {n : ℕ} (hn : 0 < n) (m i j : ℕ) :
    floorWeight n m i + floorWeight n m j + normalizationCarry n m i j =
      floorWeight n m (i + j) := by
  obtain ⟨c, _, hc⟩ := floorWeight_carry hn m i j
  unfold normalizationCarry
  omega

/-- Every multiplication carry is zero or one. -/
theorem normalizationCarry_le_one {n : ℕ} (hn : 0 < n) (m i j : ℕ) :
    normalizationCarry n m i j ≤ 1 := by
  obtain ⟨c, hc, he⟩ := floorWeight_carry hn m i j
  unfold normalizationCarry
  omega

theorem normalizationCarry_eq_zero_or_one {n : ℕ} (hn : 0 < n) (m i j : ℕ) :
    normalizationCarry n m i j = 0 ∨ normalizationCarry n m i j = 1 := by
  have h := normalizationCarry_le_one hn m i j
  omega

/-- Euclidean division gives the exact exponent relation used by the table. -/
theorem normalizationCarry_exponents {n : ℕ} (hn : 0 < n) (m i j : ℕ) :
    floorWeight n m i + floorWeight n m j + normalizationCarry n m i j =
      ((i + j) / n) * m + floorWeight n m ((i + j) % n) := by
  rw [normalizationCarry_identity hn]
  have hdecomp : i + j = n * ((i + j) / n) + (i + j) % n := by
    exact (Nat.div_add_mod (i + j) n).symm
  unfold floorWeight
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul]
  have hmul : n * ((i + j) / n) * m = n * (((i + j) / n) * m) := by ring
  rw [hmul, Nat.mul_add_div hn]

/-- The Kummer reduction in a basis product uses at most one root equation. -/
theorem fiberProduct_carry_le_one {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    (i.val + j.val) / n ≤ 1 := by
  have hlt : i.val + j.val < 2 * n := by omega
  have hdiv : (i.val + j.val) / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr hlt
  omega

section NormalizedPowers

variable {F E : Type*} [Field F] [CommRing E] [Algebra F E]

/-- The actual fractionally scaled root power in the ambient algebra. -/
def normalizedPower (alpha : E) (pi : F) (n m i : ℕ) : E :=
  (pi ^ (floorWeight n m i))⁻¹ • alpha ^ i

/-- The root equation supplies the Euclidean reduction of an actual product. -/
theorem root_power_div_mod {n m : ℕ} (alpha : E) (a pi : F)
    (halpha : alpha ^ n = algebraMap F E (a * pi ^ m)) (k : ℕ) :
    alpha ^ k = (a ^ (k / n) * pi ^ ((k / n) * m)) • alpha ^ (k % n) := by
  have hdecomp : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv_lhs => rw [hdecomp]
  rw [pow_add, pow_mul, halpha, ← map_pow, mul_pow, ← pow_mul]
  rw [Nat.mul_comm m (k / n)]
  rw [Algebra.smul_def]

/-- The complete normalized-power multiplication table, valid in a split
commutative algebra and for every pair of natural exponents. -/
theorem normalizedPower_mul {n m : ℕ} (hn : 0 < n) (alpha : E) (a pi : F)
    (hpi : pi ≠ 0) (halpha : alpha ^ n = algebraMap F E (a * pi ^ m))
    (i j : ℕ) :
    normalizedPower alpha pi n m i * normalizedPower alpha pi n m j =
      algebraMap F E
        (a ^ ((i + j) / n) * pi ^ (normalizationCarry n m i j)) *
          normalizedPower alpha pi n m ((i + j) % n) := by
  have hexp := normalizationCarry_exponents hn m i j
  have hpowers :
      pi ^ (((i + j) / n) * m) * pi ^ (floorWeight n m ((i + j) % n)) =
        pi ^ (floorWeight n m i) * pi ^ (floorWeight n m j) *
          pi ^ (normalizationCarry n m i j) := by
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
  have hscalar :
      (pi ^ (floorWeight n m i))⁻¹ * (pi ^ (floorWeight n m j))⁻¹ *
          (a ^ ((i + j) / n) * pi ^ (((i + j) / n) * m)) =
        (a ^ ((i + j) / n) * pi ^ (normalizationCarry n m i j)) *
          (pi ^ (floorWeight n m ((i + j) % n)))⁻¹ := by
    field_simp [hpi]
    linear_combination a ^ ((i + j) / n) * hpowers
  unfold normalizedPower
  rw [smul_mul_smul_comm, ← pow_add, root_power_div_mod alpha a pi halpha,
    smul_smul, hscalar]
  simp only [Algebra.smul_def, map_mul, mul_assoc]

end NormalizedPowers

section BaseRingTable

variable {R F E : Type*} [CommRing R] [Field F] [Algebra R F]
  [CommRing E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- The coefficients of the actual normalized multiplication table lie in
the base ring: only a unit power and a uniformizer carry occur. -/
theorem normalizedPower_mul_base {n m : ℕ} (hn : 0 < n) (alpha : E) (a pi : R)
    (hpi : algebraMap R F pi ≠ 0)
    (halpha : alpha ^ n =
      algebraMap F E ((algebraMap R F a) * (algebraMap R F pi) ^ m))
    (i j : ℕ) :
    normalizedPower alpha (algebraMap R F pi) n m i *
        normalizedPower alpha (algebraMap R F pi) n m j =
      algebraMap R E (a ^ ((i + j) / n) * pi ^ (normalizationCarry n m i j)) *
        normalizedPower alpha (algebraMap R F pi) n m ((i + j) % n) := by
  rw [normalizedPower_mul hn alpha (algebraMap R F a) (algebraMap R F pi)
    hpi halpha]
  simp only [map_mul, map_pow, IsScalarTower.algebraMap_apply R F E]

end BaseRingTable

/-- The actual finite-basis index of a product, computed by Euclidean remainder. -/
def fiberProductIndex {n : ℕ} (hn : 0 < n) (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩

section ActualIntegralClosureTable

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- Multiplication in the actual constructed integral-closure basis. The
coefficient and its zero-or-one uniformizer exponent have been derived from
the ambient root equation, rather than assigned to a candidate lattice. -/
theorem tameNormalizationBasis_mul (n m : ℕ) (hn : 0 < n) (a pi : R)
    (ha : IsUnit a) (hpi : Irreducible pi) (ζ invn : R)
    (hζ : IsPrimitiveRoot ζ n) (hinv : invn * (n : R) = 1) (i j : Fin n) :
    tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv i *
        tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv j =
      algebraMap R (integralClosure R (TameKummerAlgebra (F := F) n m a pi))
        (a ^ ((i.val + j.val) / n) * pi ^ (normalizationCarry n m i.val j.val)) *
          tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv
            (fiberProductIndex hn i j) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, tameNormalizationBasis_apply]
  simpa only [normalizedPower, floorWeight, fiberProductIndex] using
    normalizedPower_mul_base hn
      (kummerRoot F n (algebraMap R F (a * pi ^ m))) a pi
      (uniformizer_image_ne_zero (F := F) pi hpi)
      (tameRoot_power (F := F) n m a pi) i.val j.val

/-- Both exponents in a finite-basis product are actual zero-or-one carries. -/
theorem tameNormalizationBasis_mul_carries {n : ℕ} (hn : 0 < n) (m : ℕ)
    (i j : Fin n) :
    (i.val + j.val) / n ≤ 1 ∧ normalizationCarry n m i.val j.val ≤ 1 :=
  ⟨fiberProduct_carry_le_one hn i j, normalizationCarry_le_one hn m i.val j.val⟩

end ActualIntegralClosureTable

end ArithCoh.Parshin.FermatTameNormalization
