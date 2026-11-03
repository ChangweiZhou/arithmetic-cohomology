import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.Tactic

/-!
# Zhang (1992), Theorem 2.2: hermitian line bundles on an arithmetic curve

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992), §2, Theorem 2.2: *a hermitian line bundle `L̄` on an arithmetic
curve `Spec O_K` is ample if and only if `deg L̄ > 0`.*

We work with actual hermitian line bundles on `Spec O_K`, in the concrete
model of the Faltings branch (`MetrizedFractionalLine`): a nonzero
fractional ideal `I` of `O_K` together with log-scales `s_v` at the
infinite places, so that a section `x ∈ I` has norm
`‖x‖_v = |x|_v · exp(s_v)` and
`deg L̄ = -log N(I) - ∑_v mult(v) s_v`. (For the principal lattice `x O_K`
with transported metric the generator has norm one at every place,
matching the Faltings normalization.)

Proved here:

* `deg_eq_of_section` — Zhang's formula
  `deg L̄ = log |O_K x ⊂ I|⁻¹… = log(N(x)/N(I)) - ∑ log ‖x‖_v`
  for a nonzero section, together with `N(I) ≤ |N(x)|`;
* `deg_pow` — `deg L̄^{⊗ n} = n deg L̄`;
* `deg_pos_of_strictlyEffective` — the "only if" part: if some power
  `L̄^{⊗ n}` (`n > 0`) has a strictly effective section then `deg L̄ > 0`;
* `exists_strictlyEffective_of_deg_pos` — the key step of the "if"
  part (Minkowski's convex body theorem): if `deg L̄ > 0` then all
  sufficiently large powers `L̄^{⊗ n}` have strictly effective sections.

The remaining step of the "if" part (strictly effective sections spanning
a full-rank sublattice and Lemma 1.6) is not formalized here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors NNReal ENNReal
open NumberField

-- Zhang's notions are added in the namespace of the Faltings structure so
-- that dot notation `L.pow n`, `L.IsStrictlyEffective x` is available.
namespace ArithCoh.Faltings.Calculus.MetrizedFractionalLine

variable {K : Type*} [Field K] [NumberField K]

/-- The hermitian norm `‖x‖_v = |x|_v · exp(s_v)` of a section `x`. -/
def sectionNorm (L : MetrizedFractionalLine K) (x : K) (v : InfinitePlace K) : ℝ :=
  v x * Real.exp (L.logScale v)

/-- Zhang, Definition 1.1 on an arithmetic curve: a nonzero section is
strictly effective if its norm is `< 1` at every infinite place. -/
def IsStrictlyEffective (L : MetrizedFractionalLine K) (x : K) : Prop :=
  x ∈ L.lattice ∧ x ≠ 0 ∧ ∀ v, L.sectionNorm x v < 1

/-- The tensor power `L̄^{⊗ n}`. -/
def pow (L : MetrizedFractionalLine K) (n : ℕ) : MetrizedFractionalLine K where
  lattice := L.lattice ^ n
  lattice_ne_zero := pow_ne_zero n L.lattice_ne_zero
  logScale v := n * L.logScale v

theorem absNorm_pos (L : MetrizedFractionalLine K) :
    (0 : ℚ) < FractionalIdeal.absNorm L.lattice :=
  lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm ((FractionalIdeal.absNorm_eq_zero_iff).not.mpr L.lattice_ne_zero))

/-- `deg L̄^{⊗ n} = n deg L̄`. -/
theorem deg_pow (L : MetrizedFractionalLine K) (n : ℕ) :
    (L.pow n).arakelovDegree = n * L.arakelovDegree := by
  unfold arakelovDegree pow
  dsimp only
  rw [map_pow]
  push_cast
  rw [Real.log_pow]
  have h : ∑ v : InfinitePlace K, (v.mult : ℝ) * ((n : ℝ) * L.logScale v) =
      n * ∑ v : InfinitePlace K, (v.mult : ℝ) * L.logScale v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h]
  ring

/-- A nonzero element of a fractional ideal has norm at least that ideal. -/
theorem absNorm_le_of_mem (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) {x : K}
    (hx : x ∈ I) (hx0 : x ≠ 0) :
    FractionalIdeal.absNorm I ≤ |(Algebra.norm ℚ x : ℚ)| := by
  rw [← FractionalIdeal.absNorm_span_singleton (𝓞 K) x]
  set J := I⁻¹ * FractionalIdeal.spanSingleton (𝓞 K)⁰ x with hJ
  have hJle : J ≤ 1 := by
    rw [hJ]
    calc I⁻¹ * FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≤ I⁻¹ * I := by
          gcongr
          exact (FractionalIdeal.spanSingleton_le_iff_mem).mpr hx
      _ = 1 := inv_mul_cancel₀ hI
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ x = I * J := by
    rw [hJ, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJle
  have hJ0 : J ≠ 0 := by
    rw [hJ]
    exact mul_ne_zero (inv_ne_zero hI) (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0)
  have hJ₀bot : J₀ ≠ ⊥ := by
    rintro rfl
    apply hJ0
    rw [← hJ₀]
    simp
  have hnormJ : (1 : ℚ) ≤ FractionalIdeal.absNorm J := by
    rw [← hJ₀, FractionalIdeal.coeIdeal_absNorm]
    have : Ideal.absNorm J₀ ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hJ₀bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [hspan, map_mul]
  have := FractionalIdeal.absNorm_nonneg I
  nlinarith

/-- **Zhang, §1, degree on an arithmetic curve** in terms of a section:
`deg L̄ = log |N(x)| - log N(I) - ∑_v mult(v) log ‖x‖_v`. -/
theorem deg_eq_of_section (L : MetrizedFractionalLine K) {x : K} (hx0 : x ≠ 0) :
    L.arakelovDegree =
      Real.log (|(Algebra.norm ℚ x : ℚ)| : ℝ) -
        Real.log ((FractionalIdeal.absNorm L.lattice : ℚ) : ℝ) -
        ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (L.sectionNorm x v) := by
  have hv : ∀ v : InfinitePlace K, v x ≠ 0 :=
    fun v => (InfinitePlace.pos_iff.mpr hx0).ne'
  have hlog : ∀ v : InfinitePlace K,
      Real.log (L.sectionNorm x v) = Real.log (v x) + L.logScale v := by
    intro v
    rw [sectionNorm, Real.log_mul (hv v) (Real.exp_pos _).ne', Real.log_exp]
  simp only [hlog, mul_add, Finset.sum_add_distrib]
  rw [infinitePlaceLogNorm_sum x hx0, arakelovDegree]
  ring

/-- **Zhang, Theorem 2.2, "only if"** (for one power): a hermitian line
bundle with a strictly effective section has positive degree. -/
theorem deg_pos_of_isStrictlyEffective (L : MetrizedFractionalLine K) {x : K}
    (hx : L.IsStrictlyEffective x) : 0 < L.arakelovDegree := by
  obtain ⟨hxI, hx0, hlt⟩ := hx
  rw [deg_eq_of_section L hx0]
  have hle := absNorm_le_of_mem L.lattice L.lattice_ne_zero hxI hx0
  have hpos := L.absNorm_pos
  have h1 : Real.log ((FractionalIdeal.absNorm L.lattice : ℚ) : ℝ) ≤
      Real.log (|(Algebra.norm ℚ x : ℚ)| : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast hpos)
    exact_mod_cast hle
  have h2 : ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (L.sectionNorm x v) < 0 := by
    apply Finset.sum_neg
    · intro v _
      have hpos' : 0 < L.sectionNorm x v :=
        mul_pos (InfinitePlace.pos_iff.mpr hx0) (Real.exp_pos _)
      exact mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (Real.log_neg hpos' (hlt v))
    · exact Finset.univ_nonempty
  linarith

/-- **Zhang, Theorem 2.2, "only if".** If `L̄^{⊗ n}` has a strictly
effective section for some `n > 0`, then `deg L̄ > 0`. -/
theorem deg_pos_of_pow_isStrictlyEffective (L : MetrizedFractionalLine K) {n : ℕ}
    (hn : 0 < n) {x : K} (hx : (L.pow n).IsStrictlyEffective x) :
    0 < L.arakelovDegree := by
  have := deg_pos_of_isStrictlyEffective (L.pow n) hx
  rw [deg_pow] at this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  exact pos_of_mul_pos_right this hnR.le

open MeasureTheory NumberField.mixedEmbedding in
/-- The Minkowski bound of a fractional ideal is its norm times the
Minkowski bound of `O_K`. -/
theorem minkowskiBound_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    minkowskiBound K I =
      ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis K 1]
  simp [mul_assoc]

open MeasureTheory NumberField.mixedEmbedding in
/-- **Zhang, Theorem 2.2, "if" (Minkowski step).** If `deg L̄ > 0`, then
for all sufficiently large `n` the power `L̄^{⊗ n}` has a strictly
effective section. -/
theorem exists_isStrictlyEffective_of_deg_pos (L : MetrizedFractionalLine K)
    (hdeg : 0 < L.arakelovDegree) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x : K, (L.pow n).IsStrictlyEffective x := by
  classical
  set M₁ := minkowskiBound K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) with hM₁
  have hM₁top : M₁ ≠ ⊤ := (minkowskiBound_lt_top K 1).ne
  set φ : ℝ≥0 := convexBodyLTFactor K with hφ
  have hφpos : (0 : ℝ) < φ := by
    have := one_le_convexBodyLTFactor K
    exact lt_of_lt_of_le one_pos (by exact_mod_cast this)
  set m₁ := M₁.toReal with hm₁
  have hm₁0 : 0 ≤ m₁ := ENNReal.toReal_nonneg
  set d := L.arakelovDegree with hd
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (m₁ / φ + 1) / d)
  refine ⟨N, fun n hn => ?_⟩
  set S := ∑ v : InfinitePlace K, (v.mult : ℝ) * L.logScale v with hS
  set A : ℝ := ((FractionalIdeal.absNorm L.lattice : ℚ) : ℝ) with hA
  have hApos : 0 < A := by rw [hA]; exact_mod_cast L.absNorm_pos
  have hdeg' : d = -Real.log A - S := rfl
  -- `m₁ / φ < exp(n d)`
  have hexp : m₁ / φ < Real.exp (n * d) := by
    have h1 : Real.log (m₁ / φ + 1) < n * d := by
      have := (div_lt_iff₀ hdeg).mp hN
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    linarith
  -- apply Minkowski's theorem to `I^n` and the box `|x|_v < exp(-n s_v)`
  set I' : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 (L.pow n).lattice (L.pow n).lattice_ne_zero
  set f : InfinitePlace K → ℝ≥0 := fun v => ⟨Real.exp (-(n * L.logScale v)), (Real.exp_pos _).le⟩
  have hvol : minkowskiBound K I' < volume (convexBodyLT K f) := by
    rw [minkowskiBound_eq, convexBodyLT_volume]
    have hnorm : (FractionalIdeal.absNorm (I' : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = A ^ n := by
      simp [I', pow, hA, map_pow]
    have hprod : ((∏ w, (f w) ^ (InfinitePlace.mult w) : ℝ≥0) : ℝ) =
        Real.exp (-(n * S)) := by
      push_cast
      simp only [f, NNReal.coe_mk, ← Real.exp_nat_mul, ← Real.exp_sum]
      congr 1
      rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hnorm, ← hM₁, ← ENNReal.ofReal_toReal hM₁top, ← hm₁,
      ← ENNReal.ofReal_mul (by positivity)]
    have : ((convexBodyLTFactor K : ℝ≥0∞) *
        ((∏ w, (f w) ^ (InfinitePlace.mult w) : ℝ≥0) : ℝ≥0∞)) =
        ENNReal.ofReal (φ * Real.exp (-(n * S))) := by
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, hprod]
    rw [this, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    -- `A^n m₁ < φ exp(-n S)` ⟸ `m₁/φ < exp(n d) = exp(-n S) / A^n`
    have hAn : 0 < A ^ n := pow_pos hApos n
    have hkey : Real.exp (n * d) = Real.exp (-(n * S)) / A ^ n := by
      rw [hdeg', eq_div_iff hAn.ne', ← Real.exp_log hAn, ← Real.exp_add, Real.log_pow]
      congr 1; ring
    rw [hkey, div_lt_div_iff₀ hφpos hAn] at hexp
    linarith
  obtain ⟨x, hxI, hx0, hxlt⟩ := exists_ne_zero_mem_ideal_lt K I' hvol
  refine ⟨x, hxI, hx0, fun v => ?_⟩
  have := hxlt v
  simp only [f, NNReal.coe_mk] at this
  rw [sectionNorm]
  calc v x * Real.exp ((L.pow n).logScale v)
      < Real.exp (-(n * L.logScale v)) * Real.exp ((L.pow n).logScale v) :=
        mul_lt_mul_of_pos_right this (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp [pow]

end ArithCoh.Faltings.Calculus.MetrizedFractionalLine
