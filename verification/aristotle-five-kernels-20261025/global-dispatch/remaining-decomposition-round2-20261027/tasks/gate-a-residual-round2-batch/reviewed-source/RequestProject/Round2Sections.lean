module

public import Mathlib

/-!
# Gate A residual round 2, Part 2: simultaneous marked section normalization (checked kernels)

Kernel namespace `GateAKernels.Round2.Sections`.

## A. The literal fields `J_N`
Inside one field `Ω` (the algebraic closure) with base field `k` and intermediate fields
`Kf N` (standing for `K_(2N)`), monotone for divisibility,
`J N = k( Kf N, all y ≠ 0 with y^N ∈ Kf N )`.
* `J_mono` : `M ∣ N → J M ≤ J N`;  `rootsOfUnity_mem_J` : `μ_N ⊆ J N`;
  `Kf_le_J`, `root_mem_J`.
* `J_finiteDimensional` : if `Kf N` is finite over `k`, `Ω` is algebraically closed, `0 < N`, and
  `(Kf N)ˣ` has a finite set of representatives modulo `N`-th powers, then `J N` is finite over `k`.
  (The finiteness of `K^*/K^{*N}` for a finite extension of `ℚ_p` is the standard local-field
  input — valuation `ℤ/N` times units mod `N`-th powers; it is **not** formalized here; see report.)
* `isUnit_isIntegral_root` : an `N`-th root of a base **unit** is integral, invertible, and its
  inverse is integral (integrality of the root *and* of the inverse).

## B. Toric frames and the fixed power maps
* `frameMap` : the exponent map of `x_M ↦ x_N^(N/M)`, `y_M ↦ y_N^(N/M)` on toric monomials;
  `frameMap_comp` : its exact composition `frameMap (M/K) ∘ frameMap (N/M) = frameMap (N/K)`.
* `mult_power` / `mult_pullback` : `N · (i² v/(2N)) = i² v/2` and `(N/M)·(i² v/(2N)) = i² v/(2M)`.

## C. Normalization, discrepancy in `μ_M`, torsors, transitions, inverse limit
Abstract function fields `F N ⊇ Ω` and pullback algebra maps `π : F M →ₐ[Ω] F N` (`M ∣ N`) with the
composition law; `τ N ∈ F N`; base-unit comparison `π (τ 1) = c_N · τ_N^N` (hypothesis
`BaseComparison`, the output of the divisor/connectedness argument in the report).
* `discrepancy_pow_eq_one` : for normalized `σ_N, σ_M`, `(π σ_M / σ_N^(N/M))^M = 1`.
* `discrepancy_const` : that discrepancy is a constant `M`-th root of unity of `Ω`.
* `normalized_torsor` : normalized choices at level `N` form a `μ_N`-torsor.
* `transition_exists_unique` : downward transition maps; `transition_surjective` : surjective
  (uses `μ_N → μ_M`, `ξ ↦ ξ^(N/M)` onto).
* `compatible_factorial_family` : a compatible normalized family along the cofinal chain `k!`.
## D. The obstruction `-1` over `ℤ_3`
* `neg_one_not_square_Q3` : `-1` is not a square in `ℚ_3` (equal degrees ≠ root marking).
* `four_not_cube_Q3` : neither `4` nor `-4` is a cube in `ℚ_3` (an obstruction that the permitted
  sign of `τ_1` cannot absorb, `N = 3`).
-/

@[expose] public section

namespace GateAKernels.Round2.Sections

/-! ## A. Literal fields -/

section Literal

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The generators of `J_N`: `y ≠ 0` with `y^N ∈ Kf N`. -/
def rootGens (Kf : ℕ → IntermediateField k Ω) (N : ℕ) : Set Ω :=
  {y | y ≠ 0 ∧ y ^ N ∈ Kf N}

/-- `J_N = Kf N (all N-th roots of all elements of (Kf N)^*)`. -/
def J (Kf : ℕ → IntermediateField k Ω) (N : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k ((Kf N : Set Ω) ∪ rootGens Kf N)

variable (Kf : ℕ → IntermediateField k Ω)

theorem Kf_le_J (N : ℕ) : Kf N ≤ J Kf N := fun _ hx =>
  IntermediateField.subset_adjoin k _ (Or.inl hx)

theorem root_mem_J {N : ℕ} {y : Ω} (hy0 : y ≠ 0) (hy : y ^ N ∈ Kf N) : y ∈ J Kf N :=
  IntermediateField.subset_adjoin k _ (Or.inr ⟨hy0, hy⟩)

/-- `μ_N ⊆ J_N`. -/
theorem rootsOfUnity_mem_J {N : ℕ} {ζ : Ω} (hζ : ζ ^ N = 1) (hζ0 : ζ ≠ 0) : ζ ∈ J Kf N :=
  root_mem_J Kf hζ0 (by rw [hζ]; exact one_mem _)

/-- `J_M ⊆ J_N` for `M ∣ N`, given `K_(2M) ⊆ K_(2N)`. -/
theorem J_mono (hK : ∀ M N, M ∣ N → Kf M ≤ Kf N) {M N : ℕ} (hMN : M ∣ N) :
    J Kf M ≤ J Kf N := by
  rw [J, IntermediateField.adjoin_le_iff]
  rintro y (hy | ⟨hy0, hy⟩)
  · exact Kf_le_J Kf N (hK M N hMN hy)
  · obtain ⟨d, rfl⟩ := hMN
    refine root_mem_J Kf hy0 ?_
    rw [pow_mul]
    exact pow_mem (hK M (M * d) (dvd_mul_right M d) hy) d

/-- **Finiteness of `J_N`.**  Hypotheses: `Kf N` finite over `k`, `Ω` algebraically closed,
`0 < N`, and a finite set `S` of representatives of `(Kf N)^*` modulo `N`-th powers. -/
theorem J_finiteDimensional [IsAlgClosed Ω] (N : ℕ) (hN : 0 < N)
    [FiniteDimensional k (Kf N)] (S : Finset (Kf N))
    (hS : ∀ a : Kf N, a ≠ 0 → ∃ s ∈ S, ∃ b : Kf N, b ≠ 0 ∧ a = s * b ^ N) :
    FiniteDimensional k (J Kf N) := by
  classical
  -- one chosen root of every representative
  have hroot : ∀ s : Kf N, ∃ r : Ω, r ^ N = (s : Ω) := fun s =>
    IsAlgClosed.exists_pow_nat_eq (s : Ω) hN
  choose r hr using hroot
  let b := Module.finBasis k (Kf N)
  let B : Set Ω := Set.range (fun i => (b i : Ω))
  let R : Set Ω := (S.image fun s => r s : Finset Ω)
  let Mu : Set Ω := ((Polynomial.nthRoots N (1 : Ω)).toFinset : Finset Ω)
  let T : Set Ω := B ∪ R ∪ Mu
  have hTfin : T.Finite := ((Set.finite_range _).union (Finset.finite_toSet _)).union
    (Finset.finite_toSet _)
  haveI : Finite T := hTfin.to_subtype
  have hKint : ∀ x : Kf N, IsIntegral k (x : Ω) := fun x =>
    (IsIntegral.of_finite k x).map (IsScalarTower.toAlgHom k (Kf N) Ω)
  have hTint : ∀ x ∈ T, IsIntegral k x := by
    rintro x ((⟨i, rfl⟩ | hx) | hx)
    · exact hKint (b i)
    · simp only [R, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨s, -, rfl⟩ := hx
      exact IsIntegral.of_pow hN (by rw [hr]; exact hKint s)
    · simp only [Mu, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN] at hx
      exact IsIntegral.of_pow hN (by rw [hx]; exact isIntegral_one)
  haveI hL : FiniteDimensional k (IntermediateField.adjoin k T) :=
    IntermediateField.finiteDimensional_adjoin hTint
  set L := IntermediateField.adjoin k T
  have hKL : ∀ x : Kf N, (x : Ω) ∈ L := by
    intro x
    have hx : (x : Ω) = ∑ i, b.repr x i • (b i : Ω) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [AddSubmonoidClass.coe_finset_sum]
      rfl
    rw [hx]
    exact sum_mem fun i _ => IntermediateField.smul_mem _
      (IntermediateField.subset_adjoin k T (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hJL : J Kf N ≤ L := by
    rw [J, IntermediateField.adjoin_le_iff]
    rintro y (hy | ⟨hy0, hy⟩)
    · exact hKL ⟨y, hy⟩
    · set a : Kf N := ⟨y ^ N, hy⟩
      have ha0 : a ≠ 0 := fun h => hy0 (pow_eq_zero_iff hN.ne' |>.mp (congrArg Subtype.val h))
      obtain ⟨s, hsS, c, hc0, hac⟩ := hS a ha0
      have hc0' : (c : Ω) ≠ 0 := fun h => hc0 (Subtype.ext h)
      have hs0 : (s : Ω) ≠ 0 := by
        intro h
        have : (a : Ω) = s * c ^ N := by rw [hac]; rfl
        rw [h, zero_mul] at this
        exact hy0 (pow_eq_zero_iff hN.ne' |>.mp this)
      have hr0 : r s ≠ 0 := fun h => hs0 (by rw [← hr s, h, zero_pow hN.ne'])
      set ζ := y / (r s * c)
      have hζ : ζ ^ N = 1 := by
        have hya : y ^ N = (s : Ω) * (c : Ω) ^ N := by
          have : (a : Ω) = s * c ^ N := by rw [hac]; rfl
          exact this
        simp only [ζ, div_pow, mul_pow, hr s, hya]
        field_simp
      have hyζ : y = ζ * r s * c := by simp only [ζ]; field_simp
      rw [hyζ]
      refine mul_mem (mul_mem ?_ ?_) (hKL c)
      · exact IntermediateField.subset_adjoin k T (Or.inr (by
          simp only [Mu, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
          exact hζ))
      · exact IntermediateField.subset_adjoin k T (Or.inl (Or.inr (by
          simp only [R, Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨s, hsS, rfl⟩)))
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hJL).toLinearMap
    (IntermediateField.inclusion_injective hJL)

end Literal

/-- **An `N`-th root of a base unit is an integral unit**: integral, invertible, with integral
inverse (integrality of the root and of the inverse). -/
theorem isUnit_isIntegral_root {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {N : ℕ} (hN : 0 < N) (a : Aˣ) {y : B} (hy : y ^ N = algebraMap A B a) :
    IsIntegral A y ∧ ∃ z : B, y * z = 1 ∧ IsIntegral A z := by
  refine ⟨IsIntegral.of_pow hN (by rw [hy]; exact isIntegral_algebraMap), ?_⟩
  refine ⟨y ^ (N - 1) * algebraMap A B (a⁻¹ : Aˣ), ?_, ?_⟩
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, hy, ← map_mul, Units.mul_inv, map_one]
  · refine IsIntegral.of_pow hN ?_
    rw [mul_pow, ← pow_mul, ← map_pow]
    have : y ^ ((N - 1) * N) = algebraMap A B ((a : A) ^ (N - 1)) := by
      rw [mul_comm, pow_mul, hy, map_pow]
    rw [this, ← map_mul]
    exact isIntegral_algebraMap

/-! ## B. Toric frames and the fixed power maps -/

/-- Exponent map of the toric frame map `x_M ↦ x_N^d`, `y_M ↦ y_N^d` (`d = N/M`) on monomials
`x^a y^b`. -/
def frameMap (d : ℕ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun e := ((d : ℤ) * e.1, (d : ℤ) * e.2)
  map_zero' := by simp
  map_add' e f := by ext <;> simp [mul_add]

/-- **Exact composition of the fixed frame maps**: for `K ∣ M ∣ N`,
`frameMap (M/K) ∘ frameMap (N/M) = frameMap (N/K)`. -/
theorem frameMap_comp {K M N : ℕ} (hKM : K ∣ M) (hMN : M ∣ N) :
    (frameMap (N / M)).comp (frameMap (M / K)) = frameMap (N / K) := by
  have h : (N / M) * (M / K) = N / K := Nat.div_mul_div hMN hKM
  ext e
  · simp only [frameMap, AddMonoidHom.coe_comp, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Function.comp_apply, ← h, Nat.cast_mul]; ring
  · simp only [frameMap, AddMonoidHom.coe_comp, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Function.comp_apply, ← h, Nat.cast_mul]; ring

/-- Multiplicity bookkeeping: `N · (i² v / (2N)) = i² v / 2` (power comparison with `τ_1`). -/
theorem mult_power (N : ℕ) (hN : 0 < N) (i : ℤ) (v : ℚ) :
    (N : ℚ) * ((i : ℚ) ^ 2 * v / (2 * N)) = (i : ℚ) ^ 2 * v / 2 := by
  have : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- Multiplicity bookkeeping under `β_(N,M)`: `(N/M) · (i² v/(2N)) = i² v/(2M)`. -/
theorem mult_pullback (M N : ℕ) (hM : 0 < M) (hMN : M ∣ N) (hN : 0 < N) (i : ℤ) (v : ℚ) :
    ((N / M : ℕ) : ℚ) * ((i : ℚ) ^ 2 * v / (2 * N)) = (i : ℚ) ^ 2 * v / (2 * M) := by
  rw [Nat.cast_div hMN (by exact_mod_cast hM.ne')]
  have : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-! ## C. Normalization, discrepancy, torsors, transitions, inverse limit -/

/-- Function fields `F N` of the level-`N` formal chains (containing the constants `Ω`) and the
pullbacks `π : F M → F N` along the fixed toric power maps `x_M ↦ x_N^(N/M)`, `y_M ↦ y_N^(N/M)`,
with the exact composition law (derived on frames by `frameMap_comp`). -/
structure PullbackSystem (Ω : Type*) [Field Ω] (F : ℕ → Type*) [∀ N, Field (F N)]
    [∀ N, Algebra Ω (F N)] where
  π : ∀ {M N : ℕ}, M ∣ N → F M →ₐ[Ω] F N
  comp : ∀ {K M N : ℕ} (h1 : K ∣ M) (h2 : M ∣ N) (x : F K), π h2 (π h1 x) = π (h1.trans h2) x

variable {Ω : Type*} [Field Ω] {F : ℕ → Type*} [∀ N, Field (F N)] [∀ N, Algebra Ω (F N)]

/-- The base-unit comparison after the displayed power comparison: `π(τ_1) = c_N · τ_N^N`
with `c_N ≠ 0` a constant (from equality of divisors `N · i² v/(2N) = i² v/2` and `Γ(O) = R`). -/
def BaseComparison (P : PullbackSystem Ω F) (τ : ∀ N, F N) (c : ℕ → Ω) : Prop :=
  ∀ N, 0 < N → c N ≠ 0 ∧ τ N ≠ 0 ∧ P.π (one_dvd N) (τ 1) = algebraMap Ω (F N) (c N) * τ N ^ N

/-- A normalized choice at level `N`: a constant `ρ` with `ρ^N = c_N`; the normalized section is
`ρ τ_N`, satisfying `π(τ_1) = (ρ τ_N)^N`. -/
theorem normalized_section (P : PullbackSystem Ω F) (τ : ∀ N, F N) (c : ℕ → Ω)
    (hB : BaseComparison P τ c) {N : ℕ} (hN : 0 < N) {ρ : Ω} (hρ : ρ ^ N = c N) :
    P.π (one_dvd N) (τ 1) = (algebraMap Ω (F N) ρ * τ N) ^ N := by
  rw [(hB N hN).2.2, mul_pow, ← map_pow, hρ]

/-- **The discrepancy has `M`-th power `1`**, using only the fixed composition law. -/
theorem discrepancy_pow_eq_one (P : PullbackSystem Ω F) (τ1 : F 1) {M N : ℕ} (hMN : M ∣ N)
    {σM : F M} {σN : F N} (hσM : P.π (one_dvd M) τ1 = σM ^ M)
    (hσN : P.π (one_dvd N) τ1 = σN ^ N) (hσN0 : σN ≠ 0) :
    (P.π hMN σM / σN ^ (N / M)) ^ M = 1 := by
  have h1 : P.π hMN σM ^ M = σN ^ N := by
    rw [← map_pow, ← hσM, P.comp, hσN]
  have h2 : (σN ^ (N / M)) ^ M = σN ^ N := by
    rw [← pow_mul, Nat.div_mul_cancel hMN]
  rw [div_pow, h1, h2, div_self (pow_ne_zero _ hσN0)]

/-- The discrepancy is a **constant** `M`-th root of unity (a power of a primitive root of `Ω`). -/
theorem discrepancy_const (P : PullbackSystem Ω F) (τ1 : F 1) {M N : ℕ} [NeZero M] (hMN : M ∣ N)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    {σM : F M} {σN : F N} (hσM : P.π (one_dvd M) τ1 = σM ^ M)
    (hσN : P.π (one_dvd N) τ1 = σN ^ N) (hσN0 : σN ≠ 0) :
    ∃ i < M, algebraMap Ω (F N) (ζ ^ i) = P.π hMN σM / σN ^ (N / M) := by
  have hζ' : IsPrimitiveRoot (algebraMap Ω (F N) ζ) M :=
    hζ.map_of_injective (algebraMap Ω (F N)).injective
  obtain ⟨i, hi, h⟩ := hζ'.eq_pow_of_pow_eq_one
    (discrepancy_pow_eq_one P τ1 hMN hσM hσN hσN0)
  exact ⟨i, hi, by rw [map_pow, h]⟩

/-- The discrepancy constant is an `M`-th root of unity of `Ω`, hence lies in `μ_M ⊆ J_M` and
descends to the smaller literal field. -/
theorem discrepancy_mem_J {k : Type*} [Field k] [Algebra k Ω] (Kf : ℕ → IntermediateField k Ω)
    {M : ℕ} {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) (i : ℕ) (hM : 0 < M) : ζ ^ i ∈ J Kf M :=
  rootsOfUnity_mem_J Kf (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    (pow_ne_zero _ (hζ.ne_zero hM.ne'))

/-- **Normalized choices form a `μ_N`-torsor.** -/
theorem normalized_torsor {N : ℕ} {a ρ ρ' ξ : Ω} (ha : a ≠ 0) (hρ : ρ ^ N = a)
    (hρ' : ρ' ^ N = a) (hξ : ξ ^ N = 1) :
    (ρ' / ρ) ^ N = 1 ∧ (ξ * ρ) ^ N = a := by
  have hρ0 : ρ ^ N ≠ 0 := hρ ▸ ha
  exact ⟨by rw [div_pow, hρ, hρ', div_self ha], by rw [mul_pow, hξ, one_mul, hρ]⟩

/-- Compatibility of normalized choices `ρ_M`, `ρ_N` (`M ∣ N`):
`π(ρ_M τ_M) = (ρ_N τ_N)^(N/M)`, i.e. `β_(N,M)(τ_N'^(N/M)) = τ_M'`. -/
def Compat (P : PullbackSystem Ω F) (τ : ∀ N, F N) {M N : ℕ} (hMN : M ∣ N) (ρM ρN : Ω) : Prop :=
  P.π hMN (algebraMap Ω (F M) ρM * τ M) = (algebraMap Ω (F N) ρN * τ N) ^ (N / M)

theorem pi_const (P : PullbackSystem Ω F) {M N : ℕ} (h : M ∣ N) (a : Ω) (x : F M) :
    P.π h (algebraMap Ω (F M) a * x) = algebraMap Ω (F N) a * P.π h x := by
  rw [map_mul, AlgHom.commutes]

theorem ne_zero_of_pow_eq {N : ℕ} (hN : 0 < N) {ρ a : Ω} (ha : a ≠ 0) (hρ : ρ ^ N = a) :
    ρ ≠ 0 := by
  rintro rfl
  rw [zero_pow hN.ne'] at hρ; exact ha hρ.symm

/-- **Downward transitions exist and are unique**: a normalized `ρ_N` determines a unique
normalized `ρ_M` compatible with it. -/
theorem transition_exists_unique [IsAlgClosed Ω] (P : PullbackSystem Ω F) (τ : ∀ N, F N)
    (c : ℕ → Ω) (hB : BaseComparison P τ c) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M ∣ N)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) {ρN : Ω} (hρN : ρN ^ N = c N) :
    ∃! ρM : Ω, ρM ^ M = c M ∧ Compat P τ hMN ρM ρN := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hcM, hτM, -⟩ := hB M hM
  obtain ⟨hcN, hτN, -⟩ := hB N hN
  obtain ⟨ρ0, hρ0⟩ := IsAlgClosed.exists_pow_nat_eq (c M) hM
  have hσM := normalized_section P τ c hB hM hρ0
  have hσN := normalized_section P τ c hB hN hρN
  have hσN0 : algebraMap Ω (F N) ρN * τ N ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (ne_zero_of_pow_eq hN hcN hρN)) hτN
  obtain ⟨i, -, hi⟩ := discrepancy_const P (τ 1) hMN hζ hσM hσN hσN0
  have hζi : ζ ^ i ≠ 0 := pow_ne_zero _ (hζ.ne_zero hM.ne')
  have hcompat : Compat P τ hMN (ρ0 / ζ ^ i) ρN := by
    unfold Compat
    have hz : algebraMap Ω (F N) (ζ ^ i) ≠ 0 := (map_ne_zero _).mpr hζi
    have hπ : P.π hMN (algebraMap Ω (F M) ρ0 * τ M) ≠ 0 := by
      intro h; rw [h, zero_div] at hi; exact hz hi
    have e : algebraMap Ω (F M) (ρ0 / ζ ^ i) * τ M =
        algebraMap Ω (F M) ((ζ ^ i)⁻¹) * (algebraMap Ω (F M) ρ0 * τ M) := by
      rw [div_eq_inv_mul, map_mul, mul_assoc]
    rw [e, pi_const, map_inv₀, hi, inv_div, div_mul_cancel₀ _ hπ]
  refine ⟨ρ0 / ζ ^ i, ⟨?_, ?_⟩, ?_⟩
  · rw [div_pow, hρ0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, div_one]
  · exact hcompat
  · rintro ρ ⟨-, hρ⟩
    have h2 := hcompat
    unfold Compat at hρ h2
    have := (P.π hMN).injective (hρ.trans h2.symm)
    exact (algebraMap Ω (F M)).injective (mul_right_cancel₀ hτM this)

/-- **Surjectivity of transitions**: every normalized `ρ_M` lifts to a compatible normalized
`ρ_N`, using that `ξ ↦ ξ^(N/M)` maps `μ_N` onto `μ_M`. -/
theorem transition_surjective [IsAlgClosed Ω] (P : PullbackSystem Ω F) (τ : ∀ N, F N)
    (c : ℕ → Ω) (hB : BaseComparison P τ c) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M ∣ N)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) {ρM : Ω} (hρM : ρM ^ M = c M) :
    ∃ ρN : Ω, ρN ^ N = c N ∧ Compat P τ hMN ρM ρN := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hcN, hτN, -⟩ := hB N hN
  obtain ⟨ρ0, hρ0⟩ := IsAlgClosed.exists_pow_nat_eq (c N) hN
  have hσM := normalized_section P τ c hB hM hρM
  have hσN := normalized_section P τ c hB hN hρ0
  have hσN0 : algebraMap Ω (F N) ρ0 * τ N ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (ne_zero_of_pow_eq hN hcN hρ0)) hτN
  have hd : N / M ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hN hMN) hM).ne'
  have hζM : IsPrimitiveRoot (ζ ^ (N / M)) M := by
    have := hζ.pow_of_dvd hd (Nat.div_dvd_of_dvd hMN)
    rwa [Nat.div_div_self hMN hN.ne'] at this
  obtain ⟨i, -, hi⟩ := discrepancy_const P (τ 1) hMN hζM hσM hσN hσN0
  refine ⟨ζ ^ i * ρ0, ?_, ?_⟩
  · rw [mul_pow, hρ0, ← pow_mul, mul_comm i N, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  · unfold Compat
    have e : (algebraMap Ω (F N) (ζ ^ i * ρ0) * τ N) ^ (N / M) =
        algebraMap Ω (F N) ((ζ ^ (N / M)) ^ i) * (algebraMap Ω (F N) ρ0 * τ N) ^ (N / M) := by
      rw [map_mul, mul_assoc, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm i]
    rw [e, hi, div_mul_cancel₀ _ (pow_ne_zero _ hσN0)]

/-- Levels of the cofinal factorial chain: `L k = (k+1)!`. -/
def lev (k : ℕ) : ℕ := (k + 1).factorial

theorem lev_pos (k : ℕ) : 0 < lev k := Nat.factorial_pos _

theorem lev_dvd (k : ℕ) : lev k ∣ lev (k + 1) :=
  Nat.factorial_dvd_factorial (Nat.le_succ _)

/-- Cofinality: every `N > 0` divides some level. -/
theorem dvd_lev (N : ℕ) (hN : 0 < N) : N ∣ lev N :=
  Nat.dvd_factorial hN (Nat.le_succ N)

/-- **Simultaneous compatible normalized family along the cofinal factorial chain.** -/
theorem compatible_factorial_family [IsAlgClosed Ω] [CharZero Ω] (P : PullbackSystem Ω F)
    (τ : ∀ N, F N) (c : ℕ → Ω) (hB : BaseComparison P τ c) :
    ∃ ρ : ℕ → Ω, ∀ k, ρ k ^ lev k = c (lev k) ∧ Compat P τ (lev_dvd k) (ρ k) (ρ (k + 1)) := by
  have hprim : ∀ n, 0 < n → ∃ ζ : Ω, IsPrimitiveRoot ζ n := fun n hn => by
    haveI : NeZero (n : Ω) := ⟨by exact_mod_cast hn.ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n Ω) (by
      rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hn).ne')
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩
  have step : ∀ (k : ℕ) (ρ : Ω), ∃ ρ' : Ω, ρ ^ lev k = c (lev k) →
      ρ' ^ lev (k + 1) = c (lev (k + 1)) ∧ Compat P τ (lev_dvd k) ρ ρ' := by
    intro k ρ
    by_cases h : ρ ^ lev k = c (lev k)
    · obtain ⟨ζ, hζ⟩ := hprim _ (lev_pos (k + 1))
      obtain ⟨ρ', h1, h2⟩ := transition_surjective P τ c hB (lev_pos k) (lev_pos (k + 1))
        (lev_dvd k) hζ h
      exact ⟨ρ', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using step
  obtain ⟨ρ0, hρ0⟩ := IsAlgClosed.exists_pow_nat_eq (c (lev 0)) (lev_pos 0)
  let ρ : ℕ → Ω := fun k => Nat.rec ρ0 (fun k r => g k r) k
  have hnorm : ∀ k, ρ k ^ lev k = c (lev k) := by
    intro k
    induction k with
    | zero => exact hρ0
    | succ k ih => exact (hg k (ρ k) ih).1
  exact ⟨ρ, fun k => ⟨hnorm k, (hg k (ρ k) (hnorm k)).2⟩⟩

/-! ## D. The obstruction `-1` over `ℤ_3` -/

/-- `-1` is not a square in `ℚ_3`: equal component degrees do not give a square-root marking. -/
theorem neg_one_not_square_Q3 : ¬ ∃ x : ℚ_[3], x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  have hnorm : ‖x‖ = 1 := by
    have : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hx, norm_neg, norm_one]
    nlinarith [norm_nonneg x]
  let y : ℤ_[3] := ⟨x, hnorm.le⟩
  have hy : y ^ 2 = -1 := Subtype.ext (by simp [y, hx])
  have := congrArg (PadicInt.toZMod (p := 3)) hy
  rw [map_pow, map_neg, map_one] at this
  generalize PadicInt.toZMod y = z at this
  revert z
  decide

/-- A unit class not absorbed by the permitted sign: neither `4` nor `-4` is a cube in `ℚ_3`
(so for `N = 3` equal component degrees do not give a cube-root marking even up to sign). -/
theorem four_not_cube_Q3 : ¬ ∃ x : ℚ_[3], x ^ 3 = 4 ∨ x ^ 3 = -4 := by
  rintro ⟨x, hx⟩
  have h4 : ‖(4 : ℚ_[3])‖ ≤ 1 := by
    have : (4 : ℚ_[3]) = ((4 : ℤ) : ℚ_[3]) := by norm_num
    rw [this]; exact Padic.norm_int_le_one 4
  have hle : ‖x‖ ≤ 1 := by
    have : ‖x‖ ^ 3 ≤ 1 := by
      rcases hx with hx | hx
      · rw [← norm_pow, hx]; exact h4
      · rw [← norm_pow, hx, norm_neg]; exact h4
    exact (pow_le_one_iff_of_nonneg (norm_nonneg x) (by norm_num)).mp this
  let y : ℤ_[3] := ⟨x, hle⟩
  have hy : y ^ 3 = 4 ∨ y ^ 3 = -4 := by
    rcases hx with hx | hx
    · left; exact Subtype.ext (by simp [y, hx]; rfl)
    · right; exact Subtype.ext (by simp [y, hx]; rfl)
  have key : ∀ z : ZMod 9, z ^ 3 ≠ 4 ∧ z ^ 3 ≠ -4 := by decide
  rcases hy with hy | hy
  · have := congrArg (PadicInt.toZModPow (p := 3) 2) hy
    rw [map_pow, map_ofNat] at this
    exact (key _).1 this
  · have := congrArg (PadicInt.toZModPow (p := 3) 2) hy
    rw [map_pow, map_neg, map_ofNat] at this
    exact (key _).2 this

end GateAKernels.Round2.Sections
