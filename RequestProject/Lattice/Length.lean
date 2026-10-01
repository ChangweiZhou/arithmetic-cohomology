module

public import Mathlib

/-!
# Additive length cannot truncate multiplicity (D.02)
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace ArithCoh

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The truncated quotient `R/ϖ^m`. -/
abbrev truncQuot (ϖ : R) (m : ℕ) : Type u := R ⧸ Ideal.span {ϖ ^ m}

lemma span_pow_succ_le (ϖ : R) (m : ℕ) : Ideal.span {ϖ ^ (m + 1)} ≤ Ideal.span {ϖ ^ 1} := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow ϖ (by omega)

/-- Multiplication by `ϖ`: `R/ϖ^m → R/ϖ^{m+1}`. -/
def truncMul (ϖ : R) (m : ℕ) : truncQuot ϖ m →ₗ[R] truncQuot ϖ (m + 1) :=
  Submodule.mapQ _ _ (LinearMap.mulLeft R ϖ) (by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    rw [Ideal.mem_span_singleton] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left ϖ hx)

/-- Reduction `R/ϖ^{m+1} → R/ϖ`. -/
def truncRed (ϖ : R) (m : ℕ) : truncQuot ϖ (m + 1) →ₗ[R] truncQuot ϖ 1 :=
  Submodule.factor (span_pow_succ_le ϖ m)

lemma truncMul_injective {ϖ : R} (hϖ : ϖ ≠ 0) (m : ℕ) : Function.Injective (truncMul ϖ m) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.mem_ker, truncMul, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
    Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, pow_succ',
    mul_dvd_mul_iff_left hϖ] at hy
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  exact hy

lemma truncRed_surjective (ϖ : R) (m : ℕ) : Function.Surjective (truncRed ϖ m) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

lemma truncMul_range (ϖ : R) (m : ℕ) :
    LinearMap.range (truncMul ϖ m) = LinearMap.ker (truncRed ϖ m) := by
  ext y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hred : truncRed ϖ m (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl
  rw [LinearMap.mem_ker, hred, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton, pow_one, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [truncMul, Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.eq,
      Ideal.mem_span_singleton] at hz
    obtain ⟨w, hw⟩ := hz
    refine ⟨z - ϖ ^ m * w, ?_⟩
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← hw]
    ring
  · rintro ⟨z, rfl⟩
    exact ⟨Submodule.Quotient.mk z, rfl⟩

lemma truncQuot_one_eq {ϖ : R} (hϖ : Irreducible ϖ) :
    (Ideal.span {ϖ ^ 1} : Ideal R) = maximalIdeal R := by
  rw [pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]

/-- `R/ϖ ≃ k` as `R`-modules. -/
def truncOneEquiv {ϖ : R} (hϖ : Irreducible ϖ) : truncQuot ϖ 1 ≃ₗ[R] ResidueField R :=
  Submodule.quotEquivOfEq _ _ (truncQuot_one_eq hϖ)

instance isArtinian_residueField : IsArtinian R (ResidueField R) := by
  haveI : IsSimpleModule R (R ⧸ maximalIdeal R) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 inferInstance)
  change IsArtinian R (R ⧸ maximalIdeal R)
  infer_instance

lemma isArtinian_truncQuot {ϖ : R} (hϖ : Irreducible ϖ) (m : ℕ) :
    IsArtinian R (truncQuot ϖ m) := by
  induction m with
  | zero =>
    haveI : Subsingleton (truncQuot ϖ 0) := by
      rw [truncQuot, pow_zero, Ideal.span_singleton_one]
      infer_instance
    infer_instance
  | succ m ih =>
    haveI : IsArtinian R (truncQuot ϖ 1) :=
      isArtinian_of_linearEquiv (truncOneEquiv hϖ).symm
    exact isArtinian_of_range_eq_ker (truncMul ϖ m) (truncRed ϖ m) (truncMul_range ϖ m)

lemma isFiniteLength_truncQuot {ϖ : R} (hϖ : Irreducible ϖ) (m : ℕ) :
    IsFiniteLength R (truncQuot ϖ m) := by
  haveI := isArtinian_truncQuot hϖ m
  exact isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩

/-- **D.02 (additive length cannot truncate multiplicity).** Let `R` be a DVR with uniformizer `ϖ`
and residue field `k`. If `d` is a real-valued invariant of `R`-modules which is additive on short
exact sequences of finite-length modules and satisfies `d(k) = 1`, then `d(R/ϖ^m) = m` for all
`m`. In particular it cannot take the value `1` on every nonzero `R/ϖ^m`. -/
theorem length_nogo {ϖ : R} (hϖ : Irreducible ϖ)
    (d : ∀ (M : Type u) [AddCommGroup M] [Module R M], ℝ)
    (hadd : ∀ (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
      IsFiniteLength R B → d B = d A + d C)
    (hk : d (ResidueField R) = 1) :
    (∀ m : ℕ, d (truncQuot ϖ m) = m) ∧ ¬ ∀ m : ℕ, 1 ≤ m → d (truncQuot ϖ m) = 1 := by
  -- invariance under isomorphism
  have hunit : d PUnit.{u + 1} = 0 := by
    have := hadd PUnit PUnit PUnit 0 0 (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩) (Subsingleton.elim _ _)
      IsFiniteLength.of_subsingleton
    linarith
  have hiso : ∀ (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
      (A ≃ₗ[R] B) → IsFiniteLength R B → d A = d B := by
    intro A B _ _ _ _ e hB
    have := hadd A B PUnit e.toLinearMap 0 e.injective
      (fun _ => ⟨0, Subsingleton.elim _ _⟩) (by
        rw [LinearMap.ker_zero, LinearEquiv.range]) hB
    linarith
  have h1 : d (truncQuot ϖ 1) = 1 := by
    rw [hiso _ _ (truncOneEquiv hϖ) (isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨inferInstance, inferInstance⟩), hk]
  have h0 : d (truncQuot ϖ 0) = 0 := by
    haveI : Subsingleton (truncQuot ϖ 0) := by
      rw [truncQuot, pow_zero, Ideal.span_singleton_one]
      infer_instance
    have := hadd (truncQuot ϖ 0) (truncQuot ϖ 0) (truncQuot ϖ 0) 0 0
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
      (Subsingleton.elim _ _) IsFiniteLength.of_subsingleton
    linarith
  have hmain : ∀ m : ℕ, d (truncQuot ϖ m) = m := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have := hadd _ _ _ (truncMul ϖ m) (truncRed ϖ m) (truncMul_injective hϖ.ne_zero m)
        (truncRed_surjective ϖ m) (truncMul_range ϖ m) (isFiniteLength_truncQuot hϖ (m + 1))
      rw [this, ih, h1]
      push_cast; ring
  refine ⟨hmain, fun h => ?_⟩
  have := h 2 (by norm_num)
  rw [hmain 2] at this
  norm_num at this

end ArithCoh
