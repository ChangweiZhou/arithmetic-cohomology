
import Iut.SourceFaithful.Algebra.LaurentNormalForm
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.Int.Interval

/-!
# The completed Laurent normal form

Isolated kernel (namespace `GateAKernels.LaurentNormalForm`). For an ideal `I` of a commutative
ring `R` and any `Q : R`, with `Â = (R[x,y]/(xy - Q))^∧_I` the `I`-adic completion (as an
`R`-module):

* `finsupp_coords_injective`: an element of `(ι →₀ R)^∧_I` with all coordinates zero is zero;
* `nullEquiv`: for `I`-adically complete `R`, `(ι →₀ R)^∧_I ≃ {I-adically null families}`;
* `normalFormHat`: `Â ≃ {I-adically null b : ℤ → R}` (completed normal form; any `Q`);
* `laurentHat`: `Φ : Â → (ℤ → R)`, `Φ(x)ₙ = Q^max(0,-n) · bₙ`; `laurentHat_of` (agrees with
  `x ↦ T`, `y ↦ Q T⁻¹` on polynomials), `laurentHat_injective` (`Q` a nonzerodivisor),
  `range_laurentHat` (image = `L_Q⁰` in normal-form coordinates), `laurentHatK_injective`
  (after inverting `r`);
* `exists_laurentHat_eq_Q_mul_theta`, `isUnit_of_theta_mem_range`: `Q·θ_Q(-u)` is integral,
  `θ_Q(-u)` is not (unless `Q` is a unit).
-/



namespace GateAKernels.LaurentNormalForm

open AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R)

theorem mem_pow_smul_top_iff (k : ℕ) (a : R) :
    a ∈ (I ^ k • ⊤ : Submodule R R) ↔ a ∈ I ^ k := by
  rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  rfl

theorem finsupp_mem_pow_smul_top {ι : Type*} {k : ℕ} (f : ι →₀ R) (h : ∀ i, f i ∈ I ^ k) :
    f ∈ (I ^ k • ⊤ : Submodule R (ι →₀ R)) := by
  rw [← f.sum_single]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← mul_one (f i), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem_smul (h i) trivial

/-- **Joint injectivity of coordinates on a completed free module.** An element of the
`I`-adic completion of `ι →₀ R` all of whose coordinates vanish is zero. -/
theorem finsupp_coords_injective {ι : Type*} (x : AdicCompletion I (ι →₀ R))
    (hx : ∀ i, AdicCompletion.map I (Finsupp.lapply i) x = 0) : x = 0 := by
  ext k
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (x.val k)
  have hi : ∀ i, f i ∈ I ^ k := by
    intro i
    have := congrArg (fun y => y.val k) (hx i)
    simp only [AdicCompletion.map_val_apply, ← hf, LinearMap.reduceModIdeal_apply] at this
    exact (mem_pow_smul_top_iff I k _).1 ((Submodule.Quotient.mk_eq_zero _).1 this)
  rw [← hf, (Submodule.Quotient.mk_eq_zero _).2 (finsupp_mem_pow_smul_top I f hi)]
  rfl

/-- `I`-adically null families: for every `k`, only finitely many entries lie outside `Iᵏ`.
(For a DVR `R` with `I` its maximal ideal this is exactly `|cᵢ| → 0`.) -/
def nullSeq (ι : Type*) : Submodule R (ι → R) where
  carrier := {c | ∀ k : ℕ, {i | c i ∉ I ^ k}.Finite}
  zero_mem' k := by simp
  add_mem' {c d} hc hd k := ((hc k).union (hd k)).subset (fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hi (Ideal.add_mem _ h.1 h.2))
  smul_mem' a c hc k := (hc k).subset (fun i hi => by
    by_contra h
    exact hi (Ideal.mul_mem_left _ a (not_not.1 h)))

theorem mem_nullSeq {ι : Type*} (c : ι → R) :
    c ∈ nullSeq I ι ↔ ∀ k : ℕ, {i | c i ∉ I ^ k}.Finite := Iff.rfl

open Classical in
/-- Truncation of a null family at level `k`: keep the entries outside `Iᵏ`. -/
noncomputable def trunc {ι : Type*} (c : ι → R) (hc : c ∈ nullSeq I ι) (k : ℕ) : ι →₀ R :=
  Finsupp.onFinset (hc k).toFinset (fun i => if c i ∈ I ^ k then 0 else c i) (fun i hi => by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    intro h; exact hi (if_pos h))

open Classical in
theorem trunc_apply {ι : Type*} (c : ι → R) (hc : c ∈ nullSeq I ι) (k : ℕ) (i : ι) :
    trunc I c hc k i = if c i ∈ I ^ k then 0 else c i := rfl

theorem trunc_sub_mem {ι : Type*} (c : ι → R) (hc : c ∈ nullSeq I ι) {m n : ℕ} (hmn : m ≤ n)
    (i : ι) : trunc I c hc m i - trunc I c hc n i ∈ I ^ m := by
  classical
  rw [trunc_apply, trunc_apply]
  have hle : I ^ n ≤ I ^ m := Ideal.pow_le_pow_right hmn
  split_ifs with h1 h2 h2
  · simp
  · simpa using h1
  · exact absurd (hle h2) h1
  · simp

theorem c_sub_trunc_mem {ι : Type*} (c : ι → R) (hc : c ∈ nullSeq I ι) (k : ℕ) (i : ι) :
    c i - trunc I c hc k i ∈ I ^ k := by
  classical
  rw [trunc_apply]
  split_ifs with h
  · simpa using h
  · simp

/-- The Cauchy sequence of truncations of a null family. -/
noncomputable def truncSeq {ι : Type*} (c : ι → R) (hc : c ∈ nullSeq I ι) :
    AdicCauchySequence I (ι →₀ R) :=
  ⟨fun k => trunc I c hc k, fun {m n} hmn => by
    rw [SModEq.sub_mem]
    apply finsupp_mem_pow_smul_top
    intro i
    exact trunc_sub_mem I c hc hmn i⟩

/-! ### The theta family -/

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- The exponent `n(n+1)/2` (for `n = -m < 0` this is `m(m-1)/2`). -/
def thetaExp (n : ℤ) : ℕ :=
  if 0 ≤ n then (n.toNat + 1).choose 2 else ((-n).toNat).choose 2

theorem toNat_neg_le_thetaExp (n : ℤ) : (-n).toNat ≤ thetaExp n + 1 := by
  unfold thetaExp
  split_ifs with h
  · omega
  · have hc := two_mul_choose_two (-n).toNat
    generalize (-n).toNat = m at hc ⊢
    rcases m with _ | _ | m
    · simp
    · simp
    · simp only [Nat.add_sub_cancel] at hc
      nlinarith

theorem thetaExp_large (k : ℕ) (n : ℤ) (h : thetaExp n + 1 - (-n).toNat < k) :
    n ∈ Set.Icc (-(k : ℤ) - 2) k := by
  unfold thetaExp at h
  split_ifs at h with hn
  · have hc := two_mul_choose_two (n.toNat + 1)
    simp only [Nat.add_sub_cancel] at hc
    have : (-n).toNat = 0 := by omega
    rw [this] at h
    constructor
    · omega
    · have : n.toNat ≤ (n.toNat + 1).choose 2 := by nlinarith
      omega
  · have hc := two_mul_choose_two (-n).toNat
    constructor
    · by_contra hlt
      have hm : k + 3 ≤ (-n).toNat := by omega
      generalize (-n).toNat = m at hc hm h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp only [show k + 3 + j - 1 = k + 2 + j by omega] at hc
      have : k + 3 + j + k ≤ (k + 3 + j).choose 2 + 1 := by nlinarith
      omega
    · omega

/-- Coefficients of the pinned `θ_Q(-u)` Laurent family: `(-1)ⁿ Q^{n(n+1)/2}`. -/
def thetaCoeff (Q : R) (n : ℤ) : R := (-1) ^ n.natAbs * Q ^ thetaExp n

section Complete

variable [IsAdicComplete I R]

/-- For `I`-adically complete `R`, `R ≃ R̂`. -/
noncomputable def ofEquiv : R ≃ₗ[R] AdicCompletion I R :=
  LinearEquiv.ofBijective (of I R) (of_bijective I R)

@[simp] theorem ofEquiv_symm_of (a : R) : (ofEquiv I).symm (of I R a) = a :=
  (ofEquiv I).symm_apply_apply a

/-- Coordinates `R`-valued on the completion of `ι →₀ R`. -/
noncomputable def coords {ι : Type*} : AdicCompletion I (ι →₀ R) →ₗ[R] (ι → R) :=
  LinearMap.pi (fun i =>
    (ofEquiv I).symm.toLinearMap ∘ₗ (map I (Finsupp.lapply i)).restrictScalars R)

theorem coords_apply {ι : Type*} (x : AdicCompletion I (ι →₀ R)) (i : ι) :
    coords I x i = (ofEquiv I).symm (map I (Finsupp.lapply i) x) := rfl

@[simp] theorem coords_of {ι : Type*} (f : ι →₀ R) : coords I (of I _ f) = f := by
  funext i
  rw [coords_apply, map_of, Finsupp.lapply_apply, ofEquiv_symm_of]

theorem coords_injective {ι : Type*} : Function.Injective (coords I (ι := ι)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine finsupp_coords_injective I x (fun i => ?_)
  have := congrFun hx i
  rw [coords_apply, Pi.zero_apply, LinearEquiv.map_eq_zero_iff] at this
  exact this

theorem coords_mem_nullSeq {ι : Type*} (x : AdicCompletion I (ι →₀ R)) :
    coords I x ∈ nullSeq I ι := by
  intro k
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (x.val k)
  refine f.support.finite_toSet.subset (fun i hi => ?_)
  by_contra hfi
  rw [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hfi
  apply hi
  set c := coords I x i
  have hc : of I R c = map I (Finsupp.lapply i) x := (ofEquiv I).apply_symm_apply _
  have h1 := congrArg (fun y => y.val k) hc
  simp only [of_apply, Submodule.mkQ_apply, map_val_apply, ← hf,
    LinearMap.reduceModIdeal_apply, Finsupp.lapply_apply, hfi] at h1
  exact (mem_pow_smul_top_iff I k c).1 ((Submodule.Quotient.mk_eq_zero _).1 h1)

theorem coords_mk_truncSeq {ι : Type*} (c : ι → R) (hc : c ∈ nullSeq I ι) :
    coords I (AdicCompletion.mk I _ (truncSeq I c hc)) = c := by
  funext i
  rw [coords_apply, LinearEquiv.symm_apply_eq]
  ext k
  change (map I (Finsupp.lapply i) (AdicCompletion.mk I _ (truncSeq I c hc))).val k =
    (of I R (c i)).val k
  rw [map_val_apply, mk_apply_coe, of_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    LinearMap.reduceModIdeal_apply, Finsupp.lapply_apply, Submodule.Quotient.eq]
  rw [mem_pow_smul_top_iff, ← neg_mem_iff, neg_sub]
  exact c_sub_trunc_mem I c hc k i

/-- **Restricted-sequence description of the completed free module.** For `I`-adically
complete `R`, coordinates identify `(ι →₀ R)^∧_I` with the `I`-adically null families. -/
noncomputable def nullEquiv (ι : Type*) : AdicCompletion I (ι →₀ R) ≃ₗ[R] nullSeq I ι :=
  LinearEquiv.ofBijective ((coords I).codRestrict _ (coords_mem_nullSeq I))
    ⟨fun _ _ h => coords_injective I (congrArg Subtype.val h),
     fun c => ⟨AdicCompletion.mk I _ (truncSeq I c.1 c.2),
      Subtype.ext (coords_mk_truncSeq I c.1 c.2)⟩⟩

@[simp] theorem nullEquiv_apply_coe {ι : Type*} (x : AdicCompletion I (ι →₀ R)) :
    (nullEquiv I ι x : ι → R) = coords I x := rfl

/-! ### The completed Laurent coefficient map on `A = (R[x,y]/(xy - Q))^∧_I` -/

variable (Q : R)

/-- The completed formal model `Â = (R[x,y]/(xy - Q))^∧_I` (as an `R`-module). -/
abbrev AHat := AdicCompletion I (MvPolynomial (Fin 2) R ⧸ relIdeal Q)

/-- **Completed normal form.** `Â ≃ {I-adically null families ℤ → R}`, sending an element
to its normal-form coordinates `(aₙ)_{n ≥ 0}` (coefficient of `xⁿ`) and `(a₋ₘ)_{m ≥ 1}`
(coefficient of `yᵐ`). Holds for every `Q`. -/
noncomputable def normalFormHat : AHat I Q ≃ₗ[R] nullSeq I ℤ :=
  ((AdicCompletion.congr I (nfEquiv Q).symm).restrictScalars R).trans (nullEquiv I ℤ)

theorem normalFormHat_of (p : MvPolynomial (Fin 2) R) :
    (normalFormHat I Q (of I _ (Ideal.Quotient.mk (relIdeal Q) p)) : ℤ → R) = coord Q p := by
  simp only [normalFormHat, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    AdicCompletion.congr_apply, map_of, nullEquiv_apply_coe]
  rw [LinearEquiv.coe_toLinearMap, nfEquiv_symm_mk, coords_of]

/-- **The completed Laurent coefficient map** `Φ : Â → (ℤ → R)`:
coefficient `n` is `Q^max(0,-n) · aₙ` where `a` is the completed normal form. -/
noncomputable def laurentHat : AHat I Q →ₗ[R] (ℤ → R) :=
  LinearMap.pi (fun n => (Q ^ (-n).toNat) • LinearMap.proj n) ∘ₗ
    (nullSeq I ℤ).subtype ∘ₗ (normalFormHat I Q).toLinearMap

theorem laurentHat_apply (x : AHat I Q) (n : ℤ) :
    laurentHat I Q x n = Q ^ (-n).toNat * (normalFormHat I Q x : ℤ → R) n := rfl

/-- `Φ` extends the polynomial Laurent map `x ↦ T`, `y ↦ Q T⁻¹`. -/
theorem laurentHat_of (p : MvPolynomial (Fin 2) R) (n : ℤ) :
    laurentHat I Q (of I _ (Ideal.Quotient.mk (relIdeal Q) p)) n =
      (toLaurent Q p).coeff n := by
  rw [laurentHat_apply, normalFormHat_of, toLaurent_apply_eq]

/-- **Injectivity of the completed Laurent map** (needs `Q` a nonzerodivisor). -/
theorem laurentHat_injective (hQ : Q ∈ nonZeroDivisors R) :
    Function.Injective (laurentHat I Q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply (normalFormHat I Q).injective
  rw [_root_.map_zero]
  ext n
  have h := congrFun hx n
  rw [laurentHat_apply, Pi.zero_apply] at h
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hQ _)).1 h

/-- **Image of the completed Laurent map**: exactly the families `a : ℤ → R` with
`aₙ = Q^max(0,-n) · bₙ` for an `I`-adically null `b` (`L_Q^0` in normal-form coordinates). -/
theorem range_laurentHat :
    Set.range (laurentHat I Q) =
      {a | ∃ b ∈ nullSeq I ℤ, ∀ n, a n = Q ^ (-n).toNat * b n} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (normalFormHat I Q x).2, fun n => laurentHat_apply I Q x n⟩
  · rintro ⟨b, hb, hab⟩
    refine ⟨(normalFormHat I Q).symm ⟨b, hb⟩, funext fun n => ?_⟩
    rw [laurentHat_apply, LinearEquiv.apply_symm_apply, hab]


/-- **The integral theta element.** `Q·θ_Q(-u)` is the Laurent image of an element of `Â`
(so `Θ = (that element)/Q` exists in `A_K = Â[1/r]`, `Q = rᵉ`). -/
theorem exists_laurentHat_eq_Q_mul_theta (hQI : Q ∈ I) :
    ∃ x : AHat I Q, laurentHat I Q x = fun n => Q * thetaCoeff Q n := by
  have hmem : (fun n => Q * thetaCoeff Q n) ∈ Set.range (laurentHat I Q) := by
    rw [range_laurentHat]
    refine ⟨fun n => (-1) ^ n.natAbs * Q ^ (thetaExp n + 1 - (-n).toNat), ?_, fun n => ?_⟩
    · intro k
      refine (Set.finite_Icc (-(k : ℤ) - 2) k).subset (fun n hn => thetaExp_large k n ?_)
      by_contra hk
      apply hn
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right (not_lt.1 hk) (Ideal.pow_mem_pow hQI _))
    · simp only [thetaCoeff]
      have := toNat_neg_le_thetaExp n
      rw [mul_left_comm (Q ^ (-n).toNat), ← pow_add,
        show (-n).toNat + (thetaExp n + 1 - (-n).toNat) = thetaExp n + 1 by omega, pow_succ]
      ring
  exact hmem

/-- `θ_Q(-u)` itself is **not** integral: if its family were a Laurent image of `Â`,
`Q` would be a unit (the coefficient of `T⁻¹` is `-1`, but must be divisible by `Q`). -/
theorem isUnit_of_theta_mem_range (h : thetaCoeff Q ∈ Set.range (laurentHat I Q)) :
    IsUnit Q := by
  rw [range_laurentHat] at h
  obtain ⟨b, -, hb⟩ := h
  have h1 := hb (-1)
  have e : thetaExp (-1) = 0 := by decide
  simp only [thetaCoeff, e, pow_zero, mul_one] at h1
  norm_num at h1
  have h2 : Q * -b (-1) = 1 := by rw [mul_neg, ← h1, neg_neg]
  exact IsUnit.of_mul_eq_one _ h2


/-- **Generic Laurent map** `Φ_K : Â[1/r] → (ℤ → R)[1/r]` (localization of modules at the
powers of `r`; `r` is inverted only after completing). -/
noncomputable def laurentHatK (r : R) :
    LocalizedModule (Submonoid.powers r) (AHat I Q) →ₗ[R]
      LocalizedModule (Submonoid.powers r) (ℤ → R) :=
  IsLocalizedModule.map (Submonoid.powers r) (LocalizedModule.mkLinearMap _ _)
    (LocalizedModule.mkLinearMap _ _) (laurentHat I Q)

/-- **Injectivity of the generic Laurent map** `Φ_K` (needs `Q` a nonzerodivisor). -/
theorem laurentHatK_injective (hQ : Q ∈ nonZeroDivisors R) (r : R) :
    Function.Injective (laurentHatK I Q r) :=
  IsLocalizedModule.map_injective _ _ _ _ (laurentHat_injective I Q hQ)

end Complete

end GateAKernels.LaurentNormalForm

-- Local pinned-toolchain declaration audits.
#print axioms GateAKernels.LaurentNormalForm.mem_pow_smul_top_iff
#print axioms GateAKernels.LaurentNormalForm.finsupp_mem_pow_smul_top
#print axioms GateAKernels.LaurentNormalForm.finsupp_coords_injective
#print axioms GateAKernels.LaurentNormalForm.nullSeq
#print axioms GateAKernels.LaurentNormalForm.mem_nullSeq
#print axioms GateAKernels.LaurentNormalForm.trunc
#print axioms GateAKernels.LaurentNormalForm.trunc_apply
#print axioms GateAKernels.LaurentNormalForm.trunc_sub_mem
#print axioms GateAKernels.LaurentNormalForm.c_sub_trunc_mem
#print axioms GateAKernels.LaurentNormalForm.truncSeq
#print axioms GateAKernels.LaurentNormalForm.two_mul_choose_two
#print axioms GateAKernels.LaurentNormalForm.thetaExp
#print axioms GateAKernels.LaurentNormalForm.toNat_neg_le_thetaExp
#print axioms GateAKernels.LaurentNormalForm.thetaExp_large
#print axioms GateAKernels.LaurentNormalForm.thetaCoeff
#print axioms GateAKernels.LaurentNormalForm.ofEquiv
#print axioms GateAKernels.LaurentNormalForm.ofEquiv_symm_of
#print axioms GateAKernels.LaurentNormalForm.coords
#print axioms GateAKernels.LaurentNormalForm.coords_apply
#print axioms GateAKernels.LaurentNormalForm.coords_of
#print axioms GateAKernels.LaurentNormalForm.coords_injective
#print axioms GateAKernels.LaurentNormalForm.coords_mem_nullSeq
#print axioms GateAKernels.LaurentNormalForm.coords_mk_truncSeq
#print axioms GateAKernels.LaurentNormalForm.nullEquiv
#print axioms GateAKernels.LaurentNormalForm.nullEquiv_apply_coe
#print axioms GateAKernels.LaurentNormalForm.AHat
#print axioms GateAKernels.LaurentNormalForm.normalFormHat
#print axioms GateAKernels.LaurentNormalForm.normalFormHat_of
#print axioms GateAKernels.LaurentNormalForm.laurentHat
#print axioms GateAKernels.LaurentNormalForm.laurentHat_apply
#print axioms GateAKernels.LaurentNormalForm.laurentHat_of
#print axioms GateAKernels.LaurentNormalForm.laurentHat_injective
#print axioms GateAKernels.LaurentNormalForm.range_laurentHat
#print axioms GateAKernels.LaurentNormalForm.exists_laurentHat_eq_Q_mul_theta
#print axioms GateAKernels.LaurentNormalForm.isUnit_of_theta_mem_range
#print axioms GateAKernels.LaurentNormalForm.laurentHatK
#print axioms GateAKernels.LaurentNormalForm.laurentHatK_injective
