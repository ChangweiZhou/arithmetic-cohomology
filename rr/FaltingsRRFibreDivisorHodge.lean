import FaltingsRRFibreDivisor
import FaltingsCanonicalCartierProof
import FaltingsHodgeFibre

/-! # A01 → M15: principal divisors, and the full-fibre input of the Hodge lane (lane F, M12)

* `actualRRDivisorSheaf_principal`: for every rational function `g`, `O(div g) ≅ O_X`
  (the Cartier/Weil comparison of `FaltingsCanonicalCartierProof`, run with the unit sheaf and
  the constant rational function `g`).
* `actualRRFiniteOrdDivisor_classPower`: if `𝔭^h = (π)` then `div(π) = h · F_𝔭` (no other
  fibre and no horizontal prime occurs). Such `h > 0` exists since the class group is finite.
* `actualRRFibre_restrictionDegree_zero`: the native restriction degree of `O(F_𝔭)` to every
  vertical component is `0`: `h · deg(O(F_𝔭)|_c) = deg(O(div π)|_c) = deg(O_X|_c) = 0`.
* `actualRRFibreHodgeInput C hregular hdim 𝔭 : FaltingsHodgeFullFibreInput C hregular hdim 𝔭`:
  the instance of M15's A01 stand-in, for every finite place, built from `actualRRFibreDivisor`
  (`actualRRFibreHodgeInput_fibre`: its fibre is `actualRRFibreDivisor`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField IsLocalRing
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **`O(div g) ≅ O_X`** for every rational function `g`. -/
theorem actualRRDivisorSheaf_principal (g : C.X.functionFieldˣ) :
    Nonempty (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim
      (actualRRFiniteOrdDivisor C hregular g, 0) ≅ SheafOfModules.unit C.X.ringCatSheaf) := by
  let n : ArithCoh.Faltings.RR.Prime C → ℤ := fun p => frrCanonicalOrdAt C hregular p.1 p.2 g
  let D : ArithCoh.Faltings.RR.Divisor C := (actualRRFiniteOrdDivisor C hregular g, 0)
  let S := D.1.support
  have hnS : ∀ p, p ∉ S → n p = 0 := fun p hp => Finsupp.notMem_support_iff.mp hp
  have hIp : ∀ (p : ArithCoh.Faltings.RR.Prime C) (x : C.X), ∃ W : C.X.Opens, x ∈ W ∧
      Nonempty (ModuleTrivialOn (immersionIdealSheaf (ArithCoh.Faltings.RR.primeImmersion C p)) W) :=
    fun p => ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
      (ArithCoh.Faltings.RR.primeNegative_locallyRankOne C hregular hdim p)
  choose Wp hxWp hBp using hIp
  let W' : C.X → C.X.Opens := fun x => S.inf (fun p => Wp p x)
  have hxW' : ∀ x, x ∈ W' x := fun x =>
    frrCanonical_mem_finset_inf S (fun p => Wp p x) x (fun p _ => hxWp p x)
  have hW'η : ∀ x, genericPoint C.X ∈ W' x := fun x => frrCanonical_generic_mem (hxW' x)
  let B0 : ∀ p ∈ S, ∀ x,
      ModuleTrivialOn (immersionIdealSheaf (ArithCoh.Faltings.RR.primeImmersion C p)) (W' x) :=
    fun p hp x => (hBp p x).some.mono (Finset.inf_le hp)
  have hkr : ∀ x, ∃ c : (C.X.presheaf.stalk x)ˣ,
      ((g * (∏ p ∈ S, frrCanonicalLocalEq C (hW'η x) S (fun p hp => B0 p hp x) p ^ n p)⁻¹ :
        C.X.functionFieldˣ) : C.X.functionField) =
        algebraMap (C.X.presheaf.stalk x) C.X.functionField (c : C.X.presheaf.stalk x) :=
    fun x => frrCanonical_krull_step hregular hdim x (hxW' x) (hW'η x) S
      (fun p hp => B0 p hp x) n hnS g (fun y hy _ => rfl)
  choose c hc using hkr
  choose V hVW hxV u hu using fun x => frrCanonical_spread_unit (hxW' x) (c x)
  have hVη : ∀ x, genericPoint C.X ∈ V x := fun x => frrCanonical_generic_mem (hxV x)
  have hcov : (⨆ x, V x) = ⊤ :=
    eq_top_iff.mpr (fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩)
  let B : ∀ p ∈ D.1.support, ∀ x,
      ModuleTrivialOn (immersionIdealSheaf (ArithCoh.Faltings.RR.primeImmersion C p)) (V x) :=
    fun p hp x => (B0 p hp x).mono (hVW x)
  have hRepD := frrCanonicalRep_divisorSheaf C hVη hcov hregular hdim D B
  have hRepL : FrrCanonicalRep V hVη (SheafOfModules.unit C.X.ringCatSheaf) (fun _ => g) := by
    refine frrCanonicalRep_of_frames hcov (fun i => unitFrame (V i)) _ (fun i j => ?_)
    rw [frrCanonicalCocGerm, unitFrameCocycle_transition, map_one, one_mul]
  obtain ⟨e⟩ := frrCanonicalRep_iso hRepD hRepL u (fun x => by
    have hφ : (∏ p ∈ D.1.support, frrCanonicalPrimeGenOn C hVη D.1.support B p x ^ D.1 p) =
        ∏ p ∈ S, frrCanonicalLocalEq C (hW'η x) S (fun p hp => B0 p hp x) p ^ n p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpS : p ∈ S := hp
      congr 1
      apply Units.ext
      simp only [frrCanonicalPrimeGenOn, frrCanonicalLocalEq, dif_pos hp, dif_pos hpS,
        frrCanonicalPrimeGen, Units.val_mk0]
      rw [show B p hp x = (B0 p hp x).mono (hVW x) from rfl, frrCanonicalIdealGen_mono,
        frrCanonicalGermK_res]
    have hux : frrCanonicalGermK C.X (V x) (hVη x) (u x : Γ(C.X, V x)) =
        ((g * (∏ p ∈ S, frrCanonicalLocalEq C (hW'η x) S (fun p hp => B0 p hp x) p ^ n p)⁻¹ :
          C.X.functionFieldˣ) : C.X.functionField) := by
      rw [frrCanonicalGermK_eq_stalk (hVη x) (hxV x), hu x, hc x]
    rw [hux, hφ, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one])
  exact ⟨e⟩

/-! ### `div(π) = h·F_𝔭` for a generator of a power of `𝔭` -/

/-- Some power `𝔭^h`, `h > 0`, is principal (the class group is finite). -/
theorem actualRRFibre_exists_classPower (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ (h : ℕ) (π : 𝓞 K), 0 < h ∧ Ideal.span {π} = 𝔭.asIdeal ^ h := by
  have h𝔭 : 𝔭.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot
  let x : (Ideal (𝓞 K))⁰ := ⟨𝔭.asIdeal, h𝔭⟩
  refine ⟨orderOf (ClassGroup.mk0 x), ?_⟩
  have hpow : ClassGroup.mk0 (x ^ orderOf (ClassGroup.mk0 x)) = 1 := by
    rw [map_pow, pow_orderOf_eq_one]
  rw [ClassGroup.mk0_eq_one_iff (x ^ orderOf (ClassGroup.mk0 x)).2] at hpow
  letI := hpow
  refine ⟨Submodule.IsPrincipal.generator
    ((x ^ orderOf (ClassGroup.mk0 x) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)), orderOf_pos _, ?_⟩
  rw [Ideal.span_singleton_generator]
  rfl

theorem actualRRFiniteOrdDivisor_classPower (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ℕ) (π : 𝓞 K)
    (hπ : Ideal.span {π} = 𝔭.asIdeal ^ h) (hπ0 : π ≠ 0) :
    actualRRFiniteOrdDivisor C hregular (actualRRConstUnit C π hπ0) =
      (h : ℤ) • (actualRRFibreDivisor C hregular 𝔭).1 := by
  ext q
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : (C.f q.1).asIdeal = 𝔭.asIdeal
  · have hk : π ∈ 𝔭.asIdeal ^ h := by rw [← hπ]; exact Ideal.mem_span_singleton_self π
    have hk1 : π ∉ 𝔭.asIdeal ^ (h + 1) := by
      intro hmem
      have hle : 𝔭.asIdeal ^ h ≤ 𝔭.asIdeal ^ h * 𝔭.asIdeal := by
        rw [← pow_succ, ← hπ, Ideal.span_singleton_le_iff_mem]; exact hmem
      have hdvd : 𝔭.asIdeal ^ h * 𝔭.asIdeal ∣ 𝔭.asIdeal ^ h * 1 := by
        rw [mul_one]; exact Ideal.dvd_iff_le.mpr hle
      have h1 : 𝔭.asIdeal ∣ 1 :=
        (mul_dvd_mul_iff_left (pow_ne_zero h 𝔭.ne_bot)).mp hdvd
      exact 𝔭.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h1))
    exact actualRRFiniteOrdDivisor_const_vertical C hregular 𝔭 π hπ0 h hk hk1 q hq
  · rw [actualRRFibreDivisor_apply, if_neg hq, mul_zero, actualRRFiniteOrdDivisor_apply]
    apply actualRRConstOrd_eq_zero
    intro hmem
    apply hq
    have hle : 𝔭.asIdeal ^ h ≤ (C.f q.1).asIdeal := by
      rw [← hπ, Ideal.span_singleton_le_iff_mem]; exact hmem
    have h𝔭q : 𝔭.asIdeal ≤ (C.f q.1).asIdeal := (C.f q.1).isPrime.le_of_pow_le hle
    exact ((𝔭.isMaximal.eq_of_le (C.f q.1).isPrime.ne_top h𝔭q)).symm

/-! ### The restriction degree of `O(F_𝔭)` to a vertical component -/

section Restriction
variable (c : ArithCoh.Faltings.RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥)

/-- The native restriction degree of `O(D)` to `c`, as the linear form of the prime degrees. -/
theorem actualRRNativeRestrictionDegree_divisorSheaf (D : ArithCoh.Faltings.RR.Divisor C) :
    actualRRNativeRestrictionDegree C c hc (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim D)
        (ArithCoh.Faltings.RR.divisorSheaf_locallyRankOne C hregular hdim D) =
      D.1.sum (fun q a => a * actualRRNativePrimeRestrictionDegree C c hc hregular hdim q) := by
  have h := actualRRNativeFiniteWordRestrictionDegree C c hc hregular hdim D.1 D.1.support.toList
  refine h.trans ?_
  rw [Finsupp.sum, ← Finset.sum_map_toList]

theorem actualRRFibre_restrictionDegree_zero (𝔭 : HeightOneSpectrum (𝓞 K)) :
    actualRRNativeRestrictionDegree C c hc
        (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim (actualRRFibreDivisor C hregular 𝔭))
        (ArithCoh.Faltings.RR.divisorSheaf_locallyRankOne C hregular hdim
          (actualRRFibreDivisor C hregular 𝔭)) = 0 := by
  obtain ⟨h, π, hh, hπ⟩ := actualRRFibre_exists_classPower 𝔭
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hπ
    exact pow_ne_zero h 𝔭.ne_bot hπ.symm
  obtain ⟨e⟩ := actualRRDivisorSheaf_principal C hregular hdim (actualRRConstUnit C π hπ0)
  have h0 := (actualRRNativeRestrictionDegree_iso C c hc _ _
    (ArithCoh.Faltings.RR.divisorSheaf_locallyRankOne C hregular hdim
      (actualRRFiniteOrdDivisor C hregular (actualRRConstUnit C π hπ0), 0)) _ e).trans
    (actualRRNativeRestrictionDegree_unit C c hc)
  rw [actualRRNativeRestrictionDegree_divisorSheaf] at h0 ⊢
  rw [actualRRFiniteOrdDivisor_classPower C hregular 𝔭 h π hπ hπ0] at h0
  rw [Finsupp.sum_smul_index' (fun q => by simp)] at h0
  simp only [smul_eq_mul, mul_assoc] at h0
  rw [Finsupp.sum, ← Finset.mul_sum] at h0
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [Finsupp.sum]
  exact (mul_eq_zero.mp h0).resolve_left hh'

end Restriction

/-! ### The instance of M15's stand-in `FaltingsHodgeFullFibreInput` -/

/-- `F_𝔭` written as `Σ_{c} a_c · c` with natural multiplicities. -/
theorem actualRRFibre_hodgeDivisor_eq (𝔭 : HeightOneSpectrum (𝓞 K)) :
    faltingsHodgeFibreDivisor C (actualRRFibreDivisor C hregular 𝔭).1.support
        (fun q => ((actualRRFibreDivisor C hregular 𝔭).1 q).toNat) =
      actualRRFibreDivisor C hregular 𝔭 := by
  refine Prod.ext ?_ rfl
  ext r
  simp only [faltingsHodgeFibreDivisor, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hr
  · have hr' := (actualRRFibreDivisor_mem_support_iff C hregular 𝔭 r).mp
      (Finsupp.mem_support_iff.mpr hr)
    have := actualRRFibreDivisor_mult_pos C hregular 𝔭 r hr'
    omega
  · push_neg at hr; exact hr.symm

/-- **A01 for M15**: the full fibre input at every finite place, from `actualRRFibreDivisor`. -/
def actualRRFibreHodgeInput (𝔭 : HeightOneSpectrum (𝓞 K)) :
    FaltingsHodgeFullFibreInput C hregular hdim 𝔭 where
  components := (actualRRFibreDivisor C hregular 𝔭).1.support
  mem_components := actualRRFibreDivisor_mem_support_iff C hregular 𝔭
  multiplicity := fun q => ((actualRRFibreDivisor C hregular 𝔭).1 q).toNat
  multiplicity_pos := by
    intro q hq
    have := actualRRFibreDivisor_mult_pos C hregular 𝔭 q
      ((actualRRFibreDivisor_mem_support_iff C hregular 𝔭 q).mp hq)
    omega
  restrictionDegree_zero := by
    intro q hq _
    rw [actualRRFibre_hodgeDivisor_eq]
    exact actualRRFibre_restrictionDegree_zero C hregular hdim q hq 𝔭

theorem actualRRFibreHodgeInput_fibre (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (actualRRFibreHodgeInput C hregular hdim 𝔭).fibre = actualRRFibreDivisor C hregular 𝔭 :=
  actualRRFibre_hodgeDivisor_eq C hregular 𝔭

end ArithCoh.Faltings.RR
