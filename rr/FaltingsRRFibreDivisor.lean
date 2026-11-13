import FaltingsIfacePairing
import FaltingsCanonicalCartierOrder
import FaltingsRRPublicNames

/-! # A01: full fibre divisors `F_𝔭 = div(ϖ_𝔭)` on the regular arithmetic surface (lane F, M12)

Faltings §2 (p. 390): for a finite place `v`, `F_v = p⁻¹(Spec k_v)` is the full fibre, as a
Weil divisor with multiplicities. Here it is built on our objects (`RR.Prime`, `RR.Divisor`):

* `actualRRConst C : 𝓞 K →+* K(X)` (constants), injective (`actualRRConst_injective`): the
  structure map is flat, so `O_K` acts without torsion on every affine ring.
* `actualRRFiniteOrdDivisor C hregular g : ArithCoh.Faltings.RR.Prime C →₀ ℤ`, the finite part `Σ_C ord_C(g)·C`
  of the divisor of a rational function `g` (orders `frrCanonicalOrdAt`); its support is finite
  (`actualRRFiniteOrd_support_finite`); it is additive (`_mul`, `_inv`, `_one`).
* `actualRRFibreDivisor C hregular 𝔭 : ArithCoh.Faltings.RR.Divisor C`: the components of `div(ϖ_𝔭)` over `𝔭`,
  for the fixed uniformizer `ϖ_𝔭 = actualRRFibreUniformizer 𝔭`.

Main statements:
* `actualRRFibreDivisor_apply`, `actualRRFibreDivisor_mult_pos`: the components `C_i` are
  exactly the codimension-one points over `𝔭`, with multiplicities `a_i = ord_{C_i}(ϖ_𝔭) ≥ 1`
  (`actualRRFibreDivisor_mem_support_iff`); all are vertical.
* `actualRRFibreDivisor_eq_of_uniformizer`: any other `π ∈ 𝔭 \ 𝔭²` gives the same divisor.
* `actualRRFiniteOrdDivisor_const_vertical`, `_const_horizontal`: for `x ∈ O_K \ 0` with
  `x ∈ 𝔭^k \ 𝔭^(k+1)`, `div(x)` equals `k · F_𝔭` on the primes over `𝔭`, and is `0` on the
  horizontal primes, i.e. `div(x) = Σ_𝔭 v_𝔭(x)·F_𝔭` (`F_p = div(ϖ_p)` in the paper's sense).
* d1: `actualRRFibreDivisor_pair_infiniteFibre`: `(F_𝔭, t·F_w) = 0` for every
  `ArakelovPairingSpec` (generic degree `0`), and the symmetric form.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField IsLocalRing
open ArithCoh.Curves ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Calculus
open IsDedekindDomain
open scoped Classical

namespace ArithCoh.Faltings.RR

/-! ### Dedekind algebra: removing the `𝔭`-part of an element -/

section Dedekind
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (𝔭 : HeightOneSpectrum R)

/-- `𝔭^n` is `𝔭`-primary: a factor outside `𝔭` can be cancelled. -/
theorem actualRRBase_mem_pow_of_mul {x t : R} (ht : t ∉ 𝔭.asIdeal) (n : ℕ)
    (h : x * t ∈ 𝔭.asIdeal ^ n) : x ∈ 𝔭.asIdeal ^ n := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem] at h ⊢
  rwa [map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr ht, mul_one] at h

/-- For `π ∈ 𝔭 \ 𝔭²` and `x ∈ 𝔭^k \ 𝔭^(k+1)`: `x·t = π^k·s` with `s, t ∉ 𝔭`. -/
theorem actualRRBase_factor {π x : R} (hπ : π ∈ 𝔭.asIdeal) (hπ2 : π ∉ 𝔭.asIdeal ^ 2)
    (k : ℕ) (hk : x ∈ 𝔭.asIdeal ^ k) (hk1 : x ∉ 𝔭.asIdeal ^ (k + 1)) :
    ∃ s t : R, s ∉ 𝔭.asIdeal ∧ t ∉ 𝔭.asIdeal ∧ x * t = π ^ k * s := by
  obtain ⟨I, hI⟩ : 𝔭.asIdeal ^ k ∣ Ideal.span {x} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hk)
  obtain ⟨J, hJ⟩ : 𝔭.asIdeal ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  have hJp : ¬ J ≤ 𝔭.asIdeal := by
    intro hle
    apply hπ2
    have : Ideal.span {π} ≤ 𝔭.asIdeal ^ 2 := by
      rw [hJ, pow_two]; exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  have hJk : ¬ J ^ k ≤ 𝔭.asIdeal := fun hle => hJp (𝔭.isPrime.le_of_pow_le hle)
  obtain ⟨t, htJ, ht⟩ := Set.not_subset.mp hJk
  have hxt : x * t ∈ Ideal.span {π ^ k} := by
    have h1 : x * t ∈ Ideal.span {x} * J ^ k :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) htJ
    have h2 : Ideal.span {x} * J ^ k = Ideal.span {π ^ k} * I := by
      rw [hI, ← Ideal.span_singleton_pow, hJ, mul_pow]; ring
    rw [h2] at h1
    exact Ideal.mul_le_right h1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hxt
  refine ⟨s, t, ?_, ht, by rw [← hs, mul_comm]⟩
  intro hsp
  apply hk1
  apply actualRRBase_mem_pow_of_mul 𝔭 ht
  rw [← hs, pow_succ, mul_comm s]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ k) hsp

end Dedekind

/-! ### Constants on the surface -/

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The constants `O_K → Γ(X, ⊤)` (pullback along the structure map). -/
def actualRRBaseConst : 𝓞 K →+* Γ(C.X, ⊤) :=
  (C.f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom

/-- `O_K → Γ(X, ⊤)` is injective: the structure map is flat and `X` is nonempty. -/
theorem actualRRBaseConst_injective [IsIntegral C.X] :
    Function.Injective (actualRRBaseConst C) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty C.X)
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have hflat : (C.f.appLE ⊤ U le_top).hom.Flat :=
    HasRingHomProperty.appLE @Flat C.f C.flat ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  letI := (C.f.appLE ⊤ U le_top).hom.toAlgebra
  haveI : Module.Flat Γ(Spec (CommRingCat.of (𝓞 K)), ⊤) Γ(C.X, U) := hflat
  haveI : Nontrivial Γ(C.X, U) := by
    haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
    infer_instance
  rw [injective_iff_map_eq_zero]
  intro a ha
  let b := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom a
  have hb : (C.f.appLE ⊤ U le_top).hom b = 0 := by
    have h1 : C.f.appLE ⊤ U le_top = C.f.appTop ≫ C.X.presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [h1, CommRingCat.comp_apply]
    change C.X.presheaf.map (homOfLE le_top).op (actualRRBaseConst C a) = 0
    rw [ha, map_zero]
  by_contra hne
  have hb0 : b ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom.hom h0
    simpa [b, ← CommRingCat.comp_apply] using this
  have hbnz : b ∈ nonZeroDivisors Γ(Spec (CommRingCat.of (𝓞 K)), ⊤) := by
    haveI : IsDomain Γ(Spec (CommRingCat.of (𝓞 K)), ⊤) :=
      Function.Injective.isDomain (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom.hom
        (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).commRingCatIsoToRingEquiv.injective
    exact mem_nonZeroDivisors_of_ne_zero hb0
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(C.X, U)) hbnz
  apply one_ne_zero (α := Γ(C.X, U))
  apply hreg
  show b • (1 : Γ(C.X, U)) = b • 0
  rw [smul_zero, Algebra.smul_def, mul_one]
  exact hb

/-- A constant is a unit at `y` iff it is not in the prime of `O_K` below `y`. -/
theorem actualRRBaseConst_isUnit_germ_iff (y : C.X) (b : 𝓞 K) :
    IsUnit (C.X.presheaf.germ ⊤ y trivial (actualRRBaseConst C b)) ↔
      b ∉ (C.f y).asIdeal := by
  rw [← Scheme.mem_basicOpen_top]
  change y ∈ C.X.basicOpen (C.f.appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv b)) ↔ _
  rw [← Scheme.preimage_basicOpen_top]
  change C.f y ∈ (Spec (CommRingCat.of (𝓞 K))).basicOpen
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv b) ↔ _
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

section Integral
variable [IsIntegral C.X]

/-- The constants as rational functions `O_K → K(X)`. -/
def actualRRConst : 𝓞 K →+* C.X.functionField :=
  (frrCanonicalGermK C.X ⊤ trivial).comp (actualRRBaseConst C)

theorem actualRRConst_injective : Function.Injective (actualRRConst C) :=
  (frrCanonicalGermK_injective ⊤ trivial).comp (actualRRBaseConst_injective C)

theorem actualRRConst_ne_zero {x : 𝓞 K} (hx : x ≠ 0) : actualRRConst C x ≠ 0 := by
  rw [← map_zero (actualRRConst C)]
  exact fun h => hx (actualRRConst_injective C h)

/-- A nonzero constant as a unit of `K(X)`. -/
def actualRRConstUnit (x : 𝓞 K) (hx : x ≠ 0) : C.X.functionFieldˣ :=
  Units.mk0 (actualRRConst C x) (actualRRConst_ne_zero C hx)

theorem actualRRConstUnit_mul (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) :
    actualRRConstUnit C (x * y) (mul_ne_zero hx hy) =
      actualRRConstUnit C x hx * actualRRConstUnit C y hy := by
  apply Units.ext
  simp only [actualRRConstUnit, Units.val_mk0, Units.val_mul, map_mul]

theorem actualRRConstUnit_pow (x : 𝓞 K) (hx : x ≠ 0) (k : ℕ) :
    actualRRConstUnit C (x ^ k) (pow_ne_zero k hx) = actualRRConstUnit C x hx ^ k := by
  apply Units.ext
  simp only [actualRRConstUnit, Units.val_mk0, Units.val_pow_eq_pow_val, map_pow]

theorem actualRRConst_eq_algebraMap (y : C.X) (b : 𝓞 K) :
    actualRRConst C b = algebraMap (C.X.presheaf.stalk y) C.X.functionField
      (C.X.presheaf.germ ⊤ y trivial (actualRRBaseConst C b)) :=
  frrCanonicalGermK_eq_stalk (U := ⊤) trivial trivial _

/-! ### Orders on a DVR -/

section DVROrd
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]

/-- A nonzero non-unit of the DVR has order at least one. -/
theorem actualRR_one_le_ord_of_nonunit (f : Lˣ) (r : R) (hr : ¬ IsUnit r)
    (hf : (f : L) = algebraMap R L r) :
    1 ≤ Multiplicative.toAdd (frrCanonicalOrd R L f) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact f.ne_zero (by rw [hf, map_zero])
  have hϖ := frrCanonicalUniformizer_irreducible R
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
  rw [frrCanonicalOrd_apply, frrCanonicalOrdFun_eq f hϖ u (n : ℤ)
    (by rw [hf, hu, map_mul, map_pow, zpow_natCast])]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    apply hr
    rw [hu, hn, pow_zero, mul_one]
    exact u.isUnit
  · exact_mod_cast hn

end DVROrd

variable (hregular : ∀ y : C.X,
    ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))

/-- A constant outside the prime below `y` has order `0` at `y`. -/
theorem actualRRConstOrd_eq_zero (p : ArithCoh.Faltings.RR.Prime C) (b : 𝓞 K) (hb : b ≠ 0)
    (hbp : b ∉ (C.f p.1).asIdeal) :
    frrCanonicalOrdAt C hregular p.1 p.2 (actualRRConstUnit C b hb) = 0 := by
  rw [frrCanonicalOrdAt_eq_zero_iff]
  refine ⟨((actualRRBaseConst_isUnit_germ_iff C p.1 b).mpr hbp).unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact actualRRConst_eq_algebraMap C p.1 b

/-- A nonzero constant in the prime below `y` has order at least one at `y`. -/
theorem actualRRConstOrd_pos (p : ArithCoh.Faltings.RR.Prime C) (b : 𝓞 K) (hb : b ≠ 0)
    (hbp : b ∈ (C.f p.1).asIdeal) :
    1 ≤ frrCanonicalOrdAt C hregular p.1 p.2 (actualRRConstUnit C b hb) := by
  haveI := frrCanonical_stalk_dvr C hregular p.1 p.2
  unfold frrCanonicalOrdAt
  exact actualRR_one_le_ord_of_nonunit _ _
    (fun h => (actualRRBaseConst_isUnit_germ_iff C p.1 b).mp h hbp)
    (actualRRConst_eq_algebraMap C p.1 b)

/-! ### The finite divisor of a rational function -/

/-- Finite support of `p ↦ ord_p(g)`. -/
theorem actualRRFiniteOrd_support_finite (g : C.X.functionFieldˣ) :
    (Function.support (fun p : ArithCoh.Faltings.RR.Prime C => frrCanonicalOrdAt C hregular p.1 p.2 g)).Finite := by
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI : CompactSpace C.X := by
    letI : IsProper C.f := C.proper
    exact (quasiCompact_iff_compactSpace C.f).mp inferInstance
  choose U haff hxU _ using fun x : C.X =>
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set C.X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let N : C.X → Set C.X := fun x => {y : C.X | y ∈ U x ∧
    ringKrullDim (C.X.presheaf.stalk y) = 1 ∧
    ¬ ∃ u : (C.X.presheaf.stalk y)ˣ,
      (g : C.X.functionField) =
        algebraMap (C.X.presheaf.stalk y) C.X.functionField (u : C.X.presheaf.stalk y)}
  have hN : (⋃ x ∈ t, N x).Finite :=
    t.finite_toSet.biUnion (fun x _ => frrCanonical_finite_nonunit (haff x) _ g.ne_zero)
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  apply hN.subset
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hxt, hpx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p.1))
  refine Set.mem_iUnion₂.mpr ⟨x, hxt, hpx, p.2, ?_⟩
  intro hu
  exact hp ((frrCanonicalOrdAt_eq_zero_iff p.2 g).mpr hu)

/-- The finite part `Σ_C ord_C(g)·C` of the divisor of a rational function. -/
def actualRRFiniteOrdDivisor (g : C.X.functionFieldˣ) : ArithCoh.Faltings.RR.Prime C →₀ ℤ :=
  Finsupp.ofSupportFinite (fun p : ArithCoh.Faltings.RR.Prime C => frrCanonicalOrdAt C hregular p.1 p.2 g)
    (actualRRFiniteOrd_support_finite C hregular g)

@[simp] theorem actualRRFiniteOrdDivisor_apply (g : C.X.functionFieldˣ) (p : ArithCoh.Faltings.RR.Prime C) :
    actualRRFiniteOrdDivisor C hregular g p = frrCanonicalOrdAt C hregular p.1 p.2 g := rfl

theorem actualRRFiniteOrdDivisor_mul (g h : C.X.functionFieldˣ) :
    actualRRFiniteOrdDivisor C hregular (g * h) =
      actualRRFiniteOrdDivisor C hregular g + actualRRFiniteOrdDivisor C hregular h := by
  ext p
  simp only [actualRRFiniteOrdDivisor_apply, Finsupp.add_apply, frrCanonicalOrdAt_mul]

theorem actualRRFiniteOrdDivisor_inv (g : C.X.functionFieldˣ) :
    actualRRFiniteOrdDivisor C hregular g⁻¹ = - actualRRFiniteOrdDivisor C hregular g := by
  ext p
  simp only [actualRRFiniteOrdDivisor_apply, Finsupp.neg_apply, frrCanonicalOrdAt_inv]

theorem actualRRFiniteOrdDivisor_one :
    actualRRFiniteOrdDivisor C hregular 1 = 0 := by
  ext p
  have h := frrCanonicalOrdAt_mul (hregular := hregular) p.2 (1 : C.X.functionFieldˣ) 1
  rw [mul_one] at h
  simp only [actualRRFiniteOrdDivisor_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

/-! ### Divisors of constants -/

/-- The divisor of a constant vanishes at every horizontal prime. -/
theorem actualRRFiniteOrdDivisor_const_horizontal (x : 𝓞 K) (hx : x ≠ 0) (p : ArithCoh.Faltings.RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) :
    actualRRFiniteOrdDivisor C hregular (actualRRConstUnit C x hx) p = 0 := by
  rw [actualRRFiniteOrdDivisor_apply]
  exact actualRRConstOrd_eq_zero C hregular p x hx (by rw [hp, Ideal.mem_bot]; exact hx)

/-- Over `𝔭`, the order of a constant is `v_𝔭(x)` times the order of any `π ∈ 𝔭 \ 𝔭²`. -/
theorem actualRRConstOrd_eq_mul (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ArithCoh.Faltings.RR.Prime C)
    (hp : (C.f p.1).asIdeal = 𝔭.asIdeal) {π x : 𝓞 K} (hπ0 : π ≠ 0)
    (hπ : π ∈ 𝔭.asIdeal) (hπ2 : π ∉ 𝔭.asIdeal ^ 2) (hx : x ≠ 0) (k : ℕ)
    (hk : x ∈ 𝔭.asIdeal ^ k) (hk1 : x ∉ 𝔭.asIdeal ^ (k + 1)) :
    frrCanonicalOrdAt C hregular p.1 p.2 (actualRRConstUnit C x hx) =
      k * frrCanonicalOrdAt C hregular p.1 p.2 (actualRRConstUnit C π hπ0) := by
  obtain ⟨s, t, hs, ht, hxt⟩ := actualRRBase_factor 𝔭 hπ hπ2 k hk hk1
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (Ideal.zero_mem _)
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (Ideal.zero_mem _)
  have hU : actualRRConstUnit C (x * t) (mul_ne_zero hx ht0) =
      actualRRConstUnit C (π ^ k * s) (mul_ne_zero (pow_ne_zero k hπ0) hs0) := by
    apply Units.ext; simp only [actualRRConstUnit, Units.val_mk0, hxt]
  have h := congrArg (frrCanonicalOrdAt C hregular p.1 p.2) hU
  rw [actualRRConstUnit_mul C x t hx ht0, actualRRConstUnit_mul C (π ^ k) s (pow_ne_zero k hπ0) hs0,
    actualRRConstUnit_pow C π hπ0 k,
    frrCanonicalOrdAt_mul, frrCanonicalOrdAt_mul,
    actualRRConstOrd_eq_zero C hregular p t ht0 (by rw [hp]; exact ht),
    actualRRConstOrd_eq_zero C hregular p s hs0 (by rw [hp]; exact hs),
    ← zpow_natCast, frrCanonicalOrdAt_zpow] at h
  simpa using h

/-! ### The full fibre divisor -/

/-- The fixed uniformizer `ϖ_𝔭 ∈ O_K`: `v_𝔭(ϖ_𝔭) = 1`. -/
def actualRRFibreUniformizer (𝔭 : HeightOneSpectrum (𝓞 K)) : 𝓞 K :=
  𝔭.intValuation_exists_uniformizer.choose

theorem actualRRFibreUniformizer_mem (𝔭 : HeightOneSpectrum (𝓞 K)) :
    actualRRFibreUniformizer 𝔭 ∈ 𝔭.asIdeal := by
  have h := 𝔭.intValuation_exists_uniformizer.choose_spec
  rw [← pow_one 𝔭.asIdeal, ← HeightOneSpectrum.intValuation_le_pow_iff_mem]
  rw [actualRRFibreUniformizer, h]
  exact le_of_eq (by norm_num)

theorem actualRRFibreUniformizer_not_mem_sq (𝔭 : HeightOneSpectrum (𝓞 K)) :
    actualRRFibreUniformizer 𝔭 ∉ 𝔭.asIdeal ^ 2 := by
  have h := 𝔭.intValuation_exists_uniformizer.choose_spec
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, actualRRFibreUniformizer, h,
    WithZero.exp_le_exp]
  norm_num

theorem actualRRFibreUniformizer_ne_zero (𝔭 : HeightOneSpectrum (𝓞 K)) :
    actualRRFibreUniformizer 𝔭 ≠ 0 := by
  intro h
  apply actualRRFibreUniformizer_not_mem_sq 𝔭
  rw [h]; exact Ideal.zero_mem _

/-- The full fibre `F_𝔭` over a finite place `𝔭`: the part of `div(ϖ_𝔭)` over `𝔭`.
Its components are the codimension-one points over `𝔭`, with multiplicities
`a_C = ord_C(ϖ_𝔭)`; it has no infinite part. -/
def actualRRFibreDivisor (𝔭 : HeightOneSpectrum (𝓞 K)) : ArithCoh.Faltings.RR.Divisor C :=
  ((actualRRFiniteOrdDivisor C hregular (actualRRConstUnit C (actualRRFibreUniformizer 𝔭)
      (actualRRFibreUniformizer_ne_zero 𝔭))).filter
    (fun p => (C.f p.1).asIdeal = 𝔭.asIdeal), 0)

/-- The multiplicity of `C` in `F_𝔭`. -/
theorem actualRRFibreDivisor_apply (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ArithCoh.Faltings.RR.Prime C) :
    (actualRRFibreDivisor C hregular 𝔭).1 p =
      if (C.f p.1).asIdeal = 𝔭.asIdeal then
        frrCanonicalOrdAt C hregular p.1 p.2 (actualRRConstUnit C (actualRRFibreUniformizer 𝔭)
          (actualRRFibreUniformizer_ne_zero 𝔭))
      else 0 := by
  simp only [actualRRFibreDivisor, Finsupp.filter_apply, actualRRFiniteOrdDivisor_apply]

theorem actualRRFibreDivisor_infinite (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (actualRRFibreDivisor C hregular 𝔭).2 = 0 := rfl

/-- **Multiplicities are positive**: every prime over `𝔭` is a component, `a_C ≥ 1`. -/
theorem actualRRFibreDivisor_mult_pos (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ArithCoh.Faltings.RR.Prime C)
    (hp : (C.f p.1).asIdeal = 𝔭.asIdeal) :
    1 ≤ (actualRRFibreDivisor C hregular 𝔭).1 p := by
  rw [actualRRFibreDivisor_apply, if_pos hp]
  exact actualRRConstOrd_pos C hregular p _ _ (by rw [hp]; exact actualRRFibreUniformizer_mem 𝔭)

/-- **The components of `F_𝔭`** are exactly the codimension-one points over `𝔭`. -/
theorem actualRRFibreDivisor_mem_support_iff (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ArithCoh.Faltings.RR.Prime C) :
    p ∈ (actualRRFibreDivisor C hregular 𝔭).1.support ↔ (C.f p.1).asIdeal = 𝔭.asIdeal := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hp
    rw [actualRRFibreDivisor_apply, if_neg hp] at h
    exact h rfl
  · intro hp
    have := actualRRFibreDivisor_mult_pos C hregular 𝔭 p hp
    omega

include hregular in
/-- The set of components over `𝔭` is finite. -/
theorem actualRRFibre_components_finite (𝔭 : HeightOneSpectrum (𝓞 K)) :
    {p : ArithCoh.Faltings.RR.Prime C | (C.f p.1).asIdeal = 𝔭.asIdeal}.Finite := by
  apply (actualRRFibreDivisor C hregular 𝔭).1.support.finite_toSet.subset
  intro p hp
  exact (actualRRFibreDivisor_mem_support_iff C hregular 𝔭 p).mpr hp

/-- Every component of `F_𝔭` is vertical. -/
theorem actualRRFibreDivisor_vertical (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ArithCoh.Faltings.RR.Prime C)
    (hp : p ∈ (actualRRFibreDivisor C hregular 𝔭).1.support) :
    (C.f p.1).asIdeal ≠ ⊥ := by
  rw [(actualRRFibreDivisor_mem_support_iff C hregular 𝔭 p).mp hp]
  exact 𝔭.ne_bot

/-- **Independence of the uniformizer**: any `π ∈ 𝔭 \ 𝔭²` has the same multiplicities. -/
theorem actualRRFibreDivisor_eq_of_uniformizer (𝔭 : HeightOneSpectrum (𝓞 K)) {π : 𝓞 K}
    (hπ0 : π ≠ 0) (hπ : π ∈ 𝔭.asIdeal) (hπ2 : π ∉ 𝔭.asIdeal ^ 2) :
    actualRRFibreDivisor C hregular 𝔭 =
      ((actualRRFiniteOrdDivisor C hregular (actualRRConstUnit C π hπ0)).filter
        (fun p => (C.f p.1).asIdeal = 𝔭.asIdeal), 0) := by
  refine Prod.ext ?_ rfl
  ext p
  rw [actualRRFibreDivisor_apply, Finsupp.filter_apply, actualRRFiniteOrdDivisor_apply]
  split_ifs with hp
  · rw [actualRRConstOrd_eq_mul C hregular 𝔭 p hp (actualRRFibreUniformizer_ne_zero 𝔭)
      (actualRRFibreUniformizer_mem 𝔭) (actualRRFibreUniformizer_not_mem_sq 𝔭) hπ0 1
      (by rw [pow_one]; exact hπ) (by rw [one_add_one_eq_two]; exact hπ2)]
    simp
  · rfl

/-- **`div(x) = Σ_𝔭 v_𝔭(x)·F_𝔭` over `𝔭`**: for `x ∈ 𝔭^k \ 𝔭^(k+1)`, at every prime over `𝔭`
the divisor of the constant `x` is `k` times the multiplicity in `F_𝔭`. -/
theorem actualRRFiniteOrdDivisor_const_vertical (𝔭 : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K)
    (hx : x ≠ 0) (k : ℕ) (hk : x ∈ 𝔭.asIdeal ^ k) (hk1 : x ∉ 𝔭.asIdeal ^ (k + 1))
    (p : ArithCoh.Faltings.RR.Prime C) (hp : (C.f p.1).asIdeal = 𝔭.asIdeal) :
    actualRRFiniteOrdDivisor C hregular (actualRRConstUnit C x hx) p =
      k * (actualRRFibreDivisor C hregular 𝔭).1 p := by
  rw [actualRRFiniteOrdDivisor_apply, actualRRFibreDivisor_apply, if_pos hp]
  exact actualRRConstOrd_eq_mul C hregular 𝔭 p hp (actualRRFibreUniformizer_ne_zero 𝔭)
    (actualRRFibreUniformizer_mem 𝔭) (actualRRFibreUniformizer_not_mem_sq 𝔭) hx k hk hk1

/-! ### Pairing with the fibres at infinity (d1) -/

section Pairing
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Archimedean
variable (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance actualRRFibreDivisorTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- **`(F_𝔭, t·F_w) = 0`** for every Arakelov pairing (d1): `F_𝔭` has generic degree `0`. -/
theorem actualRRFibreDivisor_pair_infiniteFibre
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) (t : ℝ) :
    S.pair (actualRRFibreDivisor C hregular 𝔭) (infiniteFibre (ArithCoh.Faltings.RR.Prime C) (InfinitePlace K) w t)
      = 0 := by
  rw [S.fibre_right]
  apply mul_eq_zero_of_right
  unfold finiteGenericDegree
  apply Finset.sum_eq_zero
  intro p hp
  have hv := actualRRFibreDivisor_vertical C hregular 𝔭 p hp
  apply mul_eq_zero_of_right
  exact dif_neg hv

theorem actualRRFibreDivisor_pair_infiniteFibre_left
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) (t : ℝ) :
    S.pair (infiniteFibre (ArithCoh.Faltings.RR.Prime C) (InfinitePlace K) w t) (actualRRFibreDivisor C hregular 𝔭)
      = 0 := by
  rw [S.symm]
  exact actualRRFibreDivisor_pair_infiniteFibre C hregular hdim hSmooth P A hConnected S 𝔭 w t

/-- The same for the actual intersection `actualRRIntersection`. -/
theorem actualRRFibreDivisor_actualIntersection_infiniteFibre
    (𝔭 : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) (t : ℝ) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair
      (actualRRFibreDivisor C hregular 𝔭) (infiniteFibre (ArithCoh.Faltings.RR.Prime C) (InfinitePlace K) w t)
      = 0 :=
  actualRRFibreDivisor_pair_infiniteFibre C hregular hdim hSmooth P A hConnected
    (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected) 𝔭 w t

end Pairing

end Integral

end ArithCoh.Faltings.RR
