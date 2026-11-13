module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Lean.Elab.Tactic.NormCast
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.Ext

/-!
# The degree-`n` part `(A_f)_n` of a homogeneous localization, for every `n : ℤ`

Mathlib's `HomogeneousLocalization.Away 𝒜 f` is the degree-zero part `(A_f)_0` of the
localization `A_f = Localization.Away f` of an `ℕ`-graded ring `A`.  Mathlib has no
degree-`n` parts for `n ≠ 0`.  Here we construct, for `f ∈ 𝒜 d` with `0 < d` and **every**
`n : ℤ`, the actual degree-`n` part

  `AwayDeg hf hd n = { a / f^k | a ∈ 𝒜 m, m = n + k d }  ⊆  A_f`

as a `(A_f)_0`-submodule of `A_f`.  For `n < 0` this is a genuine set of fractions with
denominators of large degree (not a copy of the degree-zero module).

Main results:
* closure under addition / `(A_f)_0`-scalars (it is a `Submodule`), and the graded
  multiplication `(A_f)_n · (A_f)_m ⊆ (A_f)_{n+m}` (`AwayDeg.mul_mem`);
* `(A_f)_0` is exactly the image of Mathlib's `Away 𝒜 f` (`AwayDeg.mem_zero_iff`);
* functorial restriction `(A_f)_n → (A_{fg})_n` under further homogeneous localization
  (`awayDegMap`), semilinear over Mathlib's `HomogeneousLocalization.awayMap`
  (`awayDegMap_smul`), with identity/composition laws (`awayDegMap_id`, `awayDegMap_comp`);
* **free of rank one**: if `f = h * g` with `h ∈ 𝒜 1`, then `(A_f)_n` is free of rank one over
  `(A_f)_0` with frame `h^n`, the `n`-th power of the actual unit `h ∈ (A_f)ˣ`
  (`awayDegFrameEquiv`).  This covers `f = X_i` (`g = 1`) and every product of coordinates.
-/

@[expose] public section

noncomputable section

open HomogeneousLocalization

namespace ArithCoh.PN

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

/-- The element `f^k` of the submonoid of powers of `f`. -/
abbrev powSub (f : A) (k : ℕ) : Submonoid.powers f := ⟨f ^ k, k, rfl⟩

lemma powSub_mul (f : A) (k l : ℕ) : powSub f k * powSub f l = powSub f (k + l) :=
  Subtype.ext (pow_add f k l).symm

/-- **The degree-`n` part `(A_f)_n` of `A_f`**, as a module over `(A_f)_0 = Away 𝒜 f`:
fractions `a / f^k` with `a` homogeneous of degree `n + k d`. -/
def AwayDeg {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (n : ℤ) :
    Submodule (Away 𝒜 f) (Localization.Away f) where
  carrier := {x | ∃ (k m : ℕ) (a : A), a ∈ 𝒜 m ∧ (m : ℤ) = n + k * d ∧
    x = Localization.mk a (powSub f k)}
  add_mem' := by
    rintro x y ⟨k, m, a, ha, hm, rfl⟩ ⟨l, m', b, hb, hm', rfl⟩
    refine ⟨k + l, k • d + m', f ^ k * b + f ^ l * a,
      add_mem (SetLike.mul_mem_graded (SetLike.pow_mem_graded k hf) hb) ?_, ?_, ?_⟩
    · have e : l • d + m = k • d + m' := by simp only [nsmul_eq_mul, Nat.cast_id]; zify; linarith
      exact e ▸ SetLike.mul_mem_graded (SetLike.pow_mem_graded l hf) ha
    · simp only [nsmul_eq_mul, Nat.cast_id]; push_cast; linarith
    · rw [Localization.add_mk, powSub_mul]
  zero_mem' := by
    refine ⟨n.natAbs, (n + n.natAbs * d).toNat, 0, zero_mem _, ?_, (Localization.mk_zero _).symm⟩
    have : (0 : ℤ) ≤ n + n.natAbs * d := by
      have h1 : (n.natAbs : ℤ) ≤ n.natAbs * d := le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast hd)
      have h2 : -n ≤ (n.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs n
      linarith
    exact Int.toNat_of_nonneg this
  smul_mem' := by
    rintro z x ⟨k, m, a, ha, hm, rfl⟩
    obtain ⟨j, c, hc, rfl⟩ := Away.mk_surjective 𝒜 hf z
    refine ⟨j + k, j • d + m, c * a, SetLike.mul_mem_graded hc ha, ?_, ?_⟩
    · simp only [nsmul_eq_mul, Nat.cast_id]; push_cast; linarith
    · rw [Algebra.smul_def, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
        Localization.mk_mul, powSub_mul]

variable {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)

lemma AwayDeg.mk_mem {n : ℤ} {k m : ℕ} {a : A} (ha : a ∈ 𝒜 m) (hm : (m : ℤ) = n + k * d) :
    Localization.mk a (powSub f k) ∈ AwayDeg hf hd n := ⟨k, m, a, ha, hm, rfl⟩

/-- **Graded multiplication**: `(A_f)_n · (A_f)_m ⊆ (A_f)_{n+m}`. -/
theorem AwayDeg.mul_mem {n n' : ℤ} {x y : Localization.Away f} (hx : x ∈ AwayDeg hf hd n)
    (hy : y ∈ AwayDeg hf hd n') : x * y ∈ AwayDeg hf hd (n + n') := by
  obtain ⟨k, m, a, ha, hm, rfl⟩ := hx
  obtain ⟨l, m', b, hb, hm', rfl⟩ := hy
  refine ⟨k + l, m + m', a * b, SetLike.mul_mem_graded ha hb, by push_cast; linarith, ?_⟩
  rw [Localization.mk_mul, powSub_mul]

lemma powSub_zero (f : A) : powSub f 0 = 1 := Subtype.ext (pow_zero f)

lemma AwayDeg.one_mem : (1 : Localization.Away f) ∈ AwayDeg hf hd 0 := by
  have := AwayDeg.mk_mem hf hd (n := 0) (k := 0) (m := 0) (SetLike.GradedOne.one_mem) (by simp)
  rwa [powSub_zero, Localization.mk_one] at this

/-- **`(A_f)_0` is exactly (the image of) Mathlib's homogeneous localization `Away 𝒜 f`.** -/
theorem AwayDeg.mem_zero_iff (x : Localization.Away f) :
    x ∈ AwayDeg hf hd 0 ↔ ∃ z : Away 𝒜 f, z.val = x := by
  constructor
  · rintro ⟨k, m, a, ha, hm, rfl⟩
    have hm' : m = k • d := by
      rw [smul_eq_mul]; exact_mod_cast (by linarith : (m : ℤ) = k * d)
    subst hm'
    exact ⟨Away.mk 𝒜 hf k a ha, by simp⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨j, c, hc, rfl⟩ := Away.mk_surjective 𝒜 hf z
    exact ⟨j, j • d, c, hc, by simp, by simp⟩

/-- A homogeneous element of degree `m`, localized, lies in degree `m`. -/
lemma AwayDeg.algebraMap_mem {m : ℕ} {a : A} (ha : a ∈ 𝒜 m) :
    algebraMap A (Localization.Away f) a ∈ AwayDeg hf hd m := by
  have := AwayDeg.mk_mem hf hd (n := m) (k := 0) ha (by simp)
  rwa [powSub_zero, Localization.mk_one_eq_algebraMap] at this

/-! ### Free of rank one: the frame `h^n` -/

section Frame

variable {h g : A} (hh : h ∈ 𝒜 1) (hg : g ∈ 𝒜 (d - 1)) (hfhg : f = h * g)

include hfhg in
lemma isUnit_frame : IsUnit (algebraMap A (Localization.Away f) h) :=
  isUnit_of_dvd_unit (map_dvd _ ⟨g, hfhg⟩) (IsLocalization.Away.algebraMap_isUnit f)

/-- The actual unit `h ∈ (A_f)ˣ` (when `h ∣ f`). -/
def frameUnit : (Localization.Away f)ˣ := (isUnit_frame hfhg).unit

lemma frameUnit_val : (frameUnit hfhg : Localization.Away f) = algebraMap A _ h := rfl

/-- The inverse of the frame unit is `g / f`. -/
lemma frameUnit_inv_val :
    ((frameUnit hfhg)⁻¹ : (Localization.Away f)ˣ) = Localization.mk g (powSub f 1) := by
  rw [Units.inv_eq_of_mul_eq_one_left]
  rw [frameUnit_val, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [hfhg, mul_comm]⟩

include hh hd in
lemma frameUnit_mem_one : ((frameUnit hfhg : (Localization.Away f)ˣ) : Localization.Away f) ∈
    AwayDeg hf hd 1 := by
  rw [frameUnit_val]
  exact_mod_cast AwayDeg.algebraMap_mem hf hd hh

include hg in
lemma frameUnit_inv_mem : (((frameUnit hfhg)⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) ∈
    AwayDeg hf hd (-1) := by
  rw [frameUnit_inv_val]
  refine AwayDeg.mk_mem hf hd hg ?_
  push_cast
  rw [Nat.cast_sub (by omega)]
  ring

include hh hg in
/-- **The frame `h^n` (a power of the actual unit `h ∈ (A_f)ˣ`, using `h⁻¹ = g/f` when `n < 0`)
lies in degree `n`.** -/
theorem frameUnit_zpow_mem (n : ℤ) :
    (((frameUnit hfhg) ^ n : (Localization.Away f)ˣ) : Localization.Away f) ∈ AwayDeg hf hd n := by
  induction n using Int.induction_on with
  | zero => simpa using AwayDeg.one_mem hf hd
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul]
    exact AwayDeg.mul_mem hf hd ih (frameUnit_mem_one hf hd hh hfhg)
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, sub_eq_add_neg]
    exact AwayDeg.mul_mem hf hd ih (frameUnit_inv_mem hf hd hg hfhg)

/-- Multiplication by the frame `h^n`: `(A_f)_0 → (A_f)_n`, `z ↦ z · h^n`. -/
def awayDegFrameMap (n : ℤ) : Away 𝒜 f →ₗ[Away 𝒜 f] AwayDeg hf hd n where
  toFun z := ⟨z.val * ((frameUnit hfhg ^ n : (Localization.Away f)ˣ) : Localization.Away f), by
    have := (AwayDeg hf hd n).smul_mem z (frameUnit_zpow_mem hf hd hh hg hfhg n)
    rwa [Algebra.smul_def, HomogeneousLocalization.algebraMap_apply] at this⟩
  map_add' z w := Subtype.ext (by simp [add_mul])
  map_smul' z w := Subtype.ext (by simp [Algebra.smul_def, mul_assoc])

lemma awayDegFrameMap_val (n : ℤ) (z : Away 𝒜 f) :
    (awayDegFrameMap hf hd hh hg hfhg n z : Localization.Away f) =
      z.val * ((frameUnit hfhg ^ n : (Localization.Away f)ˣ) : Localization.Away f) := rfl

lemma awayDegFrameMap_bijective (n : ℤ) :
    Function.Bijective (awayDegFrameMap hf hd hh hg hfhg n) := by
  constructor
  · intro z w hzw
    have := congrArg Subtype.val hzw
    simp only [awayDegFrameMap_val] at this
    exact val_injective _ ((Units.mul_left_inj _).1 this)
  · rintro ⟨x, hx⟩
    have hx0 : x * (((frameUnit hfhg) ^ (-n) : (Localization.Away f)ˣ) : Localization.Away f) ∈
        AwayDeg hf hd 0 := by
      simpa using AwayDeg.mul_mem hf hd hx (frameUnit_zpow_mem hf hd hh hg hfhg (-n))
    obtain ⟨z, hz⟩ := (AwayDeg.mem_zero_iff hf hd _).1 hx0
    refine ⟨z, Subtype.ext ?_⟩
    rw [awayDegFrameMap_val, hz, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, mul_one]

/-- **`(A_f)_n` is free of rank one over `(A_f)_0`** with frame `h^n`
(here `f = h g`, `h ∈ 𝒜 1`; e.g. `f = X_i`, `h = X_i`, `g = 1`). -/
def awayDegFrameEquiv (n : ℤ) : Away 𝒜 f ≃ₗ[Away 𝒜 f] AwayDeg hf hd n :=
  LinearEquiv.ofBijective (awayDegFrameMap hf hd hh hg hfhg n)
    (awayDegFrameMap_bijective hf hd hh hg hfhg n)

@[simp] lemma awayDegFrameEquiv_val (n : ℤ) (z : Away 𝒜 f) :
    (awayDegFrameEquiv hf hd hh hg hfhg n z : Localization.Away f) =
      z.val * ((frameUnit hfhg ^ n : (Localization.Away f)ˣ) : Localization.Away f) := rfl

end Frame

/-! ### Functorial restriction under further homogeneous localization -/

section Restriction

/-- The localization map `A_f → A_x` for `f ∣ x` (Mathlib's `Localization.awayLift`). -/
def locMap {f x : A} (hdvd : f ∣ x) : Localization.Away f →+* Localization.Away x :=
  Localization.awayLift (algebraMap A _) f
    (isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit x))

@[simp] lemma locMap_algebraMap {f x : A} (hdvd : f ∣ x) (a : A) :
    locMap hdvd (algebraMap A _ a) = algebraMap A _ a :=
  IsLocalization.lift_eq _ _

/-- Functoriality: `A_f → A_x → A_y` equals `A_f → A_y`. -/
theorem locMap_comp {f x y : A} (h1 : f ∣ x) (h2 : x ∣ y) :
    (locMap h2).comp (locMap h1) = locMap (h1.trans h2) :=
  IsLocalization.ringHom_ext (Submonoid.powers f) (by ext a; simp)

theorem locMap_self {f : A} : locMap (dvd_refl f) = RingHom.id _ :=
  IsLocalization.ringHom_ext (Submonoid.powers f) (by ext a; simp)

lemma locMap_mk {f x : A} (hdvd : f ∣ x) (a : A) (k : ℕ) :
    locMap hdvd (Localization.mk a (powSub f k)) * algebraMap A _ f ^ k = algebraMap A _ a := by
  have : Localization.mk a (powSub f k) * algebraMap A (Localization.Away f) f ^ k =
      algebraMap A _ a := by
    rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have := congrArg (locMap hdvd) this
  simpa using this

/-- Mathlib's `awayMap` is `locMap` on underlying fractions. -/
lemma val_awayMap_eq_locMap {e : ℕ} {g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g) (z : Away 𝒜 f) :
    (awayMap 𝒜 hg hx z).val = locMap ⟨g, hx⟩ z.val := val_awayMap 𝒜 hg hx z

variable {e : ℕ} {g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g)

omit hd in
include hf hg hx in
lemma mul_mem_x : x ∈ 𝒜 (d + e) := hx ▸ SetLike.mul_mem_graded hf hg

include hg in
/-- `locMap` sends degree `n` to degree `n`. -/
lemma locMap_mem {n : ℤ} {y : Localization.Away f} (hy : y ∈ AwayDeg hf hd n) :
    locMap ⟨g, hx⟩ y ∈ AwayDeg (mul_mem_x hf hg hx) (by omega) n := by
  obtain ⟨k, m, a, ha, hm, rfl⟩ := hy
  have key : locMap ⟨g, hx⟩ (Localization.mk a (powSub f k)) =
      Localization.mk (a * g ^ k) (powSub x k) := by
    have hu : IsUnit (algebraMap A (Localization.Away x) f ^ k) :=
      (isUnit_of_dvd_unit (map_dvd _ ⟨g, hx⟩) (IsLocalization.Away.algebraMap_isUnit x)).pow k
    apply hu.mul_left_injective
    simp only
    rw [locMap_mk, ← map_pow, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp [hx, mul_pow]; ring⟩
  rw [key]
  refine AwayDeg.mk_mem _ _ (SetLike.mul_mem_graded ha (SetLike.pow_mem_graded k hg)) ?_
  simp only [smul_eq_mul]; push_cast; linarith

/-- **Restriction `(A_f)_n → (A_{fg})_n` under further homogeneous localization.** -/
def awayDegMap (n : ℤ) : AwayDeg hf hd n →+ AwayDeg (mul_mem_x hf hg hx) (by omega) n where
  toFun y := ⟨locMap ⟨g, hx⟩ y, locMap_mem hf hd hg hx y.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp] lemma awayDegMap_val (n : ℤ) (y : AwayDeg hf hd n) :
    (awayDegMap hf hd hg hx n y : Localization.Away x) = locMap ⟨g, hx⟩ y := rfl

/-- **The restriction is semilinear over Mathlib's `awayMap : (A_f)_0 → (A_{fg})_0`.** -/
theorem awayDegMap_smul (n : ℤ) (z : Away 𝒜 f) (y : AwayDeg hf hd n) :
    awayDegMap hf hd hg hx n (z • y) = awayMap 𝒜 hg hx z • awayDegMap hf hd hg hx n y := by
  apply Subtype.ext
  simp only [awayDegMap_val, Submodule.coe_smul, Algebra.smul_def,
    HomogeneousLocalization.algebraMap_apply, map_mul, val_awayMap_eq_locMap]

/-- Identity law for the restriction maps (for `g = 1`). -/
theorem awayDegMap_one (n : ℤ) (y : AwayDeg hf hd n) :
    (awayDegMap hf hd (SetLike.GradedOne.one_mem) (mul_one f).symm n y : Localization.Away f) =
      y := by
  simp only [awayDegMap_val]
  rw [show (⟨1, (mul_one f).symm⟩ : f ∣ f) = dvd_refl f from rfl, locMap_self]
  rfl

end Restriction

/-- Composition law for the restriction maps: `(A_f)_n → (A_{fg})_n → (A_{fgg'})_n` is the
direct restriction. -/
theorem awayDegMap_comp {f : A} {d e e' : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) {g g' x y : A}
    (hg : g ∈ 𝒜 e) (hx : x = f * g) (hg' : g' ∈ 𝒜 e') (hy : y = x * g') (n : ℤ)
    (s : AwayDeg hf hd n) :
    (awayDegMap (mul_mem_x hf hg hx) (by omega) hg' hy n (awayDegMap hf hd hg hx n s) :
        Localization.Away y) =
      locMap (⟨g * g', by rw [hy, hx, mul_assoc]⟩ : f ∣ y) s := by
  simp only [awayDegMap_val]
  rw [← RingHom.comp_apply, locMap_comp]

end ArithCoh.PN
