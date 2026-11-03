import RequestProject.Deligne.FRR.ZNormalSections
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.Field

/-! # Row Z15 `hdual` (R4)(G2), local part: the stalk at a horizontal point of an affine chart (worker wF1)

Mathlib + `ZNormalSections`. `X` integral, `W` affine with `η ∈ W`, `g = germ_η : Γ(W) → K(X)`, `S ⊆ Γ(W)` a submonoid
(the nonzero constants), `A ⊆ K(X)` with `A = {g s / g t : t ∈ S}` (`hA`; FRR: `Aᵢ = K·germ Γ(Vᵢ)`), `q ∈ W` with every
`t ∈ S` a unit at `q` (`hH`: `q` horizontal).
* `frrZ_germ_mem_A`, `frrZ_A_le_stalk` (`A ⊆ O_{X,q}`), `frrZPsi : A →+* O_{X,q}`, `frrZPsi_spec`, `frrZPsi_germ`;
* `frrZPrimeOf = A ∩ 𝔪_q` (prime), `frrZ_mem_primeIdealOf_iff` (`s ∈ p_q ↔ g s ∈ P_q`, `p_q = primeIdealOf q`);
* **`frrZ_stalk_isLocalization`**: `O_{X,q} = A_{P_q}` (through `frrZPsi`; from `IsAffineOpen.isLocalization_stalk`);
* **`frrZ_mem_stalk_iff`**: `O_{X,q} = {b/s : b, s ∈ A, s ∉ P_q}` inside `K(X)`;
* `frrZPrimeOf_ne_bot`: `P_q ≠ 0` when `dim O_{X,q} = 1`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {W : X.Opens} (hWa : IsAffineOpen W) (hW : genericPoint X ∈ W)
  (S : Submonoid Γ(X, W)) {K : Type} [Field K] [Algebra K X.functionField] (A : Subalgebra K X.functionField)
  (hA : ∀ z, z ∈ A ↔ ∃ s, ∃ t ∈ S, z * frrZGerm W hW t = frrZGerm W hW s)

include hA in
theorem frrZ_germ_mem_A (s : Γ(X, W)) : frrZGerm W hW s ∈ A :=
  (hA _).mpr ⟨s, 1, S.one_mem, by rw [map_one, mul_one]⟩

variable {q : X} (hq : q ∈ W) (hH : ∀ t ∈ S, IsUnit (X.presheaf.germ W q hq t))

include hA hH in
theorem frrZ_A_le_stalk {a : X.functionField} (ha : a ∈ A) :
    ∃ r : X.presheaf.stalk q, algebraMap _ X.functionField r = a := by
  obtain ⟨s, t, ht, hst⟩ := (hA a).mp ha
  obtain ⟨u, hu⟩ := hH t ht
  refine ⟨X.presheaf.germ W q hq s * ↑u⁻¹, ?_⟩
  rw [map_mul, ← frrZ_germ_eq_stalk hW hq, ← hst, frrZ_germ_eq_stalk hW hq, ← hu, mul_assoc, ← map_mul,
    Units.mul_inv, map_one, mul_one]

/-- The underlying map of `frrZPsi`. -/
def frrZPsiFun (a : A) : X.presheaf.stalk q := (frrZ_A_le_stalk hW S A hA hq hH a.2).choose

theorem frrZPsiFun_spec (a : A) : algebraMap _ X.functionField (frrZPsiFun hW S A hA hq hH a) = a :=
  (frrZ_A_le_stalk hW S A hA hq hH a.2).choose_spec

/-- `A → O_{X,q}` for `q` horizontal in `W` (`A ⊆ O_{X,q}` inside `K(X)`). -/
def frrZPsi : A →+* X.presheaf.stalk q where
  toFun := frrZPsiFun hW S A hA hq hH
  map_one' := IsFractionRing.injective (X.presheaf.stalk q) X.functionField (by
    rw [frrZPsiFun_spec, map_one]; rfl)
  map_mul' a b := IsFractionRing.injective (X.presheaf.stalk q) X.functionField (by
    rw [frrZPsiFun_spec, map_mul, frrZPsiFun_spec, frrZPsiFun_spec]; rfl)
  map_zero' := IsFractionRing.injective (X.presheaf.stalk q) X.functionField (by
    rw [frrZPsiFun_spec, map_zero]; rfl)
  map_add' a b := IsFractionRing.injective (X.presheaf.stalk q) X.functionField (by
    rw [frrZPsiFun_spec, map_add, frrZPsiFun_spec, frrZPsiFun_spec]; rfl)

theorem frrZPsi_spec (a : A) : algebraMap _ X.functionField (frrZPsi hW S A hA hq hH a) = a :=
  frrZPsiFun_spec hW S A hA hq hH a

theorem frrZPsi_germ (s : Γ(X, W)) :
    frrZPsi hW S A hA hq hH ⟨_, frrZ_germ_mem_A hW S A hA s⟩ = X.presheaf.germ W q hq s :=
  IsFractionRing.injective (X.presheaf.stalk q) X.functionField (by
    rw [frrZPsi_spec, ← frrZ_germ_eq_stalk hW hq])

/-- The prime `P_q = A ∩ 𝔪_q` of `A`. -/
def frrZPrimeOf : Ideal A := (IsLocalRing.maximalIdeal (X.presheaf.stalk q)).comap (frrZPsi hW S A hA hq hH)

instance frrZPrimeOf_isPrime : (frrZPrimeOf hW S A hA hq hH).IsPrime := Ideal.comap_isPrime _ _

theorem frrZ_mem_primeIdealOf_iff (s : Γ(X, W)) :
    s ∈ (hWa.primeIdealOf ⟨q, hq⟩).asIdeal ↔ (⟨_, frrZ_germ_mem_A hW S A hA s⟩ : A) ∈ frrZPrimeOf hW S A hA hq hH := by
  letI := X.presheaf.algebra_section_stalk ⟨q, hq⟩
  haveI := hWa.isLocalization_stalk ⟨q, hq⟩
  rw [frrZPrimeOf, Ideal.mem_comap, frrZPsi_germ]
  conv_lhs => rw [← IsLocalization.AtPrime.comap_maximalIdeal (X.presheaf.stalk q) (hWa.primeIdealOf ⟨q, hq⟩).asIdeal]
  rfl

include hWa in
/-- **`O_{X,q} = A_{P_q}`**: the stalk is the localization of `A` at `P_q` (through `frrZPsi`). -/
theorem frrZ_stalk_isLocalization :
    letI := (frrZPsi hW S A hA hq hH).toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk q) (frrZPrimeOf hW S A hA hq hH) := by
  letI := (frrZPsi hW S A hA hq hH).toAlgebra
  letI := X.presheaf.algebra_section_stalk ⟨q, hq⟩
  haveI := hWa.isLocalization_stalk ⟨q, hq⟩
  refine ⟨fun y => ?_, fun r => ?_, fun {a b} h => ⟨1, ?_⟩⟩
  · have hy : frrZPsi hW S A hA hq hH y ∉ IsLocalRing.maximalIdeal _ := y.2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hy
    exact hy
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (hWa.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl r
    have ht : (⟨_, frrZ_germ_mem_A hW S A hA (t : Γ(X, W))⟩ : A) ∉ frrZPrimeOf hW S A hA hq hH :=
      (frrZ_mem_primeIdealOf_iff hWa hW S A hA hq hH t).not.mp t.2
    refine ⟨(⟨_, frrZ_germ_mem_A hW S A hA s⟩, ⟨_, ht⟩), ?_⟩
    change _ * frrZPsi hW S A hA hq hH _ = frrZPsi hW S A hA hq hH _
    rw [frrZPsi_germ, frrZPsi_germ]
    exact IsLocalization.mk'_spec _ s t
  · have h' : frrZPsi hW S A hA hq hH a = frrZPsi hW S A hA hq hH b := h
    have := congrArg (algebraMap _ X.functionField) h'
    rw [frrZPsi_spec, frrZPsi_spec] at this
    rw [Subtype.ext this]

include hWa in
/-- **`O_{X,q} = {b/s : b, s ∈ A, s ∉ P_q}` inside `K(X)`.** -/
theorem frrZ_mem_stalk_iff (z : X.functionField) :
    (∃ r : X.presheaf.stalk q, algebraMap _ X.functionField r = z) ↔
      ∃ b s : A, s ∉ frrZPrimeOf hW S A hA hq hH ∧ z * s = b := by
  letI := (frrZPsi hW S A hA hq hH).toAlgebra
  haveI := frrZ_stalk_isLocalization hWa hW S A hA hq hH
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (frrZPrimeOf hW S A hA hq hH).primeCompl r
    refine ⟨b, s, s.2, ?_⟩
    rw [← frrZPsi_spec hW S A hA hq hH (s : A), ← frrZPsi_spec hW S A hA hq hH b, ← map_mul]
    congr 1
    exact IsLocalization.mk'_spec _ b s
  · rintro ⟨b, s, hs, h⟩
    have hu : IsUnit (frrZPsi hW S A hA hq hH s) := by
      have : frrZPsi hW S A hA hq hH s ∉ IsLocalRing.maximalIdeal _ := hs
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at this
    refine ⟨frrZPsi hW S A hA hq hH b * ↑hu.unit⁻¹, ?_⟩
    have h0 : algebraMap _ X.functionField (frrZPsi hW S A hA hq hH s) ≠ 0 := fun h0 =>
      hu.ne_zero (IsFractionRing.injective _ X.functionField (h0.trans (map_zero _).symm))
    rw [map_mul, frrZPsi_spec, ← h, ← frrZPsi_spec hW S A hA hq hH s, mul_assoc, ← map_mul,
      IsUnit.mul_val_inv, map_one, mul_one]

include hWa in
/-- `P_q ≠ 0` at a codimension-one point. -/
theorem frrZPrimeOf_ne_bot (hdim : ringKrullDim (X.presheaf.stalk q) = 1) :
    frrZPrimeOf hW S A hA hq hH ≠ ⊥ := by
  intro hbot
  have hm : IsLocalRing.maximalIdeal (X.presheaf.stalk q) ≠ ⊥ := fun h => by
    have := ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    rw [hdim] at this; exact one_ne_zero this
  obtain ⟨m, hmM, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  letI := (frrZPsi hW S A hA hq hH).toAlgebra
  haveI := frrZ_stalk_isLocalization hWa hW S A hA hq hH
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (frrZPrimeOf hW S A hA hq hH).primeCompl m
  have hbs' : m * frrZPsi hW S A hA hq hH s = frrZPsi hW S A hA hq hH b := hbs
  have hb : b ∈ frrZPrimeOf hW S A hA hq hH := by
    change frrZPsi hW S A hA hq hH b ∈ IsLocalRing.maximalIdeal _
    rw [← hbs']; exact Ideal.mul_mem_right _ _ hmM
  rw [hbot, Ideal.mem_bot] at hb
  rw [hb, map_zero] at hbs'
  have hu := IsLocalization.map_units (X.presheaf.stalk q) s
  exact hm0 ((hu.mul_left_eq_zero).mp hbs')


end ArithCoh.Deligne.FRR
