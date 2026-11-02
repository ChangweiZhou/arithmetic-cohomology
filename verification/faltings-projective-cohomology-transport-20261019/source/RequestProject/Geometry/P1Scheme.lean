module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The projective line `ℙ¹_R = Proj R[X₀, X₁]` and its standard affine charts (ring level)

We use Mathlib's actual `Proj` construction:

* `P1Grading R` is the grading of `R[X₀,X₁] = MvPolynomial (Fin 2) R` by total degree,
* `P1Proj R := Proj (P1Grading R)` is the projective line as a scheme,
* the standard homogeneous opens are `U₀ = D₊(X₀)`, `U₁ = D₊(X₁)`.

Mathlib identifies `Γ(D₊(f), 𝒪)` with the homogeneous localization `Away (P1Grading R) f`
(`Proj.basicOpenIsoAway`).  In this file we construct **explicit ring isomorphisms**

* `chartEquiv 0 1 : Away (P1Grading R) X₀ ≃+* R[x]`, with `X₁/X₀ ↦ x`,
* `chartEquiv 1 0 : Away (P1Grading R) X₁ ≃+* R[y]`, with `X₀/X₁ ↦ y`,
* `overlapEquiv : Away (P1Grading R) (X₀X₁) ≃+* R[x,x⁻¹]` (Laurent polynomials),

together with inverse proofs (they are `RingEquiv`s), and prove that the two localisation maps
`awayMap` (the restriction maps of `𝒪` from `D₊(X₀)` and `D₊(X₁)` to `D₊(X₀X₁)`) become

* `f(x) ↦ f(x)` (`overlapEquiv_awayMap_left`), and
* `g(y) ↦ g(x⁻¹)` (`overlapEquiv_awayMap_right`), i.e. the transition `y ↦ x⁻¹`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace ArithCoh.P1Geom

universe u

variable (R : Type u) [CommRing R]

/-- The standard `ℕ`-grading of `R[X₀,X₁]` by total degree. -/
abbrev P1Grading : ℕ → Submodule R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

instance P1Grading.gradedAlgebra : GradedAlgebra (P1Grading R) := MvPolynomial.gradedAlgebra

/-- **The projective line** `ℙ¹_R := Proj R[X₀, X₁]`, as an actual scheme (Mathlib's `Proj`). -/
abbrev P1Proj : Scheme.{u} := Proj (P1Grading R)

variable {R}

/-- Shorthand for the homogeneous coordinates. -/
abbrev Xc (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i

lemma Xc_mem (i : Fin 2) : Xc (R := R) i ∈ P1Grading R 1 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X R i)

lemma Xc_mem' (i : Fin 2) : Xc (R := R) i ∈ P1Grading R (1 • 1) := by
  simpa using Xc_mem (R := R) i

lemma mem_grading_zero_iff (b : MvPolynomial (Fin 2) R) :
    b ∈ P1Grading R 0 ↔ b = C (coeff 0 b) := by
  rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C]

/-- Constants `R → (degree-0 part)`. -/
def constZero : R →+* P1Grading R 0 where
  toFun r := ⟨C r, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ r)⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' r s := Subtype.ext (map_mul C r s)
  map_zero' := Subtype.ext (map_zero C)
  map_add' r s := Subtype.ext (map_add C r s)

/-- Constants in a homogeneous localization. -/
def cst (f : MvPolynomial (Fin 2) R) : R →+* Away (P1Grading R) f :=
  (algebraMap (P1Grading R 0) (Away (P1Grading R) f)).comp constZero

lemma val_cst (f : MvPolynomial (Fin 2) R) (r : R) :
    (cst f r).val = Localization.mk (C r) 1 := rfl

/-- The chart coordinate `X_j / X_i ∈ Away (X_i)`. -/
def chartVar (i j : Fin 2) : Away (P1Grading R) (Xc i) :=
  Away.mk (P1Grading R) (Xc_mem i) 1 (Xc j) (Xc_mem' j)

lemma val_chartVar (i j : Fin 2) :
    (chartVar (R := R) i j).val = Localization.mk (Xc j) ⟨Xc i ^ 1, by use 1⟩ := rfl

/-- `R[t] → Away(X_i)`, `t ↦ X_j/X_i`. -/
def chartToAway (i j : Fin 2) : Polynomial R →+* Away (P1Grading R) (Xc i) :=
  Polynomial.eval₂RingHom (cst (Xc i)) (chartVar i j)

/-- Dehomogenisation `X_i ↦ 1`, `X_j ↦ t`. -/
def dehom (i : Fin 2) : MvPolynomial (Fin 2) R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun k => if k = i then 1 else Polynomial.X)

lemma dehom_Xi (i : Fin 2) : dehom (R := R) i (Xc i) = 1 := by simp [dehom]

lemma dehom_Xj {i j : Fin 2} (hij : i ≠ j) : dehom (R := R) i (Xc j) = Polynomial.X := by
  simp [dehom, Ne.symm hij]

lemma dehom_C (i : Fin 2) (r : R) : dehom i (C r) = Polynomial.C r := by simp [dehom]

/-- `Away(X_i) → R[t]`: dehomogenise numerator and denominator. -/
def awayToChart (i : Fin 2) : Away (P1Grading R) (Xc i) →+* Polynomial R :=
  (IsLocalization.Away.lift (Xc i) (S := Localization.Away (Xc (R := R) i))
    (g := dehom i) (by rw [dehom_Xi]; exact isUnit_one)).comp
    (algebraMap (Away (P1Grading R) (Xc i)) (Localization.Away (Xc i)))

lemma awayToChart_mk (i : Fin 2) (a : MvPolynomial (Fin 2) R) (n : ℕ)
    (hn : Xc i ^ n ∈ Submonoid.powers (Xc (R := R) i)) (z : Away (P1Grading R) (Xc i))
    (hz : z.val = Localization.mk a ⟨Xc i ^ n, hn⟩) :
    awayToChart i z = dehom i a := by
  simp only [awayToChart, RingHom.coe_comp, Function.comp_apply]
  rw [HomogeneousLocalization.algebraMap_apply, hz, Localization.mk_eq_mk',
    IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [dehom_Xi]

lemma awayToChart_chartToAway {i j : Fin 2} (hij : i ≠ j) (p : Polynomial R) :
    awayToChart i (chartToAway i j p) = p := by
  have : (awayToChart i).comp (chartToAway (R := R) i j) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, chartToAway,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.id_apply]
      rw [awayToChart_mk i (C r) 0 ⟨0, by simp⟩ _ (by rw [val_cst]; congr 1)]
      exact dehom_C i r
    · simp only [RingHom.coe_comp, Function.comp_apply, chartToAway,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.id_apply]
      rw [awayToChart_mk i (Xc j) 1 ⟨1, rfl⟩ _ (val_chartVar i j), dehom_Xj hij]
  exact congrArg (fun φ => φ p) this

lemma chartToAway_injective {i j : Fin 2} (hij : i ≠ j) :
    Function.Injective (chartToAway (R := R) i j) :=
  Function.LeftInverse.injective (awayToChart_chartToAway hij)

lemma univ_fin_two {i j : Fin 2} (hij : i ≠ j) : (Finset.univ : Finset (Fin 2)) = {i, j} := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

lemma chartToAway_surjective {i j : Fin 2} (hij : i ≠ j) :
    Function.Surjective (chartToAway (R := R) i j) := by
  let S : Subalgebra (P1Grading R 0) (Away (P1Grading R) (Xc i)) :=
    { carrier := Set.range (chartToAway i j)
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      algebraMap_mem' := by
        intro b
        refine ⟨Polynomial.C (coeff 0 (b : MvPolynomial (Fin 2) R)), ?_⟩
        simp only [chartToAway, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, cst,
          RingHom.coe_comp, Function.comp_apply]
        congr 1
        exact Subtype.ext ((mem_grading_zero_iff _).1 b.2).symm }
  have hadj : Algebra.adjoin (P1Grading R 0) (Set.range (Xc (R := R))) = ⊤ := by
    refine eq_top_iff.2 fun p _ => ?_
    clear ‹p ∈ ⊤›
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _
        (⟨C a, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ a)⟩ : P1Grading R 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)
  have htop := Away.adjoin_mk_prod_pow_eq_top (𝒜 := P1Grading R) (Xc_mem i) (Fin 2) Xc hadj
    (fun _ => 1) (fun k => Xc_mem k)
  have hle : ⊤ ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨Polynomial.X ^ ai j, ?_⟩
    simp only [chartToAway, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
    apply HomogeneousLocalization.val_injective
    rw [val_pow, val_chartVar, Away.val_mk, Localization.mk_pow, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [smul_eq_mul, mul_one, univ_fin_two hij] at hai
    rw [Finset.sum_pair hij] at hai
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, univ_fin_two hij,
      Finset.prod_pair hij, ← hai]
    ring
  intro z
  exact hle (Set.mem_univ z)

/-- **The standard chart ring isomorphism** `Γ(D₊(X_i), 𝒪) = Away(X_i) ≃+* R[t]`,
`X_j/X_i ↦ t`. -/
def chartEquiv (i j : Fin 2) (hij : i ≠ j) : Away (P1Grading R) (Xc i) ≃+* Polynomial R :=
  (RingEquiv.ofBijective (chartToAway (R := R) i j) ⟨chartToAway_injective hij,
    chartToAway_surjective hij⟩).symm

lemma chartEquiv_symm_apply {i j : Fin 2} (hij : i ≠ j) (p : Polynomial R) :
    (chartEquiv i j hij).symm p = chartToAway i j p := rfl

lemma chartEquiv_apply {i j : Fin 2} (hij : i ≠ j) (z : Away (P1Grading R) (Xc i)) :
    chartEquiv i j hij z = awayToChart i z := by
  obtain ⟨p, rfl⟩ := chartToAway_surjective hij z
  rw [← chartEquiv_symm_apply hij, RingEquiv.apply_symm_apply, chartEquiv_symm_apply,
    awayToChart_chartToAway hij]

@[simp] lemma chartEquiv_chartVar {i j : Fin 2} (hij : i ≠ j) :
    chartEquiv i j hij (chartVar (R := R) i j) = Polynomial.X := by
  have : (chartEquiv (R := R) i j hij).symm Polynomial.X = chartVar (R := R) i j := by
    simp [chartEquiv_symm_apply, chartToAway]
  rw [← this, RingEquiv.apply_symm_apply]

@[simp] lemma chartEquiv_cst {i j : Fin 2} (hij : i ≠ j) (r : R) :
    chartEquiv i j hij (cst (Xc i) r) = Polynomial.C r := by
  have : (chartEquiv (R := R) i j hij).symm (Polynomial.C r) = cst (Xc i) r := by
    simp [chartEquiv_symm_apply, chartToAway]
  rw [← this, RingEquiv.apply_symm_apply]

lemma adjoin_Xc_eq_top :
    Algebra.adjoin (P1Grading R 0) (Set.range (Xc (R := R))) = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨C a, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ a)⟩ : P1Grading R 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)

/-! ### The overlap `D₊(X₀X₁)` -/

/-- The product `X₀ X₁`, with `D₊(X₀X₁) = D₊(X₀) ∩ D₊(X₁)`. -/
abbrev Xprod : MvPolynomial (Fin 2) R := Xc 0 * Xc 1

lemma Xprod_mem : Xprod (R := R) ∈ P1Grading R (1 + 1) :=
  SetLike.mul_mem_graded (Xc_mem 0) (Xc_mem 1)

/-- The localisation map `Away(X₀) → Away(X₀X₁)` (restriction `D₊(X₀) ⊇ D₊(X₀X₁)`). -/
abbrev resLeft : Away (P1Grading R) (Xc 0) →+* Away (P1Grading R) (Xprod (R := R)) :=
  awayMap (P1Grading R) (Xc_mem 1) rfl

/-- The localisation map `Away(X₁) → Away(X₀X₁)` (restriction `D₊(X₁) ⊇ D₊(X₀X₁)`). -/
abbrev resRight : Away (P1Grading R) (Xc 1) →+* Away (P1Grading R) (Xprod (R := R)) :=
  awayMap (P1Grading R) (Xc_mem 0) (mul_comm _ _)

lemma zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide
lemma one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

lemma chartEquiv_isLocalizationElem :
    chartEquiv 0 1 zero_ne_one_fin2 (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1)) =
      Polynomial.X := by
  rw [chartEquiv_apply, awayToChart_mk 0 (Xc 1 ^ 1) 1 ⟨1, rfl⟩ _ rfl, pow_one,
    dehom_Xj zero_ne_one_fin2]

lemma overlap_H :
    (Submonoid.powers (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1))).map
      (chartEquiv 0 1 zero_ne_one_fin2).toMonoidHom = Submonoid.powers Polynomial.X := by
  rw [Submonoid.map_powers]
  congr 1
  exact chartEquiv_isLocalizationElem

/-- **The overlap ring isomorphism** `Γ(D₊(X₀X₁), 𝒪) = Away(X₀X₁) ≃+* R[x, x⁻¹]`, obtained from
`Away(X₀X₁) = Away(X₀)[(X₁/X₀)⁻¹]` (Mathlib's `Away.isLocalization_mul`) and
`R[x,x⁻¹] = R[x][x⁻¹]` (`LaurentPolynomial.isLocalization`). -/
def overlapEquiv : Away (P1Grading R) (Xprod (R := R)) ≃+* LaurentPolynomial R :=
  letI := (resLeft (R := R)).toAlgebra
  haveI := Away.isLocalization_mul (Xc_mem (R := R) 0) (Xc_mem 1) rfl one_ne_zero
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers
      (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1)))
    (T := Submonoid.powers Polynomial.X) _ _ (chartEquiv 0 1 zero_ne_one_fin2) overlap_H

/-- **Restriction from `U₀`**: `f(x) ↦ f(x)`. -/
theorem overlapEquiv_resLeft (z : Away (P1Grading R) (Xc 0)) :
    overlapEquiv (resLeft z) =
      Polynomial.toLaurent (chartEquiv 0 1 zero_ne_one_fin2 z) := by
  letI := (resLeft (R := R)).toAlgebra
  haveI := Away.isLocalization_mul (Xc_mem (R := R) 0) (Xc_mem 1) rfl one_ne_zero
  exact IsLocalization.ringEquivOfRingEquiv_eq overlap_H z

lemma resRight_cst (r : R) : resRight (cst (Xc 1) r) = resLeft (cst (Xc 0) r) := by
  show awayMap _ _ _ (fromZeroRingHom _ _ (constZero r)) =
    awayMap _ _ _ (fromZeroRingHom _ _ (constZero r))
  rw [awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]

lemma resRight_chartVar_mul :
    resRight (chartVar (R := R) 1 0) * resLeft (chartVar 0 1) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [chartVar, awayMap_mk, val_mul, Away.val_mk, val_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]; ring⟩

/-- **Restriction from `U₁`**: `g(y) ↦ g(x⁻¹)` — the transition `y = x⁻¹`. -/
theorem overlapEquiv_resRight (z : Away (P1Grading R) (Xc 1)) :
    overlapEquiv (resRight z) =
      LaurentPolynomial.invert (Polynomial.toLaurent (chartEquiv 1 0 one_ne_zero_fin2 z)) := by
  obtain ⟨p, rfl⟩ := chartToAway_surjective one_ne_zero_fin2 z
  rw [← chartEquiv_symm_apply one_ne_zero_fin2, RingEquiv.apply_symm_apply]
  have key : (overlapEquiv (R := R)).toRingHom.comp (resRight.comp (chartToAway 1 0)) =
      (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, chartToAway, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        resRight_cst, overlapEquiv_resLeft, chartEquiv_cst, Polynomial.toLaurent_C,
        AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, LaurentPolynomial.invert_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, chartToAway, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        Polynomial.toLaurent_X, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
        LaurentPolynomial.invert_T]
      have h := congrArg overlapEquiv (resRight_chartVar_mul (R := R))
      rw [map_mul, map_one, overlapEquiv_resLeft, chartEquiv_chartVar,
        Polynomial.toLaurent_X] at h
      calc overlapEquiv (resRight (chartVar 1 0))
          = overlapEquiv (resRight (chartVar 1 0)) * (LaurentPolynomial.T 1 *
              LaurentPolynomial.T (-1)) := by
            rw [← LaurentPolynomial.T_add]; simp
        _ = LaurentPolynomial.T (-1) := by rw [← mul_assoc, h, one_mul]
  exact congrArg (fun φ => φ p) key

end ArithCoh.P1Geom
