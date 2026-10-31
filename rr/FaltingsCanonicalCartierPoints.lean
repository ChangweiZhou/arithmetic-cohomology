import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import RequestProject.Geometry.TwoChartGluing

/-! # Roadmap M2 (Lane K): points, stalks and the function field of an integral scheme

* `frrCanonicalGermK U h`: the germ `Γ(U) → K(X)` at the generic point; injective, compatible
  with restriction and with the stalk at every point of `U` (`frrCanonicalGermK_eq_stalk`).
* `frrCanonical_stalk_dim_eq_height`: on an affine chart the stalk dimension is the height.
* `frrCanonical_codimOne_specializes_eq`: two codimension-one points with `p ⤳ y` are equal.
* `frrCanonical_heightOne_point`: a height-one prime `Q` of `O_{X,x}` comes from a
  codimension-one point `y ⤳ x` such that `O_{X,y} ⊆ {r/s : s ∉ Q}` inside `K(X)`.
* `frrCanonical_finite_nonunit`: a nonzero rational function is a unit at all but finitely many
  codimension-one points of an affine open (locally Noetherian `X`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom

namespace ArithCoh.Faltings.CanonicalCartier
variable {X : Scheme.{0}} [IsIntegral X]

theorem frrCanonical_generic_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

variable (X) in
/-- The germ at the generic point, into the function field. -/
def frrCanonicalGermK (U : X.Opens) (hU : genericPoint X ∈ U) : Γ(X, U) →+* X.functionField :=
  (X.presheaf.germ U (genericPoint X) hU).hom

theorem frrCanonicalGermK_injective (U : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Injective (frrCanonicalGermK X U hU) :=
  germ_injective_of_isIntegral X (genericPoint X) hU

theorem frrCanonicalGermK_res {U W : X.Opens} (h : W ≤ U) (hW : genericPoint X ∈ W)
    (s : Γ(X, U)) :
    frrCanonicalGermK X W hW (resO h s) = frrCanonicalGermK X U (h hW) s :=
  X.presheaf.germ_res_apply (homOfLE h) _ hW s

theorem frrCanonicalGermK_eq_stalk {U : X.Opens} (hU : genericPoint X ∈ U) {y : X} (hy : y ∈ U)
    (s : Γ(X, U)) :
    frrCanonicalGermK X U hU s =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  change (X.presheaf.germ U (genericPoint X) hU).hom s =
    (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom
      ((X.presheaf.germ U y hy).hom s)
  rw [← CommRingCat.comp_apply, X.presheaf.germ_stalkSpecializes]

theorem frrCanonical_fromSpec_mem {U : X.Opens} (hU : IsAffineOpen U)
    (Q : PrimeSpectrum Γ(X, U)) : hU.fromSpec Q ∈ U := by
  change hU.fromSpec Q ∈ (U : Set X)
  rw [← hU.range_fromSpec]
  exact ⟨Q, rfl⟩

theorem frrCanonical_primeIdealOf_fromSpec {U : X.Opens} (hU : IsAffineOpen U)
    (Q : PrimeSpectrum Γ(X, U)) :
    hU.primeIdealOf ⟨hU.fromSpec Q, frrCanonical_fromSpec_mem hU Q⟩ = Q :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)

theorem frrCanonical_specializes_iff {U : X.Opens} (hU : IsAffineOpen U) {y z : X}
    (hy : y ∈ U) (hz : z ∈ U) :
    y ⤳ z ↔ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ≤ (hU.primeIdealOf ⟨z, hz⟩).asIdeal := by
  change _ ↔ hU.primeIdealOf ⟨y, hy⟩ ≤ hU.primeIdealOf ⟨z, hz⟩
  rw [PrimeSpectrum.le_iff_specializes, ← hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff,
    hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf]

theorem frrCanonical_stalk_dim_eq_height {U : X.Opens} (hU : IsAffineOpen U) (y : X)
    (hy : y ∈ U) :
    ringKrullDim (X.presheaf.stalk y) =
      ((hU.primeIdealOf ⟨y, hy⟩).asIdeal.height : WithBot ℕ∞) := by
  letI := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  letI := hU.isLocalization_stalk ⟨y, hy⟩
  exact IsLocalization.AtPrime.ringKrullDim_eq_height _ _

theorem frrCanonical_height_of_dim_one {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (h1 : ringKrullDim (X.presheaf.stalk y) = 1) :
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal.height = 1 := by
  rw [frrCanonical_stalk_dim_eq_height hU y hy] at h1
  exact_mod_cast h1

/-- Two codimension-one points, one specializing to the other, coincide. -/
theorem frrCanonical_codimOne_specializes_eq {p y : X}
    (hp : ringKrullDim (X.presheaf.stalk p) = 1) (hy : ringKrullDim (X.presheaf.stalk y) = 1)
    (h : p ⤳ y) : p = y := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : X.Opens) from trivial)
  have hpU : p ∈ U := h.mem_open U.isOpen hyU
  have hle := (frrCanonical_specializes_iff hU hpU hyU).mp h
  have hIp := frrCanonical_height_of_dim_one hU p hpU hp
  have hJp := frrCanonical_height_of_dim_one hU y hyU hy
  by_contra hne
  have hne' : (hU.primeIdealOf ⟨p, hpU⟩).asIdeal ≠ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro heq
    apply hne
    calc p = hU.fromSpec (hU.primeIdealOf ⟨p, hpU⟩) := (hU.fromSpec_primeIdealOf ⟨p, hpU⟩).symm
      _ = hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) := congrArg hU.fromSpec (PrimeSpectrum.ext heq)
      _ = y := hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  haveI : (hU.primeIdealOf ⟨p, hpU⟩).asIdeal.FiniteHeight :=
    ⟨Or.inr (by rw [hIp]; exact ENat.one_ne_top)⟩
  have hlt := Ideal.height_strict_mono_of_is_prime (lt_of_le_of_ne hle hne')
  rw [hIp, hJp] at hlt
  exact lt_irrefl _ hlt

/-- A height-one prime of a stalk comes from a codimension-one generalization. -/
theorem frrCanonical_heightOne_point {x : X} (Q : Ideal (X.presheaf.stalk x)) [Q.IsPrime]
    (hQ : Q.height = 1) :
    ∃ y : X, ringKrullDim (X.presheaf.stalk y) = 1 ∧ y ⤳ x ∧
      ∀ g : X.functionField,
        (∃ c : X.presheaf.stalk y, g = algebraMap (X.presheaf.stalk y) X.functionField c) →
        ∃ r s : X.presheaf.stalk x, s ∉ Q ∧
          g * algebraMap (X.presheaf.stalk x) X.functionField s =
            algebraMap (X.presheaf.stalk x) X.functionField r := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  letI locx := hU.isLocalization_stalk ⟨x, hxU⟩
  let P := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let Q' : Ideal Γ(X, U) := Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x))
  haveI : Q'.IsPrime := Ideal.comap_isPrime _ Q
  let Q'' : PrimeSpectrum Γ(X, U) := ⟨Q', inferInstance⟩
  let y := hU.fromSpec Q''
  have hyU : y ∈ U := frrCanonical_fromSpec_mem hU Q''
  have hprime : hU.primeIdealOf ⟨y, hyU⟩ = Q'' := frrCanonical_primeIdealOf_fromSpec hU Q''
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [frrCanonical_stalk_dim_eq_height hU y hyU, hprime]
    change ((Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x))).height : WithBot ℕ∞) = 1
    rw [IsLocalization.height_comap P.primeCompl Q, hQ]
    rfl
  · rw [frrCanonical_specializes_iff hU hyU hxU, hprime]
    change Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x)) ≤ P
    rw [← IsLocalization.AtPrime.comap_maximalIdeal (X.presheaf.stalk x) P]
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  · rintro g ⟨c, rfl⟩
    letI := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
    letI locy := hU.isLocalization_stalk ⟨y, hyU⟩
    obtain ⟨⟨r, t⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl c
    have ht : (t : Γ(X, U)) ∉ Q' := by
      have h3 : ∀ a : Γ(X, U), a ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal → a ∉ Q' := by
        intro a ha
        rw [hprime] at ha
        exact ha
      exact h3 t.1 t.2
    refine ⟨algebraMap Γ(X, U) (X.presheaf.stalk x) r,
      algebraMap Γ(X, U) (X.presheaf.stalk x) t, ht, ?_⟩
    haveI := functionField_isScalarTower X U ⟨y, hyU⟩
    haveI := functionField_isScalarTower X U ⟨x, hxU⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y) X.functionField (t : Γ(X, U)),
      IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y) X.functionField r,
      ← map_mul, IsLocalization.mk'_spec]

/-- **Finiteness of the polar/zero locus** on an affine open. -/
theorem frrCanonical_finite_nonunit [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U)
    (h : X.functionField) (hh : h ≠ 0) :
    Set.Finite {y : X | y ∈ U ∧ ringKrullDim (X.presheaf.stalk y) = 1 ∧
      ¬ ∃ u : (X.presheaf.stalk y)ˣ,
        h = algebraMap (X.presheaf.stalk y) X.functionField (u : X.presheaf.stalk y)} := by
  classical
  by_cases hne : Nonempty U
  swap
  · convert Set.finite_empty
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy
    exact absurd ⟨⟨y, hy⟩⟩ hne
  haveI := hne
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) h
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; exact hh (by simp)
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  let f : Ideal Γ(X, U) → X := fun I =>
    if hI : I.IsPrime then hU.fromSpec ⟨I, hI⟩ else genericPoint X
  apply ((Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(X, U) (Ideal.span {a * b})).image
    f).subset
  rintro y ⟨hyU, hy1, hynu⟩
  refine ⟨(hU.primeIdealOf ⟨y, hyU⟩).asIdeal, ?_, ?_⟩
  swap
  · simp only [f, dif_pos (hU.primeIdealOf ⟨y, hyU⟩).isPrime]
    exact hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  letI := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  letI locy := hU.isLocalization_stalk ⟨y, hyU⟩
  haveI := functionField_isScalarTower X U ⟨y, hyU⟩
  let Py := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  have hPy1 : Py.height = 1 := frrCanonical_height_of_dim_one hU y hyU hy1
  have habP : a * b ∈ Py := by
    by_contra habP
    have haP : a ∉ Py := fun ha => habP (Py.mul_mem_right b ha)
    have hbP : b ∉ Py := fun hb' => habP (Py.mul_mem_left a hb')
    have hua := IsLocalization.map_units (X.presheaf.stalk y) (⟨a, haP⟩ : Py.primeCompl)
    have hub := IsLocalization.map_units (X.presheaf.stalk y) (⟨b, hbP⟩ : Py.primeCompl)
    apply hynu
    refine ⟨hua.unit * hub.unit⁻¹, ?_⟩
    rw [Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec,
      IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y) X.functionField a,
      IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y) X.functionField b,
      div_eq_mul_inv]
  refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr habP⟩, ?_⟩
  rintro J ⟨hJp, hJle⟩ hJP
  by_contra hPJ
  have hlt : J < Py := lt_of_le_of_ne hJP (fun heq => hPJ (heq ▸ le_rfl))
  haveI := hJp
  have hJne : J ≠ ⊥ := by
    intro hJ
    have : a * b ∈ J := hJle (Ideal.mem_span_singleton_self _)
    rw [hJ] at this
    exact hab0 ((Submodule.mem_bot _).mp this)
  haveI : J.FiniteHeight := ⟨Or.inr (by
    have := Ideal.height_mono hJP
    rw [hPy1] at this
    exact ne_top_of_le_ne_top ENat.one_ne_top this)⟩
  have h1 := Ideal.height_strict_mono_of_is_prime hlt
  rw [hPy1, ENat.lt_one_iff_eq_zero, Ideal.height_eq_primeHeight, Ideal.primeHeight_eq_zero_iff,
    IsDomain.minimalPrimes_eq_singleton_bot] at h1
  exact hJne h1

end ArithCoh.Faltings.CanonicalCartier
