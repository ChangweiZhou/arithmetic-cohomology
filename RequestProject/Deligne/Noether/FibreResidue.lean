import RequestProject.Deligne.Noether.FibreMeet
import Mathlib.RingTheory.Jacobson.Ring

/-! # Finite residue fields at meeting points

* `curve_chart_finiteType_O`: chart rings of `C.X` are of finite type over `𝓞_K`.
* **`residue_finite_card_ge_two`**: `C.X` integral, stalk dimensions `≤ 2`, `p ≠ q` of
  codimension one specializing to `x`, `x` over a nonzero prime ⇒ `κ(x)` is finite with
  `#κ(x) ≥ 2` (so `log #κ(x) > 0`). `x` is closed (chart prime of height `2`, maximal), and
  Zariski's lemma over the finite field `𝓞_K / f(x)` gives finiteness.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom

namespace ArithCoh.Deligne.Noether
section Curve
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Chart rings are of finite type over `𝓞_K` (through the base action). -/
theorem curve_chart_finiteType_O {U : C.X.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType (𝓞 K) (ΓR (baseHom C.f) U) := by
  have h := curve_chart_finiteType C hU
  have heq : algebraMap (𝓞 K) (ΓR (baseHom C.f) U) =
      (C.f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom := by
    rfl
  have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom :=
    fun y => ⟨(Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom.hom y, by simp⟩
  rw [← RingHom.finiteType_algebraMap, heq]
  exact h.comp (RingHom.FiniteType.of_surjective _ hs)

/-- **Finite residue field at a meeting point.** `C.X` integral with stalk dimensions `≤ 2`;
`p ≠ q` of codimension one, both specializing to `x`, and `x` over a nonzero prime: the
residue field `κ(x)` is finite with at least two elements (`x` is closed: its chart prime has
height `2` and is maximal; Zariski's lemma over the finite field `𝓞_K / f(x)`). -/
theorem residue_finite_card_ge_two [IsIntegral C.X]
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (x p q : C.X)
    (hpx : p ⤳ x) (hqx : q ⤳ x) (hpq : p ≠ q)
    (hp1 : ringKrullDim (C.X.presheaf.stalk p) = 1)
    (hq1 : ringKrullDim (C.X.presheaf.stalk q) = 1) (hxv : (C.f x).asIdeal ≠ ⊥) :
    Finite (C.X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) ∧
      2 ≤ Nat.card (C.X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) := by
  haveI := curve_isLocallyNoetherian C
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : C.X.Opens) from trivial)
  have hpU : p ∈ U := hpx.mem_open U.2 hxU
  have hqU : q ∈ U := hqx.mem_open U.2 hxU
  have hb : ∀ (y : C.X) (hy : y ∈ U), (hU.primeIdealOf ⟨y, hy⟩).asIdeal.height ≤ 2 := by
    intro y hy
    have h := stalk_dim_eq_height hU ⟨y, hy⟩
    have h2 := hdim y
    rw [h] at h2
    exact (WithBot.coe_le_coe (a := _) (b := (2 : ℕ∞))).mp h2
  have hfin : ∀ (y : C.X) (hy : y ∈ U), (hU.primeIdealOf ⟨y, hy⟩).asIdeal.FiniteHeight :=
    fun y hy => ⟨Or.inr (ne_top_of_le_ne_top (by decide) (hb y hy))⟩
  have h1 : ∀ (y : C.X) (hy : y ∈ U), ringKrullDim (C.X.presheaf.stalk y) = 1 →
      (hU.primeIdealOf ⟨y, hy⟩).asIdeal.height = 1 := by
    intro y hy hy1
    have h := stalk_dim_eq_height hU ⟨y, hy⟩
    rw [hy1] at h
    exact_mod_cast h.symm
  have hinj : ∀ (a b : C.X) (ha : a ∈ U) (hb' : b ∈ U),
      (hU.primeIdealOf ⟨a, ha⟩).asIdeal = (hU.primeIdealOf ⟨b, hb'⟩).asIdeal → a = b := by
    intro a b ha hb' h
    have h3 := congrArg hU.fromSpec (PrimeSpectrum.ext h)
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h3
  let U' : C.X.affineOpens := ⟨U, hU⟩
  have hPx := chart_prime_le_of_specializes U' hpU hxU hpx
  have hQx := chart_prime_le_of_specializes U' hqU hxU hqx
  have hlt : (hU.primeIdealOf ⟨p, hpU⟩).asIdeal < (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    refine lt_of_le_of_ne hPx fun h => ?_
    have hpx' : p = x := hinj p x hpU hxU h
    subst hpx'
    have hlt' : (hU.primeIdealOf ⟨q, hqU⟩).asIdeal < (hU.primeIdealOf ⟨p, hpU⟩).asIdeal :=
      lt_of_le_of_ne hQx fun h' => hpq (hinj q p hqU hpU h').symm
    haveI := hfin q hqU
    have := Ideal.height_strict_mono_of_is_prime hlt'
    rw [h1 q hqU hq1, h1 p hpU hp1] at this
    exact lt_irrefl _ this
  have hx2 : 1 < (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.height := by
    haveI := hfin p hpU
    have := Ideal.height_strict_mono_of_is_prime hlt
    rwa [h1 p hpU hp1] at this
  have hmax : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsMaximal := by
    obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal _ (hU.primeIdealOf ⟨x, hxU⟩).isPrime.ne_top
    by_cases he : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal = M
    · rw [he]; exact hM
    exfalso
    let mM : PrimeSpectrum Γ(C.X, U) := ⟨M, hM.isPrime⟩
    have hmU : hU.fromSpec mM ∈ U := by
      show hU.fromSpec mM ∈ (U : Set C.X)
      rw [← hU.range_fromSpec]
      exact ⟨mM, rfl⟩
    have hpm : hU.primeIdealOf ⟨hU.fromSpec mM, hmU⟩ = mM :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
    have hbM := hb _ hmU
    rw [hpm] at hbM
    haveI := hfin x hxU
    have h3 := Ideal.height_strict_mono_of_is_prime (lt_of_le_of_ne hxM he)
    have h4 : (2 : ℕ∞) < M.height := lt_of_le_of_lt (Order.add_one_le_of_lt hx2) h3
    exact absurd hbM (not_le.mpr h4)
  letI := C.X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    (C.X.presheaf.stalk x)
  -- finiteness of `Γ(U) ⧸ 𝔪_x` over the finite field `𝓞_K ⧸ f(x)`
  let Ib : Ideal (ΓR (baseHom C.f) U) := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  haveI hIb : Ib.IsMaximal := hmax
  have hJ : Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) Ib = (C.f x).asIdeal := by
    have h := fromSpec_over C.f hU (hU.primeIdealOf ⟨x, hxU⟩)
    rw [hU.fromSpec_primeIdealOf] at h
    exact h.symm
  haveI hJmax : (Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) Ib).IsMaximal := by
    rw [hJ]
    exact Ideal.IsPrime.isMaximal (C.f x).isPrime hxv
  haveI := curve_chart_finiteType_O C hU
  haveI : Algebra.FiniteType (𝓞 K) (ΓR (baseHom C.f) U ⧸ Ib) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (𝓞 K) Ib) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType (𝓞 K ⧸ Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) Ib)
      (ΓR (baseHom C.f) U ⧸ Ib) :=
    Algebra.FiniteType.of_restrictScalars_finiteType (𝓞 K) _ _
  letI : Field (ΓR (baseHom C.f) U ⧸ Ib) := Ideal.Quotient.field Ib
  letI : Field (𝓞 K ⧸ Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) Ib) :=
    Ideal.Quotient.field _
  haveI := finite_of_finite_type_of_isJacobsonRing
    (𝓞 K ⧸ Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) Ib) (ΓR (baseHom C.f) U ⧸ Ib)
  haveI hfq : Finite (ΓR (baseHom C.f) U ⧸ Ib) :=
    Module.finite_of_finite (𝓞 K ⧸ Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) Ib)
  haveI hfk : Finite (C.X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) :=
    Finite.of_equiv _ e.toEquiv
  exact ⟨hfk, Finite.one_lt_card⟩

end Curve

end ArithCoh.Deligne.Noether
