import RequestProject.Deligne.FRR.ZKAffinePlaces
import RequestProject.Deligne.FRR.ZKPlaceDVR
import Mathlib.RingTheory.KrullDimension.PID

/-! # Row Z15 `hdual` (R4)(G2): the places of an affine chart are `HeightOneSpectrum A` (worker wF1)

Setting of `ZKAffinePlaces`, `H` a predicate equivalent on `W` to "every `t ∈ S` is a unit" (FRR: `(C.f q).asIdeal = ⊥`),
`g t ≠ 0` for `t ∈ S`, `A` Dedekind.
* `frrZChartPts H = {q : dim O_{X,q} = 1 | H q ∧ q ∈ W}`, `frrZChartPlace : q ↦ A ∩ 𝔪_q`;
* `frrZChartPlace_injective` (`p_q` determines `q`: `IsAffineOpen.fromSpec_primeIdealOf`), `frrZ_const_isUnit_A`,
  `frrZChartPlace_surjective` (a nonzero prime `v` of `A` is `P_q` for `q = fromSpec (g⁻¹ v)`: horizontal since constants
  are units of `A`, of codimension one since `O_{X,q} = A_v` is a DVR);
* **`frrZChartPlaceEquiv`** `: frrZChartPts H ≃ HeightOneSpectrum A`; `frrZChartPlace_mem_stalk_iff`
  (`O_{X,q} ∖ 0 = {ord_{P_q} ≥ 0}`), `frrZChartPlace_stalk_dvr`;
* **`frrZChartPlace_ord`**: every presentation `z = w ϖᵏ` in `O_{X,q}` has `zdOrd (π q) z = k` (`zd_ord_eq_of_dvr`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite IsDedekindDomain

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {W : X.Opens} (hWa : IsAffineOpen W) (hW : genericPoint X ∈ W)
  (S : Submonoid Γ(X, W)) {K : Type} [Field K] [Algebra K X.functionField] (A : Subalgebra K X.functionField)
  (hA : ∀ z, z ∈ A ↔ ∃ s, ∃ t ∈ S, z * frrZGerm W hW t = frrZGerm W hW s)
  (H : X → Prop) (hH : ∀ q (hq : q ∈ W), H q ↔ ∀ t ∈ S, IsUnit (X.presheaf.germ W q hq t))

/-- The places of the chart: codimension-one points `q ∈ W` with `H q` (horizontal). -/
abbrev frrZChartPts : Set {y : X // ringKrullDim (X.presheaf.stalk y) = 1} := {u | H u.1 ∧ u.1 ∈ W}

/-- `q ↦ P_q`. -/
def frrZChartPlace (u : frrZChartPts (W := W) H) : HeightOneSpectrum A where
  asIdeal := frrZPrimeOf hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1)
  isPrime := inferInstance
  ne_bot := frrZPrimeOf_ne_bot hWa hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1) u.1.2

include hWa in
theorem frrZChartPlace_injective : Function.Injective (frrZChartPlace hWa hW S A hA H hH) := by
  intro u u' h
  have hP := congrArg HeightOneSpectrum.asIdeal h
  have hp : hWa.primeIdealOf ⟨u.1.1, u.2.2⟩ = hWa.primeIdealOf ⟨u'.1.1, u'.2.2⟩ :=
    PrimeSpectrum.ext (Ideal.ext fun s => by
      rw [frrZ_mem_primeIdealOf_iff hWa hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1),
        frrZ_mem_primeIdealOf_iff hWa hW S A hA u'.2.2 ((hH _ u'.2.2).mp u'.2.1)]
      exact Iff.of_eq (congrArg (fun I : Ideal A => _ ∈ I) hP))
  have := congrArg hWa.fromSpec hp
  rw [hWa.fromSpec_primeIdealOf, hWa.fromSpec_primeIdealOf] at this
  exact Subtype.ext (Subtype.ext this)

variable (hS0 : ∀ t ∈ S, frrZGerm W hW t ≠ 0)

include hA hS0 in
/-- Constants `t ∈ S` are units of `A`. -/
theorem frrZ_const_isUnit_A {t : Γ(X, W)} (ht : t ∈ S) :
    IsUnit ((frrZGerm W hW).codRestrict A (frrZ_germ_mem_A hW S A hA) t) := by
  have hinv : (frrZGerm W hW t)⁻¹ ∈ A :=
    (hA _).mpr ⟨1, t, ht, by rw [map_one, inv_mul_cancel₀ (hS0 t ht)]⟩
  exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : A) (Subtype.ext (mul_inv_cancel₀ (hS0 t ht)))

include hWa hS0 in
theorem frrZChartPlace_surjective [IsDedekindDomain A] :
    Function.Surjective (frrZChartPlace hWa hW S A hA H hH) := by
  intro v
  let gA := (frrZGerm W hW).codRestrict A (frrZ_germ_mem_A hW S A hA)
  let y : PrimeSpectrum Γ(X, W) := ⟨v.asIdeal.comap gA, Ideal.comap_isPrime _ _⟩
  have hq : hWa.fromSpec y ∈ W := by
    have : hWa.fromSpec y ∈ Set.range hWa.fromSpec := ⟨y, rfl⟩
    rwa [hWa.range_fromSpec] at this
  set q := hWa.fromSpec y
  have hy : hWa.primeIdealOf ⟨q, hq⟩ = y :=
    hWa.fromSpec.isOpenEmbedding.injective (hWa.fromSpec_primeIdealOf ⟨q, hq⟩)
  have hor : ∀ t ∈ S, IsUnit (X.presheaf.germ W q hq t) := fun t ht => by
    letI := X.presheaf.algebra_section_stalk ⟨q, hq⟩
    haveI := hWa.isLocalization_stalk ⟨q, hq⟩
    have htp : t ∉ (hWa.primeIdealOf ⟨q, hq⟩).asIdeal := by
      rw [hy]; exact fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
        (frrZ_const_isUnit_A hW S A hA hS0 ht))
    exact IsLocalization.map_units (X.presheaf.stalk q) (⟨t, htp⟩ : (hWa.primeIdealOf ⟨q, hq⟩).asIdeal.primeCompl)
  have hP : frrZPrimeOf hW S A hA hq hor = v.asIdeal := by
    ext a
    obtain ⟨s, t, ht, hst⟩ := (hA a).mp a.2
    have hsa : gA s = a * gA t := Subtype.ext hst.symm
    have h1 := frrZ_mem_primeIdealOf_iff hWa hW S A hA hq hor s
    rw [hy] at h1
    change s ∈ v.asIdeal.comap gA ↔ gA s ∈ _ at h1
    rw [Ideal.mem_comap, hsa] at h1
    have hu := frrZ_const_isUnit_A hW S A hA hS0 ht
    rw [Ideal.mul_unit_mem_iff_mem _ hu, Ideal.mul_unit_mem_iff_mem _ hu] at h1
    exact h1.symm
  have hdim : ringKrullDim (X.presheaf.stalk q) = 1 := by
    letI := (frrZPsi hW S A hA hq hor).toAlgebra
    haveI := frrZ_stalk_isLocalization hWa hW S A hA hq hor
    have hne : frrZPrimeOf hW S A hA hq hor ≠ ⊥ := hP ▸ v.ne_bot
    haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hne (X.presheaf.stalk q)
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)
  exact ⟨⟨⟨q, hdim⟩, (hH q hq).mpr hor, hq⟩, HeightOneSpectrum.ext hP⟩

/-- **(G2) The places of the chart**: `{q horizontal of codimension one in W} ≃ HeightOneSpectrum A`, `q ↦ A ∩ 𝔪_q`. -/
def frrZChartPlaceEquiv [IsDedekindDomain A] : frrZChartPts (W := W) H ≃ HeightOneSpectrum A :=
  Equiv.ofBijective _ ⟨frrZChartPlace_injective hWa hW S A hA H hH,
    frrZChartPlace_surjective hWa hW S A hA H hH hS0⟩

include hWa in
/-- `O_{X,q} ∖ 0 = {z : ord_{P_q} z ≥ 0}` inside `K(X)`. -/
theorem frrZChartPlace_mem_stalk_iff [IsDedekindDomain A] [IsFractionRing A X.functionField]
    (u : frrZChartPts (W := W) H) {z : X.functionField} (hz : z ≠ 0) :
    (∃ r : X.presheaf.stalk u.1.1, algebraMap _ X.functionField r = z) ↔
      0 ≤ zdOrd (frrZChartPlace hWa hW S A hA H hH u) z :=
  (frrZ_mem_stalk_iff hWa hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1) z).trans (zd_ord_nonneg_iff (frrZChartPlace hWa hW S A hA H hH u) hz).symm

include hWa hW hA hH in
/-- `O_{X,q}` is a DVR (the localization of the Dedekind `A` at `P_q ≠ 0`). -/
theorem frrZChartPlace_stalk_dvr [IsDedekindDomain A] (u : frrZChartPts (W := W) H) :
    IsDiscreteValuationRing (X.presheaf.stalk u.1.1) := by
  letI := (frrZPsi hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1)).toAlgebra
  haveI := frrZ_stalk_isLocalization hWa hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1)
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (P := frrZPrimeOf hW S A hA u.2.2 ((hH _ u.2.2).mp u.2.1)) (frrZChartPlace hWa hW S A hA H hH u).ne_bot _

include hWa in
/-- **(G2) orders**: every presentation `z = w ϖᵏ` in the DVR `O_{X,q}` has `ord_{P_q} z = k` (so FRR's `ord_q` is
`zdOrd (π q)`). -/
theorem frrZChartPlace_ord [IsDedekindDomain A] [IsFractionRing A X.functionField] (u : frrZChartPts (W := W) H)
    (w : (X.presheaf.stalk u.1.1)ˣ) {ϖ : X.presheaf.stalk u.1.1} (hϖ : Irreducible ϖ) (k : ℤ) {z : X.functionField}
    (hz : z = algebraMap _ X.functionField (w : X.presheaf.stalk u.1.1) * algebraMap _ X.functionField ϖ ^ k) :
    zdOrd (frrZChartPlace hWa hW S A hA H hH u) z = k :=
  haveI := frrZChartPlace_stalk_dvr hWa hW S A hA H hH u
  zd_ord_eq_of_dvr _ (IsFractionRing.injective _ _)
    (fun _ hz' => frrZChartPlace_mem_stalk_iff hWa hW S A hA H hH u hz') w hϖ k hz

end ArithCoh.Deligne.FRR
