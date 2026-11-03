import RequestProject.Deligne.Noether.GenericSections
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Vertical codimension-one points cover the closed fibres

For `C : ProjectiveFlatRelativeCurve K` (`K` a number field):
* `curve_chart_finiteType`, `curve_isLocallyNoetherian`: chart rings are of finite type over
  `Γ(Spec 𝓞_K)`; `C.X` is locally Noetherian.
* `stalk_dim_eq_height`: `dim 𝒪_{X,x}` is the height of the chart prime of `x`.
* **`exists_codimOne_specializes`**: `C.X` integral with a point over `(0)`; every `x` over a
  nonzero prime is a specialization of a point `c` with `dim 𝒪_{X,c} = 1` and `f c = f x`
  (Krull's principal ideal theorem for a nonzero `π ∈ f(x)` in a chart). So the closures of the
  vertical prime divisors over `v` cover `f⁻¹(v)`.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Chart rings of `C.X` are of finite type over `Γ(Spec 𝓞_K)`. -/
theorem curve_chart_finiteType {U : C.X.Opens} (hU : IsAffineOpen U) :
    (C.f.appLE ⊤ U le_top).hom.FiniteType := by
  haveI := C.proper
  exact C.f.finiteType_appLE (isAffineOpen_top _) hU le_top

/-- `C.X` is locally Noetherian. -/
theorem curve_isLocallyNoetherian : IsLocallyNoetherian C.X := by
  refine ⟨fun U => ?_⟩
  haveI : IsNoetherianRing Γ(Spec (CommRingCat.of (𝓞 K)), ⊤) :=
    isNoetherianRing_of_ringEquiv _
      (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).commRingCatIsoToRingEquiv.symm
  letI := (C.f.appLE ⊤ U.1 le_top).hom.toAlgebra
  haveI : Algebra.FiniteType Γ(Spec (CommRingCat.of (𝓞 K)), ⊤) Γ(C.X, U.1) :=
    curve_chart_finiteType C U.2
  exact Algebra.FiniteType.isNoetherianRing Γ(Spec (CommRingCat.of (𝓞 K)), ⊤) Γ(C.X, U.1)

/-- The stalk dimension is the height of the chart prime. -/
theorem stalk_dim_eq_height {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    ringKrullDim (X.presheaf.stalk x.1) = ((hU.primeIdealOf x).asIdeal.height : WithBot ℕ∞) := by
  letI := X.presheaf.algebra_section_stalk x
  haveI := hU.isLocalization_stalk x
  exact IsLocalization.AtPrime.ringKrullDim_eq_height _ _

/-- **Cover.** `C.X` integral with a point over `(0)`: every point `x` over a nonzero prime is a
specialization of a codimension-one point `c` over the same prime (Krull's principal ideal
theorem in a chart, applied to a nonzero `π ∈ f(x)`). -/
theorem exists_codimOne_specializes [IsIntegral C.X] (hgen : ∃ y : C.X, (C.f y).asIdeal = ⊥)
    (x : C.X) (hx : (C.f x).asIdeal ≠ ⊥) :
    ∃ c : C.X, ringKrullDim (C.X.presheaf.stalk c) = 1 ∧ c ⤳ x ∧ C.f c = C.f x := by
  haveI := curve_isLocallyNoetherian C
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : C.X.Opens) from trivial)
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  haveI : IsNoetherianRing Γ(C.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set P := hU.primeIdealOf ⟨x, hxU⟩ with hP
  have hPx : (C.f x).asIdeal =
      Ideal.comap (algebraMap (𝓞 K) (ΓR (baseHom C.f) U)) P.asIdeal := by
    have h := fromSpec_over C.f hU P
    rwa [hP, hU.fromSpec_primeIdealOf] at h
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  set a : Γ(C.X, U) := algebraMap (𝓞 K) (ΓR (baseHom C.f) U) π with ha
  have haP : a ∈ P.asIdeal := by
    rw [hPx, Ideal.mem_comap] at hπ
    exact hπ
  have ha0 : a ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := hgen
    have hηU : genericPoint C.X ∈ U :=
      ((genericPoint_spec C.X).mem_open_set_iff U.2).mpr ⟨x, trivial, hxU⟩
    have h1 := fromSpec_over C.f hU (hU.primeIdealOf ⟨genericPoint C.X, hηU⟩)
    rw [hU.fromSpec_primeIdealOf] at h1
    have hle : (C.f (genericPoint C.X)).asIdeal ≤ (C.f y).asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr
        ((genericPoint_specializes y).map C.f.continuous)
    have hmem : π ∈ (C.f (genericPoint C.X)).asIdeal := by
      rw [h1, Ideal.mem_comap]
      change a ∈ _
      rw [h0]
      exact Ideal.zero_mem _
    exact hπ0 ((Submodule.mem_bot _).mp (hy ▸ hle hmem))
  obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a})
    (J := P.asIdeal) ((Ideal.span_singleton_le_iff_mem _).mpr haP)
  haveI hQprime : Q.IsPrime := Ideal.minimalPrimes_isPrime hQmin
  have hQ1 : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQmin
  have haQ : a ∈ Q := hQmin.1.2 (Ideal.mem_span_singleton_self a)
  have hQ0 : Q ≠ ⊥ := fun h => ha0 (by rw [h] at haQ; exact (Submodule.mem_bot _).mp haQ)
  have hQh : Q.height = 1 := by
    refine le_antisymm hQ1 (Order.one_le_iff_pos.mpr (pos_of_ne_zero fun h0 => hQ0 ?_))
    rw [Ideal.height_eq_primeHeight, Ideal.primeHeight_eq_zero_iff] at h0
    exact le_antisymm (h0.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le
  let qQ : PrimeSpectrum Γ(C.X, U) := ⟨Q, hQprime⟩
  have hcU : hU.fromSpec qQ ∈ U := by
    show hU.fromSpec qQ ∈ (U : Set C.X)
    rw [← hU.range_fromSpec]
    exact ⟨qQ, rfl⟩
  have hprimeOf : hU.primeIdealOf ⟨hU.fromSpec qQ, hcU⟩ = qQ :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
  refine ⟨hU.fromSpec qQ, ?_, ?_, ?_⟩
  · rw [stalk_dim_eq_height hU ⟨_, hcU⟩, hprimeOf]
    change ((Q.height : ℕ∞) : WithBot ℕ∞) = 1
    rw [hQh]
    rfl
  · have h := ((PrimeSpectrum.le_iff_specializes qQ P).mp hQP).map hU.fromSpec.continuous
    rwa [hP, hU.fromSpec_primeIdealOf] at h
  · apply PrimeSpectrum.ext
    have hc := fromSpec_over C.f hU qQ
    have hle : (C.f (hU.fromSpec qQ)).asIdeal ≤ (C.f x).asIdeal := by
      rw [hc, hPx]
      exact Ideal.comap_mono hQP
    have hne : (C.f (hU.fromSpec qQ)).asIdeal ≠ ⊥ := by
      intro hb
      apply hπ0
      have : π ∈ (C.f (hU.fromSpec qQ)).asIdeal := by
        rw [hc, Ideal.mem_comap]
        exact haQ
      rw [hb] at this
      exact (Submodule.mem_bot _).mp this
    exact (Ideal.IsPrime.isMaximal (C.f (hU.fromSpec qQ)).isPrime hne).eq_of_le
      (C.f x).isPrime.ne_top hle

end ArithCoh.Deligne.Noether
