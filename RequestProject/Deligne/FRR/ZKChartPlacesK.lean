import RequestProject.Deligne.FRR.ZKAffinePlacesEquiv
import RequestProject.Deligne.FRR.ZKChartField
import RequestProject.Deligne.FRR.ZGenericFibreResidue
import RequestProject.Deligne.FRR.ZTensorSpan

/-! # Row Z15 `hdual` (R4)(G2) on the arithmetic charts `V₀`, `V₁` (worker wF1)

* `frrZConstSub C W` (`𝓞_K ∖ 0` restricted to `W`), `frrZ_germ_const`, **`frrZ_horizontal_iff_const`**
  (`(C.f q).asIdeal = ⊥ ↔` every nonzero constant is a unit at `q`, `frrZBaseGerm_isUnit_iff`), `frrZ_germ_constSub`,
  `frrZ_constSub_ne_zero`, **`frrZ_mem_span_germ_iff_const`** (`K·germ Γ(W) = {g s / g t : t ∈ frrZConstSub C W}`);
* `frrZKA0_mem_iff`, `frrZKA1_mem_iff` (the `hA` of `ZKAffinePlaces` for `Aᵢ = frrZKA0/A1`);
* **`frrZKPlaceEquiv0`**, **`frrZKPlaceEquiv1`**: `{q ∈ Vᵢ horizontal, dim O_{X,q} = 1} ≃ HeightOneSpectrum Aᵢ`;
* **`frrZKPlace0_ord`**, **`frrZKPlace1_ord`**: `zdOrd (πᵢ q) z = k` for `z = w ϖᵏ` in `O_{X,q}` (FRR's `ord_q`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]

/-- The nonzero constants `𝓞_K ∖ 0` restricted to `W`. -/
def frrZConstSub (W : C.X.Opens) : Submonoid Γ(C.X, W) :=
  (𝓞 K)⁰.map ((resO (le_top : W ≤ ⊤)).comp (baseHom C.f))

theorem frrZ_germ_const (W : C.X.Opens) {q : C.X} (hq : q ∈ W) (r : 𝓞 K) :
    C.X.presheaf.germ W q hq (resO (le_top : W ≤ ⊤) (baseHom C.f r)) = frrZBaseGerm C.f q r :=
  C.X.presheaf.germ_res_apply (homOfLE le_top) q hq _

/-- **Horizontality on `W` is invertibility of the nonzero constants.** -/
theorem frrZ_horizontal_iff_const (W : C.X.Opens) (q : C.X) (hq : q ∈ W) :
    (C.f q).asIdeal = ⊥ ↔ ∀ t ∈ frrZConstSub C W, IsUnit (C.X.presheaf.germ W q hq t) := by
  constructor
  · rintro h _ ⟨r, hr, rfl⟩
    rw [RingHom.comp_apply, frrZ_germ_const, frrZBaseGerm_isUnit_iff, h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hr
  · intro h
    refine (Submodule.eq_bot_iff _).mpr fun r hr => by_contra fun hr0 => ?_
    have := h _ ⟨r, mem_nonZeroDivisors_of_ne_zero hr0, rfl⟩
    rw [RingHom.comp_apply, frrZ_germ_const, frrZBaseGerm_isUnit_iff] at this
    exact this hr

variable [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))

include hK in
theorem frrZ_germ_constSub {W : C.X.Opens} (hW : genericPoint C.X ∈ W) {t : Γ(C.X, W)} (ht : t ∈ frrZConstSub C W) :
    ∃ r : 𝓞 K, r ≠ 0 ∧ frrZGerm W hW t = algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) := by
  obtain ⟨r, hr, rfl⟩ := ht
  exact ⟨r, nonZeroDivisors.ne_zero hr, by rw [RingHom.comp_apply, frrZGerm_res, hK]⟩

include hK in
theorem frrZ_constSub_ne_zero {W : C.X.Opens} (hW : genericPoint C.X ∈ W) {t : Γ(C.X, W)}
    (ht : t ∈ frrZConstSub C W) : frrZGerm W hW t ≠ 0 := by
  obtain ⟨r, hr, h⟩ := frrZ_germ_constSub C hK hW ht
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  rw [h]
  exact frrZ_algebraMap_ne_zero (R := 𝓞 K) (K := K) (F := C.X.functionField) hr

include hK in
/-- **`K·germ Γ(W) = {g s / g t : t a nonzero constant}`** (the `hA` of `ZKAffinePlaces`). -/
theorem frrZ_mem_span_germ_iff_const {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (z : C.X.functionField) :
    z ∈ Submodule.span K (Set.range (frrZGerm W hW)) ↔
      ∃ s, ∃ t ∈ frrZConstSub C W, z * frrZGerm W hW t = frrZGerm W hW s := by
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  let M : Submodule (𝓞 K) C.X.functionField :=
    { carrier := Set.range (frrZGerm W hW)
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro r _ ⟨a, rfl⟩
        refine ⟨resO le_top (baseHom C.f r) * a, ?_⟩
        rw [map_mul, frrZGerm_res, ← hK, Algebra.smul_def]; rfl }
  change z ∈ Submodule.span K (M : Set C.X.functionField) ↔ _
  rw [frrZ_mem_span_iff]
  constructor
  · rintro ⟨r, hr, s, hs⟩
    refine ⟨s, _, ⟨r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩, ?_⟩
    rw [hs, RingHom.comp_apply, frrZGerm_res, ← hK, Algebra.smul_def, mul_comm]; rfl
  · rintro ⟨s, t, ht, hst⟩
    obtain ⟨r, hr, h⟩ := frrZ_germ_constSub C hK hW ht
    refine ⟨r, hr, s, ?_⟩
    rw [← hst, h, Algebra.smul_def, mul_comm]; rfl

variable (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)

theorem frrZKA0_mem_iff (z : C.X.functionField) : z ∈ frrZKA0 C σ hSmooth hη0 hK ↔
    ∃ s, ∃ t ∈ frrZConstSub C _, z * frrZGerm _ hη0 t = frrZGerm _ hη0 s := by
  rw [← Subalgebra.mem_toSubmodule, frrZKA0_span]; exact frrZ_mem_span_germ_iff_const C hK hη0 z

theorem frrZKA1_mem_iff (z : C.X.functionField) : z ∈ frrZKA1 C σ hSmooth hη1 hK ↔
    ∃ s, ∃ t ∈ frrZConstSub C _, z * frrZGerm _ hη1 t = frrZGerm _ hη1 s := by
  rw [← Subalgebra.mem_toSubmodule, frrZKA1_span]; exact frrZ_mem_span_germ_iff_const C hK hη1 z

/-- **(G2) chart 0**: `{q ∈ V₀ horizontal of codimension one} ≃ HeightOneSpectrum A₀`. -/
def frrZKPlaceEquiv0 [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)] :
    frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥) ≃
      HeightOneSpectrum (frrZKA0 C σ hSmooth hη0 hK) :=
  frrZChartPlaceEquiv (frrZKChartV0_affine C σ hSmooth) hη0 (frrZConstSub C _) _ (frrZKA0_mem_iff C hK σ hSmooth hη0) _
    (frrZ_horizontal_iff_const C _) fun _ ht => frrZ_constSub_ne_zero C hK hη0 ht

/-- **(G2) chart 1**: `{q ∈ V₁ horizontal of codimension one} ≃ HeightOneSpectrum A₁`. -/
def frrZKPlaceEquiv1 [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)] :
    frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥) ≃
      HeightOneSpectrum (frrZKA1 C σ hSmooth hη1 hK) :=
  frrZChartPlaceEquiv (frrZKChartV1_affine C σ hSmooth) hη1 (frrZConstSub C _) _ (frrZKA1_mem_iff C hK σ hSmooth hη1) _
    (frrZ_horizontal_iff_const C _) fun _ ht => frrZ_constSub_ne_zero C hK hη1 ht

/-- **(G2) chart 0, orders**: a presentation `z = w ϖᵏ` in `O_{X,q}` gives `zdOrd (π₀ q) z = k`. -/
theorem frrZKPlace0_ord [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)]
    [IsFractionRing (frrZKA0 C σ hSmooth hη0 hK) C.X.functionField]
    (u : frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥))
    (w : (C.X.presheaf.stalk u.1.1)ˣ) {ϖ : C.X.presheaf.stalk u.1.1} (hϖ : Irreducible ϖ) (k : ℤ)
    {z : C.X.functionField} (hz : z = algebraMap _ C.X.functionField (w : C.X.presheaf.stalk u.1.1) *
      algebraMap _ C.X.functionField ϖ ^ k) :
    zdOrd (frrZKPlaceEquiv0 C hK σ hSmooth hη0 u) z = k :=
  frrZChartPlace_ord (frrZKChartV0_affine C σ hSmooth) hη0 (frrZConstSub C _) (frrZKA0 C σ hSmooth hη0 hK)
    (frrZKA0_mem_iff C hK σ hSmooth hη0) _ (frrZ_horizontal_iff_const C _) u w hϖ k hz

/-- **(G2) chart 1, orders.** -/
theorem frrZKPlace1_ord [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)]
    [IsFractionRing (frrZKA1 C σ hSmooth hη1 hK) C.X.functionField]
    (u : frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥))
    (w : (C.X.presheaf.stalk u.1.1)ˣ) {ϖ : C.X.presheaf.stalk u.1.1} (hϖ : Irreducible ϖ) (k : ℤ)
    {z : C.X.functionField} (hz : z = algebraMap _ C.X.functionField (w : C.X.presheaf.stalk u.1.1) *
      algebraMap _ C.X.functionField ϖ ^ k) :
    zdOrd (frrZKPlaceEquiv1 C hK σ hSmooth hη1 u) z = k :=
  frrZChartPlace_ord (frrZKChartV1_affine C σ hSmooth) hη1 (frrZConstSub C _) (frrZKA1 C σ hSmooth hη1 hK)
    (frrZKA1_mem_iff C hK σ hSmooth hη1) _ (frrZ_horizontal_iff_const C _) u w hϖ k hz

end ArithCoh.Deligne.FRR
