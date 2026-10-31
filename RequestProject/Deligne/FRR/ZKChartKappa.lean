import RequestProject.Deligne.FRR.ZKChartDedekind

/-! # Row Z15 `hdual` (R4)(G0): the chart exponents `κ₀`, `κ₁` and the chart duals by orders (worker wF1)

Pure algebra, setting of `ZKChartDedekind` (`E = K⟮x⟯`, chart `A` Dedekind, places `π : U ≃ HeightOneSpectrum A`
with `ord = zdOrd ∘ π`).
* **`zdChart0Kappa`** (`κ₀ u = −count_{π u}(Aᵛ)`, `Aᵛ` the trace dual over `K[x]`), **`zdChart1Kappa`**
  (`κ₁ u = −(count_{π u}(Aᵛ) − ord_u x²)`, over `K[x⁻¹]`): they depend on the chart only, not on a lattice;
  `zdChart0Kappa_support_finite`, `zdChart1Kappa_support_finite`;
* **`zd_chart0_places`**, **`zd_chart1_places`**: for a fractional ideal `I` of `A` cut out by `−δ ≤ ord`,
  `z ∈ zdTrDual0 x M ↔ ∀ u, δ u − κ₀ u ≤ ord_u z` (resp. `zdTrDual1`, `κ₁`): the `e₀`, `e₁` of `zd_dual_places_iff`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial IsDedekindDomain FractionalIdeal IntermediateField
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K F : Type} [Field K] [Field F] [Algebra K F]

section Places
variable {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
  {U : Type*} (δ : U → ℤ) (hδ : (Function.support δ).Finite) (M : Submodule K F)

variable (A : Subalgebra K F) [IsFractionRing A F] [IsIntegrallyClosed A] [IsDedekindDomain A]
  (π : U ≃ HeightOneSpectrum A) (ord : U → F → ℤ) (hord : ∀ u (z : F), z ≠ 0 → ord u z = zdOrd (π u) z)
  {I : FractionalIdeal A⁰ F} (hI0 : I ≠ 0) (hMI : (M : Set F) = (I : Submodule A F))
  (hI : ∀ z : F, z ≠ 0 → (z ∈ I ↔ ∀ u, -δ u ≤ ord u z))

/-- **`κ₀ u = −count_{π u}(Aᵛ)`** on chart 0 (`Aᵛ` the trace dual of `A` over `K[x]`); independent of any lattice. -/
def zdChart0Kappa (a : A) (ha : (a : F) = x) (hfin : letI := frrZKPolyAlg A a; Module.Finite K[X] A) : U → ℤ :=
  letI := frrZKPolyAlg A a
  letI := zdChartAlgF (F := F) ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)
  letI := zdChartAlgE ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_towerA ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯) A a ha.symm
  haveI := zd_chart_towerE ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_isFractionRing _ (zd_chart0_inj hx) (zd_chart0_gen hx)
  haveI := zd_chart_isIntegralClosure ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯) A a ha.symm hfin
  fun u => -count F (π u) (dual K[X] K⟮x⟯ (1 : FractionalIdeal A⁰ F))

theorem zdChart0Kappa_support_finite (a : A) (ha : (a : F) = x)
    (hfin : letI := frrZKPolyAlg A a; Module.Finite K[X] A) :
    (Function.support (zdChart0Kappa hx A π a ha hfin)).Finite :=
  (zd_support_count_finite π _).subset fun u hu => by simpa [zdChart0Kappa] using hu

include hord hδ hI0 hMI hI in
/-- **Chart 0 by orders**: `z ∈ I₀ᵛ ↔ ∀ u, δ u − κ₀ u ≤ ord_u z`, `κ₀ = zdChart0Kappa`. -/
theorem zd_chart0_places (a : A) (ha : (a : F) = x) (hfin : letI := frrZKPolyAlg A a; Module.Finite K[X] A)
    (z : F) (hz : z ≠ 0) :
    z ∈ zdTrDual0 (E := K⟮x⟯) (frrZKUnit x hx) M ↔ ∀ u, δ u - zdChart0Kappa hx A π a ha hfin u ≤ ord u z := by
  letI := frrZKPolyAlg A a
  letI := zdChartAlgF (F := F) ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)
  letI := zdChartAlgE ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_towerA ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯) A a ha.symm
  haveI := zd_chart_towerE ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_isFractionRing _ (zd_chart0_inj hx) (zd_chart0_gen hx)
  haveI := zd_chart_isIntegralClosure ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯) A a ha.symm hfin
  rw [zd_trDual0_places (frrZKUnit x hx) π ord hord δ hδ M hI0 hMI hI (fun _ => rfl) z hz]
  simp only [zdChart0Kappa, sub_neg_eq_add]

/-- **`κ₁ u = −(count_{π u}(Aᵛ) − ord_u x²)`** on chart 1 (`Aᵛ` over `K[x⁻¹]`). -/
def zdChart1Kappa (b : A) (hb : (b : F) = x⁻¹) (hfin : letI := frrZKPolyAlg A b; Module.Finite K[X] A) : U → ℤ :=
  letI := frrZKPolyAlg A b
  letI := zdChartAlgF (F := F) (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  letI := zdChartAlgE (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_towerA (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) A b ((zd_chart1_coe hx).trans hb.symm)
  haveI := zd_chart_towerE (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_isFractionRing _ (zd_chart1_inj hx) (zd_chart1_gen hx)
  haveI := zd_chart_isIntegralClosure (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) A b ((zd_chart1_coe hx).trans hb.symm) hfin
  fun u => -(count F (π u) (dual K[X] K⟮x⟯ (1 : FractionalIdeal A⁰ F)) -
    ord u (algebraMap K⟮x⟯ F (((frrZKUnit x hx) ^ (2 : ℤ) : K⟮x⟯ˣ) : K⟮x⟯)))

include hord in
theorem zdChart1Kappa_support_finite (b : A) (hb : (b : F) = x⁻¹)
    (hfin : letI := frrZKPolyAlg A b; Module.Finite K[X] A) :
    (Function.support (zdChart1Kappa hx A π ord b hb hfin)).Finite := by
  letI := frrZKPolyAlg A b
  letI := zdChartAlgF (F := F) (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  letI := zdChartAlgE (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_towerA (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) A b ((zd_chart1_coe hx).trans hb.symm)
  haveI := zd_chart_towerE (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_isFractionRing _ (zd_chart1_inj hx) (zd_chart1_gen hx)
  haveI := zd_chart_isIntegralClosure (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) A b ((zd_chart1_coe hx).trans hb.symm) hfin
  set x2 : F := algebraMap K⟮x⟯ F (((frrZKUnit x hx) ^ (2 : ℤ) : K⟮x⟯ˣ) : K⟮x⟯)
  have hx2 : x2 ≠ 0 := (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  refine ((zd_support_count_finite π (dual K[X] K⟮x⟯ (1 : FractionalIdeal A⁰ F))).union
    (zd_support_count_finite π (spanSingleton A⁰ x2))).subset
    fun u hu => ?_
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  apply hu
  have h2 : ord u x2 = 0 := by rw [hord u x2 hx2]; exact h.2
  simp only [zdChart1Kappa, h.1]
  show -(0 - ord u x2) = 0
  rw [h2]; rfl

include hord hδ hI0 hMI hI in
/-- **Chart 1 by orders**: `z ∈ x⁻²I₁ᵛ ↔ ∀ u, δ u − κ₁ u ≤ ord_u z`, `κ₁ = zdChart1Kappa`. -/
theorem zd_chart1_places (b : A) (hb : (b : F) = x⁻¹) (hfin : letI := frrZKPolyAlg A b; Module.Finite K[X] A)
    (z : F) (hz : z ≠ 0) :
    z ∈ zdTrDual1 (E := K⟮x⟯) (frrZKUnit x hx) M ↔ ∀ u, δ u - zdChart1Kappa hx A π ord b hb hfin u ≤ ord u z := by
  letI := frrZKPolyAlg A b
  letI := zdChartAlgF (F := F) (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  letI := zdChartAlgE (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_towerA (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) A b ((zd_chart1_coe hx).trans hb.symm)
  haveI := zd_chart_towerE (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)
  haveI := zd_chart_isFractionRing _ (zd_chart1_inj hx) (zd_chart1_gen hx)
  haveI := zd_chart_isIntegralClosure (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) A b ((zd_chart1_coe hx).trans hb.symm) hfin
  rw [zd_trDual1_places (frrZKUnit x hx) π ord hord δ hδ M hI0 hMI hI (fun _ => rfl) z hz]
  simp only [zdChart1Kappa, sub_neg_eq_add]

end Places

end ArithCoh.Deligne.FRR
