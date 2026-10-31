import RequestProject.Deligne.FRR.ZKChartLatticeK
import RequestProject.Deligne.FRR.ZKChartPlacesK
import RequestProject.Deligne.FRR.ZKChartKappa
import RequestProject.Deligne.FRR.ZKChartCover
import RequestProject.Deligne.FRR.ZKLatticeGlue

/-! # Row Z15 `hdual` (R4): the charts `A₀`, `A₁` are Dedekind; `κ₀`, `κ₁`, `κ` (worker wF1)

On `X_K` with FRR's order data as hypotheses (`div` = FRR's `actualRRFiniteOrdDivisor`; `hdmem`, `hdnormal`, `hc0`,
`hch`, `hcv`, `hpres` (= `frrCanonicalOrdFun_spec`), `hdvr` (= `frrCanonical_stalk_dvr`) are FRR facts):
* `frrZKConstUnit`, `frrZPts` (`= RR.Prime C`), instances `frrZKA0_isFractionRing`, `frrZKA1_isFractionRing`, `frrZKOrd`;
* `frrZK_chart_integrallyClosed` ((G1) at `d = 0` with the trivial cover), **`frrZKA0_isDedekindDomain`**,
  **`frrZKA1_isDedekindDomain`**;
* `frrZK_ord0`, `frrZK_ord1` (FRR's `ord_q = zdOrd (πᵢ q)` from a presentation), **`frrZKKappa0`**, **`frrZKKappa1`**
  (finitely supported), **`frrZKKappa`** `: RR.Prime C →₀ ℤ` (`zdKappa`): it depends on the charts and `div` only, not on `d`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open AlgebraicGeometry CategoryTheory NumberField IntermediateField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open scoped nonZeroDivisors Classical

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))

/-- The nonzero constant `r ∈ 𝓞_K` as a unit of `K(X)` (through `K`). -/
def frrZKConstUnit {r : 𝓞 K} (hr : r ≠ 0) : C.X.functionFieldˣ :=
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  frrZConstUnitR (K := K) hr

/-- The codimension-one points of `X` (FRR's `RR.Prime C`). -/
abbrev frrZPts : Type := {y : C.X // ringKrullDim (C.X.presheaf.stalk y) = 1}

variable (div : C.X.functionFieldˣ → frrZPts C →₀ ℤ) (hdmul : ∀ a b, div (a * b) = div a + div b)
  (hdmem : ∀ y a, 0 ≤ div a y ↔ ∃ r : C.X.presheaf.stalk y.1, algebraMap _ C.X.functionField r = a)
  (hdnormal : ∀ (x : C.X) (a : C.X.functionFieldˣ), (∀ y : frrZPts C, y.1 ⤳ x → 0 ≤ div a y) →
    ∃ r : C.X.presheaf.stalk x, algebraMap _ C.X.functionField r = a)
  (hc0 : ∀ (r : 𝓞 K) (hr : r ≠ 0), 0 ≤ div (frrZKConstUnit C hr))
  (hch : ∀ (r : 𝓞 K) (hr : r ≠ 0) (y : frrZPts C), (C.f y.1).asIdeal = ⊥ → div (frrZKConstUnit C hr) y = 0)
  (hcv : ∀ y : frrZPts C, ¬ (C.f y.1).asIdeal = ⊥ → ∃ (r : 𝓞 K) (hr : r ≠ 0), 1 ≤ div (frrZKConstUnit C hr) y)
  (hpres : ∀ (y : frrZPts C) (a : C.X.functionFieldˣ), ∃ (w : (C.X.presheaf.stalk y.1)ˣ) (ϖ : C.X.presheaf.stalk y.1),
    Irreducible ϖ ∧ (a : C.X.functionField) = algebraMap _ C.X.functionField (w : C.X.presheaf.stalk y.1) *
      algebraMap _ C.X.functionField ϖ ^ div a y)
  (hdvr : ∀ y : frrZPts C, IsDiscreteValuationRing (C.X.presheaf.stalk y.1))
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)
  (hx : Transcendental K (frrZKx C σ hSmooth hη0))


instance frrZKA0_isFractionRing (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) :
    IsFractionRing (frrZKA0 C σ hSmooth hη0 hK) C.X.functionField :=
  zd_subalgebra_isFractionRing _ (frrZKA0_frac C σ hSmooth hη0 hK)

instance frrZKA1_isFractionRing (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth) :
    IsFractionRing (frrZKA1 C σ hSmooth hη1 hK) C.X.functionField :=
  zd_subalgebra_isFractionRing _ (frrZKA1_frac C σ hSmooth hη1 hK)

/-- The order function `ord_q z` (`0` at `z = 0`) on chart places. -/
def frrZKOrd {W : C.X.Opens} (u : frrZChartPts (W := W) (fun q => (C.f q).asIdeal = ⊥)) (z : C.X.functionField) : ℤ :=
  if hz : z = 0 then 0 else div (Units.mk0 z hz) u.1

include hK hdmul hdmem hdnormal hc0 hch hcv hdvr in
/-- `K·germ Γ(W)` is normal ((G1) at `d = 0`, with the trivial cover `ι = Unit`, `V = ⊤`). -/
theorem frrZK_chart_integrallyClosed {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (A : Subalgebra K C.X.functionField)
    (hA : Subalgebra.toSubmodule A = Submodule.span K (Set.range (frrZGerm W hW)))
    [IsFractionRing A C.X.functionField] : IsIntegrallyClosed A := by
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  exact frrZ_chart_isIntegrallyClosed (fun _ : Unit => (⊤ : C.X.Opens)) (fun _ => trivial) (fun _ => ⟨(), trivial⟩)
    Subtype.val (baseHom C.f) hK div hdmul hdmem hdnormal (fun q => (C.f q.1).asIdeal = ⊥) hc0 hch hcv hW A hA hdvr

include hdmul hdmem hdnormal hc0 hch hcv hdvr hx in
/-- **`A₀` is a Dedekind domain** (normal by (G1) at `d = 0`; finite over `K[x]`). -/
theorem frrZKA0_isDedekindDomain : IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK) := by
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  haveI := frrZK_chart_integrallyClosed C hK div hdmul hdmem hdnormal hc0 hch hcv hdvr hη0 _
    (frrZKA0_span C σ hSmooth hη0 hK)
  exact zd_chart0_isDedekindDomain hx _ ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩ rfl (frrZKA0_finite C σ hSmooth hη0 hK)

include hdmul hdmem hdnormal hc0 hch hcv hdvr hη0 hx in
/-- **`A₁` is a Dedekind domain** (finite over `K[x⁻¹]`). -/
theorem frrZKA1_isDedekindDomain : IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK) := by
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  haveI := frrZK_chart_integrallyClosed C hK div hdmul hdmem hdnormal hc0 hch hcv hdvr hη1 _
    (frrZKA1_span C σ hSmooth hη1 hK)
  exact zd_chart1_isDedekindDomain hx _ ⟨_, frrZKy_mem C σ hSmooth hη1 hK⟩ (frrZKy_eq_inv C σ hSmooth hη0 hη1)
    (frrZKA1_finite C σ hSmooth hη1 hK)

/-- **`κ₀`** on `U₀` (depends only on the chart `A₀` and its places). -/
def frrZKKappa0 [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)] :
    frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥) → ℤ :=
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  zdChart0Kappa hx _ (frrZKPlaceEquiv0 C hK σ hSmooth hη0) ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩ rfl
    (frrZKA0_finite C σ hSmooth hη0 hK)

/-- **`κ₁`** on `U₁` (the chart `A₁`, its places and `ord x²`). -/
def frrZKKappa1 [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)] :
    frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥) → ℤ :=
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  zdChart1Kappa hx _ (frrZKPlaceEquiv1 C hK σ hSmooth hη1) (frrZKOrd C div) ⟨_, frrZKy_mem C σ hSmooth hη1 hK⟩
    (frrZKy_eq_inv C σ hSmooth hη0 hη1) (frrZKA1_finite C σ hSmooth hη1 hK)

include hpres in
theorem frrZK_ord0 [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)]
    (u : frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥)) (z : C.X.functionField)
    (hz : z ≠ 0) : frrZKOrd C div u z = zdOrd (frrZKPlaceEquiv0 C hK σ hSmooth hη0 u) z := by
  obtain ⟨w, ϖ, hϖ, h⟩ := hpres u.1 (Units.mk0 z hz)
  simp only [frrZKOrd, dif_neg hz]
  exact (frrZKPlace0_ord C hK σ hSmooth hη0 u w hϖ _ h).symm

include hpres in
theorem frrZK_ord1 [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)]
    (u : frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥)) (z : C.X.functionField)
    (hz : z ≠ 0) : frrZKOrd C div u z = zdOrd (frrZKPlaceEquiv1 C hK σ hSmooth hη1 u) z := by
  obtain ⟨w, ϖ, hϖ, h⟩ := hpres u.1 (Units.mk0 z hz)
  simp only [frrZKOrd, dif_neg hz]
  exact (frrZKPlace1_ord C hK σ hSmooth hη1 u w hϖ _ h).symm

theorem frrZKKappa0_support_finite [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)] :
    (Function.support (frrZKKappa0 C hK σ hSmooth hη0 hx)).Finite :=
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  zdChart0Kappa_support_finite hx _ _ _ _ _

include hpres in
theorem frrZKKappa1_support_finite [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)] :
    (Function.support (frrZKKappa1 C hK div σ hSmooth hη0 hη1 hx)).Finite :=
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  zdChart1Kappa_support_finite hx _ _ _ (frrZK_ord1 C hK div hpres σ hSmooth hη1) _ _ _

/-- **`κ : RR.Prime C →₀ ℤ`** (`zdKappa` of `κ₀` on `U₀`, `κ₁` on `U₁`); independent of `d`. -/
def frrZKKappa [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)] [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)] :
    frrZPts C →₀ ℤ :=
  zdKappa _ _ (frrZKKappa0 C hK σ hSmooth hη0 hx) (frrZKKappa1 C hK div σ hSmooth hη0 hη1 hx)
    (frrZKKappa0_support_finite C hK σ hSmooth hη0 hx) (frrZKKappa1_support_finite C hK div hpres σ hSmooth hη0 hη1 hx)

end ArithCoh.Deligne.FRR
