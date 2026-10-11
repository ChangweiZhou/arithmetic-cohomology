module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarGreenIdentity

/-! Genuine transposition of the original smooth Faltings Laplacian, derived
from its actual global sesquilinear Green identity and the independently
constructed scalar-form Hilbert pairing. The original smooth-domain publication
hold is retained. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace ComplexConjugate
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance smoothScalarBilinearGreenTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance smoothScalarBilinearGreenMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance smoothScalarBilinearGreenBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "D" => complexFibreGlobalScalarDbar C σ hSmooth
local notation "B" => complexFibreSmoothScalarFormToL2 C σ hSmooth P

/-- Transposition follows from the proved original Green/form pairing, with
both smooth-domain obligations already discharged by that theorem. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_sesquilinear_transpose
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, star (f.val p) * (LF g).val p ∂μ) =
      ∫ p, star ((LF f).val p) * g.val p ∂μ := by
  have hpair : (∫ p, star (f.val p) * (LF g).val p ∂μ) =
      star (∫ p, star (g.val p) * (LF f).val p ∂μ) := by
    rw [complexFibreSmoothScalarFaltingsLaplacian_green_integral,
      complexFibreSmoothScalarFaltingsLaplacian_green_integral,
      ← complexFibreSmoothScalarFormToL2_inner C σ hSmooth P (D f) (D g),
      ← complexFibreSmoothScalarFormToL2_inner C σ hSmooth P (D g) (D f), star_mul]
    have hc : star (2 / (Real.pi : ℂ)) = 2 / (Real.pi : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_ofNat, Complex.conj_ofReal]
    rw [hc]
    have hs : star ⟪B (D g), B (D f)⟫_ℂ = ⟪B (D f), B (D g)⟫_ℂ :=
      inner_conj_symm (𝕜 := ℂ) (B (D f)) (B (D g))
    rw [hs]
    exact mul_comm _ _
  calc
    _ = star (∫ p, star (g.val p) * (LF f).val p ∂μ) := hpair
    _ = ∫ p, star (star (g.val p) * (LF f).val p) ∂μ := integral_conj.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [star_mul, star_star, mul_comm]

/-- If an original smooth scalar and its actual action are real, the exact
unconjugated transposition identity holds against every original smooth test. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_real_bilinear
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hLf : ∀ p, ((LF f).val p).im = 0) :
    (∫ p, f.val p * (LF g).val p ∂μ) =
      ∫ p, (LF f).val p * g.val p ∂μ := by
  have hs (p) : star (f.val p) = f.val p := Complex.conj_eq_iff_im.mpr (hf p)
  have hLs (p) : star ((LF f).val p) = (LF f).val p := Complex.conj_eq_iff_im.mpr (hLf p)
  simpa only [hs, hLs] using
    complexFibreSmoothScalarFaltingsLaplacian_sesquilinear_transpose C σ hSmooth P A f g
end ArithCoh.Archimedean
