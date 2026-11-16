import RequestProject.Zhang.SmoothMetrics
import RequestProject.Archimedean.ComplexFibreScalarExteriorLaplacianIntegral
import RequestProject.Archimedean.ComplexFibreScalarAreaL2

/-!
# Zhang's smooth metrics on the actual complex fibres

This module instantiates `SmoothFibreCalculus` (SmoothMetrics.lean) on the
actual complex fibres `X_w(ℂ)` of the arithmetic surface, with the
branch's constructed analysis:

* `V w` = `complexFibreSmoothScalarSubmodule C w.embedding hSmooth`, the
  global real-smooth scalar functions on `X_w(ℂ)` (complex valued; Zhang's
  twists are the real-valued ones, and every quantity below is the real part
  of the corresponding complex expression, which is the real expression on
  real-valued functions);
* `avg w f = Re ∫ f dμ_w / μ_w(X_w)` for the global area measure
  `complexFibreGlobalAreaMeasure … (P w) (A w)` of the smooth area density
  `A w` (the one in which Faltings's admissible metrics are defined);
* `energy w f g = Re ⟪∂̄f, ∂̄g⟫` — the literal Dirichlet (`∂̄`-) energy,
  `complexFibreScalarFormToUnitL2 ∘ complexFibreGlobalScalarDbar`; by the
  branch's PROVED global Green identity
  (`complexFibreSmoothScalarLaplacian_green_integral`) it equals
  `Re ∫ f̄ Δ g dμ_w` for the constructed positive scalar Laplacian, i.e.
  `-∫ f dd^c g` up to the positive normalization `κ`
  (`smoothFibreEnergy_eq_laplacian`);
* `const w c` = the constant function `c`.

The laws are all proved: biadditivity and symmetry come from the inner
product, `energy ≥ 0` from `re ⟪x, x⟫ ≥ 0`, and `energy (const c) = 0` from
`∂̄ c = 0`. On a connected fibre, zero energy forces `f` to be constant
(`smoothFibreEnergy_self_eq_zero_iff`, from the injectivity of the form
embedding and the branch's `complexFibreSmoothScalar_dbar_zero_iff_constant`),
which is the equality case of Theorem 7.1 for smooth metrics.

The single visible premise is `hvol : μ_w(X_w) ≠ 0` (needed to average;
at Faltings's normalization `μ_w(X_w) = 1`).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Zhang

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory ArithCoh.Curves
  ArithCoh.Archimedean
open scoped InnerProductSpace

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance smoothFibreTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance smoothFibreMeasurable (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)
local instance smoothFibreBorel (w : InfinitePlace K) :
    BorelSpace (ComplexRationalPoint C w.embedding) := ⟨rfl⟩

variable (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- The smooth twists at the place `w`: global real-smooth scalars on `X_w(ℂ)`. -/
abbrev SmoothTwist (w : InfinitePlace K) : Type :=
  complexFibreSmoothScalarSubmodule C w.embedding hSmooth

/-- The area measure `μ_w` of the density `A w`. -/
abbrev smoothFibreMeasure (w : InfinitePlace K) : Measure (ComplexRationalPoint C w.embedding) :=
  complexFibreGlobalAreaMeasure C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)

theorem smoothTwist_integrable (w : InfinitePlace K) (f : SmoothTwist C hSmooth w) :
    Integrable f.val (smoothFibreMeasure C hSmooth P A w) := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)
  exact (complexFibreSmoothScalar_memLp C w.embedding hSmooth (P w) (A w) f).integrable
    one_le_two

/-- `f ↦ Re ∫ f dμ_w / μ_w(X_w)`, the average against the admissible area measure. -/
def smoothFibreAvg (w : InfinitePlace K) : SmoothTwist C hSmooth w →+ ℝ where
  toFun f := (∫ p, f.val p ∂smoothFibreMeasure C hSmooth P A w).re /
    (smoothFibreMeasure C hSmooth P A w).real Set.univ
  map_zero' := by simp
  map_add' f g := by
    change (∫ p, (f.val p + g.val p) ∂_).re / _ = _
    rw [integral_add (smoothTwist_integrable C hSmooth P A w f)
      (smoothTwist_integrable C hSmooth P A w g), Complex.add_re, add_div]

/-- The Dirichlet energy `Re ⟪∂̄ f, ∂̄ g⟫` on `X_w(ℂ)`. -/
def smoothFibreEnergy (w : InfinitePlace K) (f g : SmoothTwist C hSmooth w) : ℝ :=
  (⟪complexFibreScalarFormToUnitL2 C w.embedding hSmooth (P w)
      (complexFibreGlobalScalarDbar C w.embedding hSmooth f),
    complexFibreScalarFormToUnitL2 C w.embedding hSmooth (P w)
      (complexFibreGlobalScalarDbar C w.embedding hSmooth g)⟫_ℂ).re

/-- The constant twist `c`. -/
def smoothFibreConst (w : InfinitePlace K) : ℝ →+ SmoothTwist C hSmooth w where
  toFun c := complexFibreSmoothScalarConstant C w.embedding hSmooth (c : ℂ)
  map_zero' := by
    apply Subtype.ext
    funext p
    change ((0 : ℝ) : ℂ) = 0
    simp
  map_add' c d := by
    apply Subtype.ext
    funext p
    change ((c + d : ℝ) : ℂ) = (c : ℂ) + (d : ℂ)
    push_cast
    rfl

theorem smoothFibreEnergy_const (w : InfinitePlace K) (c : ℝ) (g : SmoothTwist C hSmooth w) :
    smoothFibreEnergy C hSmooth P w (smoothFibreConst C hSmooth w c) g = 0 := by
  unfold smoothFibreEnergy
  change (⟪complexFibreScalarFormToUnitL2 C w.embedding hSmooth (P w)
      (complexFibreGlobalScalarDbar C w.embedding hSmooth
        (complexFibreSmoothScalarConstant C w.embedding hSmooth (c : ℂ))), _⟫_ℂ).re = 0
  rw [complexFibreSmoothScalarConstant_dbar, map_zero, inner_zero_left, Complex.zero_re]

theorem smoothFibreAvg_const (hvol : ∀ w, (smoothFibreMeasure C hSmooth P A w).real Set.univ ≠ 0)
    (w : InfinitePlace K) (c : ℝ) :
    smoothFibreAvg C hSmooth P A w (smoothFibreConst C hSmooth w c) = c := by
  change (∫ _p, ((c : ℝ) : ℂ) ∂smoothFibreMeasure C hSmooth P A w).re /
    (smoothFibreMeasure C hSmooth P A w).real Set.univ = c
  rw [integral_const, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  field_simp [hvol w]

/-- **The smooth-function calculus on the actual complex fibres.** -/
def smoothFibreCalculus (hvol : ∀ w, (smoothFibreMeasure C hSmooth P A w).real Set.univ ≠ 0) :
    SmoothFibreCalculus (SmoothTwist C hSmooth) where
  avg := smoothFibreAvg C hSmooth P A
  energy := smoothFibreEnergy C hSmooth P
  energy_add_right w f g h := by
    unfold smoothFibreEnergy
    rw [map_add, map_add, inner_add_right, Complex.add_re]
  energy_symm w f g := by
    unfold smoothFibreEnergy
    exact inner_re_symm (𝕜 := ℂ) _ _
  energy_self_nonneg w f := by
    unfold smoothFibreEnergy
    exact inner_self_nonneg (𝕜 := ℂ)
  const := smoothFibreConst C hSmooth
  avg_const := smoothFibreAvg_const C hSmooth P A hvol
  energy_const := smoothFibreEnergy_const C hSmooth P

/-- **The energy is the Laplacian pairing (Green's identity).** For the
branch's constructed positive scalar Laplacian `Δ_A`,
`energy w f g = Re ∫ f̄ · Δ_A g dμ_w`. This is the branch's proved global
Green identity `complexFibreSmoothScalarLaplacian_green_integral`, so the
archimedean term `-κ · energy` of `smoothPairing` is Zhang's `∫ f dd^c g`. -/
theorem smoothFibreEnergy_eq_laplacian (w : InfinitePlace K) (f g : SmoothTwist C hSmooth w) :
    smoothFibreEnergy C hSmooth P w f g =
      (∫ p, star (f.val p) *
        (complexFibreSmoothScalarLaplacian C w.embedding hSmooth (A w) g).val p
          ∂smoothFibreMeasure C hSmooth P A w).re := by
  rw [complexFibreSmoothScalarLaplacian_green_integral,
    complexFibreIntegratedScalarFormPairing_eq_unitInner]
  rfl

/-- **Zero energy means constant** on a connected fibre: the equality case
of Theorem 7.1 for smooth metrics. -/
theorem smoothFibreEnergy_self_eq_zero_iff (w : InfinitePlace K)
    (hConnected : PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (f : SmoothTwist C hSmooth w) :
    smoothFibreEnergy C hSmooth P w f f = 0 ↔
      ∃ c : ℂ, f = complexFibreSmoothScalarConstant C w.embedding hSmooth c := by
  rw [← complexFibreSmoothScalar_dbar_zero_iff_constant C w.embedding hSmooth hConnected f]
  unfold smoothFibreEnergy
  rw [inner_self_eq_norm_sq_to_K]
  constructor
  · intro h
    have h2 : ‖complexFibreScalarFormToUnitL2 C w.embedding hSmooth (P w)
        (complexFibreGlobalScalarDbar C w.embedding hSmooth f)‖ ^ 2 = 0 := by
      have := h
      norm_cast at this
    have h0 : complexFibreScalarFormToUnitL2 C w.embedding hSmooth (P w)
        (complexFibreGlobalScalarDbar C w.embedding hSmooth f) = 0 := by
      rwa [sq_eq_zero_iff, norm_eq_zero] at h2
    exact (complexFibreScalarFormToUnitL2_injective C w.embedding hSmooth (P w))
      (h0.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero, norm_zero]
    simp

include P in
/-- **Harmonic smooth functions are constant** on a connected fibre: if the
constructed Laplacian `Δ_A f` vanishes then `f` is constant. (Via Green's
identity, `E(f, f) = Re ∫ f̄ Δ_A f = 0`.) This is the proved core of
"`h` is `A`-Green up to a constant". -/
theorem smoothFibre_laplacian_eq_zero_imp_const (w : InfinitePlace K)
    (hConnected : PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (f : SmoothTwist C hSmooth w)
    (hΔ : complexFibreSmoothScalarLaplacian C w.embedding hSmooth (A w) f = 0) :
    ∃ c : ℂ, f = complexFibreSmoothScalarConstant C w.embedding hSmooth c := by
  rw [← smoothFibreEnergy_self_eq_zero_iff C hSmooth P w hConnected f,
    smoothFibreEnergy_eq_laplacian C hSmooth P A, hΔ]
  simp

end ArithCoh.Zhang
