import FaltingsIfaceOmegaMetric
import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianGerm
import RequestProject.Archimedean.ComplexFibreScalarExteriorLaplacianIntegral

/-! # d6. Admissible metrics on line bundles over X_σ (arch lane, M14, row A03)

Faltings, *Calculus on arithmetic surfaces*, p. 394: "These metrics are admissible, which we
define to mean that their curvatures are multiples of μ." The curvature of a hermitian line
bundle is `curv = ∂∂̄ log ‖s‖²` for a local generating section `s` (p. 392), and
`∫ curv = 2πi deg` (p. 393). Hence the multiple is `deg L`.

## The interface

* `ArakelovAdmissibleOn U ℓ c` (local, frame level): `ℓ = log ‖e‖` for a frame `e` on the
  open set `U`, and `c₁ = c · μ_A / V` weakly on `U`: for every smooth `φ` supported in `U`,
  `∫ ℓ · Δ_F φ dμ_A = (c/V) ∫ φ dμ_A` (with the integrability of the left integrand).
  Here `Δ_F` is the HEAD Faltings Laplacian (`(∂∂̄/πi) φ = (Δ_F φ) μ_A`, chart coefficient
  `-(2π A)⁻¹ Δ_Euclid`) and `V = μ_A(X_σ)`. This is the convention of d2: d2's
  `OmegaAdmissible` (c₁(ω) = (2g-2) μ_A, unnormalized) is the case `c = (2g-2) V`
  (`ArakelovOmegaMetric.omegaAdmissible_iff`). For `A = μ_Ar`, `V = 1`.
* `ArakelovFramedMetric`: a hermitian metric on a line bundle over `X_σ`, presented by a
  covering family of frames with their log-norms.
* `ArakelovFramedMetric.Admissible M := ∃ c, AdmissibleOfDegree M c` — Faltings' definition.

## Closure (proved)

`tensor` (frames on intersections, log-norms add, degrees add), `inv` (log-norms and degree
negate), `scale` (metric multiplied by `α > 0`: log-norm `+ log α`, degree unchanged),
`pullback` along a refinement/reindexing of frames (restriction to open subsets, isometric
isomorphisms of framed bundles); also `ArakelovAdmissibleOn.add_harmonic` (changing a frame
by a Δ_F-harmonic log-norm, e.g. `log |f|` for a holomorphic unit `f`, keeps the degree).

## Deviations

1. Pullback along a finite morphism of curves `X' → X` is NOT covered: only one curve is in
   scope here and `f^* μ_X ≠ μ_{X'}`. Faltings uses pullback only along sections `B → X`
   (pp. 391), which is point evaluation of the metric, not a property of admissibility.
2. Admissibility is a property of the frame log-norms; a frame system is not tied here to a
   scheme-level `C.X.Modules` (there is no tensor product of HEAD coefficient metrics to tie
   `tensor` to). Instances: the constant metric on `O` (`arakelovConstantFramedMetric`), the
   d2 metric on ω (`ArakelovOmegaMetric.framed`), and the Green metric on `O(D)`
   (rr/FaltingsArakelovAdmissibleGreen.lean, G04).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

section Local
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovAdmissiblePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovAdmissiblePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovAdmissiblePointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- **d6, local form.** On the open set `U`, the log-norm `ℓ = log ‖e‖` of a frame has
curvature `c · μ_A / V` in the weak sense: for every smooth `φ` with support in `U`,
`ℓ · Δ_F φ` is integrable and `∫ ℓ · Δ_F φ dμ_A = (c / V) ∫ φ dμ_A`, `V = μ_A(X_σ)`. -/
def ArakelovAdmissibleOn (U : Set Pt) (ℓ : Pt → ℝ) (c : ℝ) : Prop :=
  ∀ φ : complexFibreSmoothScalarSubmodule C σ hSmooth, tsupport φ.val ⊆ U →
    Integrable (fun q => ((ℓ q : ℝ) : ℂ) * (LF φ).val q) μA ∧
      (∫ q, ((ℓ q : ℝ) : ℂ) * (LF φ).val q ∂μA) =
        ((c / Measure.real μA univ : ℝ) : ℂ) * ∫ q, φ.val q ∂μA

variable {C σ hSmooth P A}

theorem ArakelovAdmissibleOn.mono {U U' : Set Pt} {ℓ : Pt → ℝ} {c : ℝ}
    (h : ArakelovAdmissibleOn C σ hSmooth P A U ℓ c) (hU : U' ⊆ U) :
    ArakelovAdmissibleOn C σ hSmooth P A U' ℓ c :=
  fun φ hφ => h φ (hφ.trans hU)

/-- The Faltings Laplacian of `φ` vanishes off the topological support of `φ`. -/
theorem arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport
    (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) (q : Pt) (hq : q ∉ tsupport φ.val) :
    (LF φ).val q = 0 := by
  have hg : φ.val =ᶠ[𝓝 q] (complexFibreSmoothScalarConstant C σ hSmooth 0).val :=
    notMem_tsupport_iff_eventuallyEq.mp hq
  rw [complexFibreSmoothScalarFaltingsLaplacian_congr_germ C σ hSmooth A φ _ q hg,
    complexFibreSmoothScalarFaltingsLaplacian_constant]
  rfl

/-- Locality: only the values of `ℓ` on `U` matter. -/
theorem ArakelovAdmissibleOn.congr {U : Set Pt} {ℓ ℓ' : Pt → ℝ} {c : ℝ}
    (h : ArakelovAdmissibleOn C σ hSmooth P A U ℓ c)
    (heq : ∀ q ∈ U, ℓ q = ℓ' q) :
    ArakelovAdmissibleOn C σ hSmooth P A U ℓ' c := by
  intro φ hφ
  have hfun : (fun q => ((ℓ q : ℝ) : ℂ) * (LF φ).val q) =
      (fun q => ((ℓ' q : ℝ) : ℂ) * (LF φ).val q) := by
    funext q
    by_cases hq : q ∈ U
    · rw [heq q hq]
    · rw [arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport φ q (fun h => hq (hφ h)),
        mul_zero, mul_zero]
  obtain ⟨hi, he⟩ := h φ hφ
  exact ⟨hfun ▸ hi, hfun ▸ he⟩

/-- Tensor product: log-norms add, degrees add. -/
theorem ArakelovAdmissibleOn.add {U : Set Pt} {ℓ ℓ' : Pt → ℝ} {c c' : ℝ}
    (h : ArakelovAdmissibleOn C σ hSmooth P A U ℓ c)
    (h' : ArakelovAdmissibleOn C σ hSmooth P A U ℓ' c') :
    ArakelovAdmissibleOn C σ hSmooth P A U (ℓ + ℓ') (c + c') := by
  intro φ hφ
  obtain ⟨hi, he⟩ := h φ hφ
  obtain ⟨hi', he'⟩ := h' φ hφ
  have hfun : (fun q => (((ℓ + ℓ') q : ℝ) : ℂ) * (LF φ).val q) =
      (fun q => ((ℓ q : ℝ) : ℂ) * (LF φ).val q + ((ℓ' q : ℝ) : ℂ) * (LF φ).val q) := by
    funext q
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
  rw [hfun]
  refine ⟨hi.add hi', ?_⟩
  rw [integral_add hi hi', he, he', add_div, Complex.ofReal_add, add_mul]

/-- Dual bundle: log-norm and degree negate. -/
theorem ArakelovAdmissibleOn.neg {U : Set Pt} {ℓ : Pt → ℝ} {c : ℝ}
    (h : ArakelovAdmissibleOn C σ hSmooth P A U ℓ c) :
    ArakelovAdmissibleOn C σ hSmooth P A U (-ℓ) (-c) := by
  intro φ hφ
  obtain ⟨hi, he⟩ := h φ hφ
  have hfun : (fun q => (((-ℓ) q : ℝ) : ℂ) * (LF φ).val q) =
      (fun q => -(((ℓ q : ℝ) : ℂ) * (LF φ).val q)) := by
    funext q
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul]
  rw [hfun]
  refine ⟨hi.neg, ?_⟩
  rw [integral_neg, he, neg_div, Complex.ofReal_neg, neg_mul]

/-- `∫ Δ_F φ dμ_A = 0`. -/
theorem arakelovFaltingsLaplacian_integral_zero (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ q, (LF φ).val q ∂μA) = 0 := by
  change (∫ q, (2 / (Real.pi : ℂ)) * (complexFibreSmoothScalarLaplacian C σ hSmooth A φ).val q ∂μA) = 0
  rw [integral_const_mul, complexFibreSmoothScalarLaplacian_integral_zero, mul_zero]

/-- Scaling the metric by a constant factor `e^a` (log-norm `+ a`) keeps the degree. -/
theorem ArakelovAdmissibleOn.add_const {U : Set Pt} {ℓ : Pt → ℝ} {c : ℝ}
    (h : ArakelovAdmissibleOn C σ hSmooth P A U ℓ c) (a : ℝ) :
    ArakelovAdmissibleOn C σ hSmooth P A U (fun q => ℓ q + a) c := by
  intro φ hφ
  obtain ⟨hi, he⟩ := h φ hφ
  have hL : Integrable (fun q => (LF φ).val q) μA :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth _)
  have hfun : (fun q => (((ℓ q + a : ℝ)) : ℂ) * (LF φ).val q) =
      (fun q => ((ℓ q : ℝ) : ℂ) * (LF φ).val q + (a : ℂ) * (LF φ).val q) := by
    funext q
    simp only [Complex.ofReal_add, add_mul]
  rw [hfun]
  refine ⟨hi.add (hL.const_mul _), ?_⟩
  rw [integral_add hi (hL.const_mul _), integral_const_mul, arakelovFaltingsLaplacian_integral_zero,
    mul_zero, add_zero, he]

/-- A Δ_F-harmonic change of frame (`AdmissibleOn U h 0`, e.g. `h = log |f|` for a holomorphic
unit `f` on `U`) keeps the degree. -/
theorem ArakelovAdmissibleOn.add_harmonic {U : Set Pt} {ℓ h : Pt → ℝ} {c : ℝ}
    (hℓ : ArakelovAdmissibleOn C σ hSmooth P A U ℓ c)
    (hh : ArakelovAdmissibleOn C σ hSmooth P A U h 0) :
    ArakelovAdmissibleOn C σ hSmooth P A U (ℓ + h) c := by
  simpa using hℓ.add hh

/-- The constant log-norm (the trivial bundle with a constant metric) has degree `0`. -/
theorem arakelovAdmissibleOn_const (U : Set Pt) (a : ℝ) :
    ArakelovAdmissibleOn C σ hSmooth P A U (fun _ => a) 0 := by
  intro φ _
  have hL : Integrable (fun q => (LF φ).val q) μA :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth _)
  refine ⟨hL.const_mul _, ?_⟩
  rw [integral_const_mul, arakelovFaltingsLaplacian_integral_zero, zero_div, Complex.ofReal_zero,
    zero_mul, mul_zero]

/-! ### Metrized line bundles in local frames, and the interface d6 -/

variable (C σ) in
/-- A hermitian metric on a line bundle over `X_σ`, presented by a covering family of
frames `e_i` on open sets `dom i`, recorded through `logNorm i = log ‖e_i‖` on `dom i`. -/
structure ArakelovFramedMetric where
  ι : Type
  dom : ι → Set Pt
  isOpen_dom : ∀ i, IsOpen (dom i)
  cover : ∀ p : Pt, ∃ i, p ∈ dom i
  logNorm : ι → Pt → ℝ

variable (P A) in
/-- **d6** at a given degree: every frame log-norm has `c₁ = c · μ_A / V` on its domain. -/
def ArakelovFramedMetric.AdmissibleOfDegree (M : ArakelovFramedMetric C σ) (c : ℝ) : Prop :=
  ∀ i, ArakelovAdmissibleOn C σ hSmooth P A (M.dom i) (M.logNorm i) c

variable (P A) in
/-- **d6 `ArakelovAdmissible`** (Faltings p. 394): the curvature is a multiple of `μ`. -/
def ArakelovFramedMetric.Admissible (M : ArakelovFramedMetric C σ) : Prop :=
  ∃ c : ℝ, M.AdmissibleOfDegree P A c

namespace ArakelovFramedMetric

/-- Tensor product: frames `e_i ⊗ e'_j` on `dom i ∩ dom' j`. -/
def tensor (M N : ArakelovFramedMetric C σ) : ArakelovFramedMetric C σ where
  ι := M.ι × N.ι
  dom ij := M.dom ij.1 ∩ N.dom ij.2
  isOpen_dom ij := (M.isOpen_dom ij.1).inter (N.isOpen_dom ij.2)
  cover p := by
    obtain ⟨i, hi⟩ := M.cover p
    obtain ⟨j, hj⟩ := N.cover p
    exact ⟨(i, j), hi, hj⟩
  logNorm ij := M.logNorm ij.1 + N.logNorm ij.2

/-- Dual bundle: frames `e_i^∨`, `‖e_i^∨‖ = ‖e_i‖⁻¹`. -/
def inv (M : ArakelovFramedMetric C σ) : ArakelovFramedMetric C σ where
  ι := M.ι
  dom := M.dom
  isOpen_dom := M.isOpen_dom
  cover := M.cover
  logNorm i := -M.logNorm i

/-- The metric multiplied by the constant `e^a`. -/
def scale (M : ArakelovFramedMetric C σ) (a : ℝ) : ArakelovFramedMetric C σ where
  ι := M.ι
  dom := M.dom
  isOpen_dom := M.isOpen_dom
  cover := M.cover
  logNorm i q := M.logNorm i q + a

/-- Pullback along a refinement: new frames on `W k ⊆ dom (e k)` are restrictions of old
frames (restriction to open subsets; transport along isometric isomorphisms of framed
bundles). -/
def pullback (M : ArakelovFramedMetric C σ) {κ : Type} (W : κ → Set Pt)
    (hW : ∀ k, IsOpen (W k)) (hcov : ∀ p : Pt, ∃ k, p ∈ W k) (e : κ → M.ι) :
    ArakelovFramedMetric C σ where
  ι := κ
  dom := W
  isOpen_dom := hW
  cover := hcov
  logNorm k := M.logNorm (e k)

variable {M N : ArakelovFramedMetric C σ}

theorem tensor_admissibleOfDegree {c c' : ℝ} (hM : M.AdmissibleOfDegree P A c)
    (hN : N.AdmissibleOfDegree P A c') :
    (M.tensor N).AdmissibleOfDegree P A (c + c') := fun ij =>
  ((hM ij.1).mono Set.inter_subset_left).add ((hN ij.2).mono Set.inter_subset_right)

theorem inv_admissibleOfDegree {c : ℝ} (hM : M.AdmissibleOfDegree P A c) :
    M.inv.AdmissibleOfDegree P A (-c) := fun i => (hM i).neg

theorem scale_admissibleOfDegree {c : ℝ} (hM : M.AdmissibleOfDegree P A c) (a : ℝ) :
    (M.scale a).AdmissibleOfDegree P A c := fun i => (hM i).add_const a

theorem pullback_admissibleOfDegree {c : ℝ} (hM : M.AdmissibleOfDegree P A c)
    {κ : Type} (W : κ → Set Pt) (hW : ∀ k, IsOpen (W k)) (hcov : ∀ p : Pt, ∃ k, p ∈ W k)
    (e : κ → M.ι) (hWe : ∀ k, W k ⊆ M.dom (e k)) :
    (M.pullback W hW hcov e).AdmissibleOfDegree P A c := fun k => (hM (e k)).mono (hWe k)

theorem Admissible.tensor (hM : M.Admissible P A) (hN : N.Admissible P A) :
    (M.tensor N).Admissible P A := by
  obtain ⟨c, hc⟩ := hM
  obtain ⟨c', hc'⟩ := hN
  exact ⟨c + c', tensor_admissibleOfDegree hc hc'⟩

theorem Admissible.inv (hM : M.Admissible P A) : M.inv.Admissible P A := by
  obtain ⟨c, hc⟩ := hM
  exact ⟨-c, inv_admissibleOfDegree hc⟩

theorem Admissible.scale (hM : M.Admissible P A) (a : ℝ) :
    (M.scale a).Admissible P A := by
  obtain ⟨c, hc⟩ := hM
  exact ⟨c, scale_admissibleOfDegree hc a⟩

theorem Admissible.pullback (hM : M.Admissible P A)
    {κ : Type} (W : κ → Set Pt) (hW : ∀ k, IsOpen (W k)) (hcov : ∀ p : Pt, ∃ k, p ∈ W k)
    (e : κ → M.ι) (hWe : ∀ k, W k ⊆ M.dom (e k)) :
    (M.pullback W hW hcov e).Admissible P A := by
  obtain ⟨c, hc⟩ := hM
  exact ⟨c, pullback_admissibleOfDegree hc W hW hcov e hWe⟩

end ArakelovFramedMetric

variable (C σ) in
/-- **Instance**: the trivial bundle `O` with the constant metric `‖1‖ = e^a`. -/
def arakelovConstantFramedMetric (a : ℝ) : ArakelovFramedMetric C σ where
  ι := Unit
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  cover _ := ⟨(), Set.mem_univ _⟩
  logNorm _ _ := a

theorem arakelovConstantFramedMetric_admissibleOfDegree (a : ℝ) :
    (arakelovConstantFramedMetric C σ a).AdmissibleOfDegree P A 0 := fun _ =>
  arakelovAdmissibleOn_const Set.univ a

theorem arakelovConstantFramedMetric_admissible (a : ℝ) :
    (arakelovConstantFramedMetric C σ a).Admissible P A :=
  ⟨0, arakelovConstantFramedMetric_admissibleOfDegree a⟩

end Local

/-! ### The d2 instance: the residue metric on ω -/

section Omega
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovAdmissibleOmegaTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovAdmissibleOmegaMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ

/-- The log-norm of `dz_c` (frame of ω on the cotangent frame domain of `c`). -/
def ArakelovOmegaMetric.frameLogNorm (M : ArakelovOmegaMetric C σ hSmooth P A hConnected)
    (c q : Pt) : ℝ :=
  if h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c then
    Real.log (M.norm q (arakelovOmegaFrameDifferential C σ hSmooth c q h))
  else 0

/-- **d2 as a framed metric**: frames `dz_c` on the cotangent frame domains. -/
def ArakelovOmegaMetric.framed (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) :
    ArakelovFramedMetric C₀ σ where
  ι := Pt
  dom c := {q : Pt | q.val default ∈ cotangentFrameDom C₀ σ hSmooth c}
  isOpen_dom c := complexRationalPoint_isOpen_preimage_open C₀ σ (cotangentFrameDom C₀ σ hSmooth c)
  cover p := ⟨p, cotangentFrameDom_mem C₀ σ hSmooth p⟩
  logNorm c := M.frameLogNorm C σ hSmooth P A hConnected c

/-- **d6 ⇒ d2.** If the framed ω metric is admissible of degree `(2g-2)·V`, then d2's
`OmegaAdmissible` holds. -/
theorem ArakelovOmegaMetric.omegaAdmissible_of_framed
    (M : ArakelovOmegaMetric C σ hSmooth P A hConnected)
    (h : (M.framed C σ hSmooth P A hConnected).AdmissibleOfDegree P A
      ((2 * (ArakelovOmegaMetric.genus C : ℝ) - 2) *
        Measure.real (complexFibreGlobalAreaMeasure C₀ σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)) :
    M.OmegaAdmissible := by
  intro c φ hφ
  have h1 := (h c φ (by exact hφ)).2
  change (∫ q, ((M.frameLogNorm C σ hSmooth P A hConnected c q : ℝ) : ℂ) *
      (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth A φ).val q ∂_) = _ at h1
  unfold ArakelovOmegaMetric.frameLogNorm at h1
  rw [h1]
  rcases isEmpty_or_nonempty Pt with he | ⟨⟨q0⟩⟩
  · have hz : complexFibreGlobalAreaMeasure C₀ σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A = 0 :=
      Measure.eq_zero_of_isEmpty _
    simp [hz]
  · have hV := complexFibreGlobalAreaMeasure_real_univ_ne_zero C₀ σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) P A q0
    rw [mul_div_assoc, div_self hV, mul_one]
    push_cast
    rfl

/-- **d2 ⇒ d6** (given the integrability of the log-norms against Laplacians of tests, which
is part of d6 but not of d2). -/
theorem ArakelovOmegaMetric.framed_admissibleOfDegree_of_omegaAdmissible
    (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) (hM : M.OmegaAdmissible)
    (hint : ∀ (c : Pt) (φ : complexFibreSmoothScalarSubmodule C₀ σ hSmooth),
      tsupport φ.val ⊆ {q : Pt | q.val default ∈ cotangentFrameDom C₀ σ hSmooth c} →
      Integrable (fun q => ((M.frameLogNorm C σ hSmooth P A hConnected c q : ℝ) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth A φ).val q)
        (complexFibreGlobalAreaMeasure C₀ σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) :
    (M.framed C σ hSmooth P A hConnected).AdmissibleOfDegree P A
      ((2 * (ArakelovOmegaMetric.genus C : ℝ) - 2) *
        Measure.real (complexFibreGlobalAreaMeasure C₀ σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) P A) univ) := by
  intro c φ hφ
  refine ⟨hint c φ hφ, ?_⟩
  have h1 := hM c φ hφ
  change (∫ q, ((M.frameLogNorm C σ hSmooth P A hConnected c q : ℝ) : ℂ) *
      (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth A φ).val q ∂_) = _
  unfold ArakelovOmegaMetric.frameLogNorm
  rw [h1]
  rcases isEmpty_or_nonempty Pt with he | ⟨⟨q0⟩⟩
  · have hz : complexFibreGlobalAreaMeasure C₀ σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A = 0 :=
      Measure.eq_zero_of_isEmpty _
    simp [hz]
  · have hV := complexFibreGlobalAreaMeasure_real_univ_ne_zero C₀ σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) P A q0
    rw [mul_div_assoc, div_self hV, mul_one]
    push_cast
    rfl

end Omega
end ArithCoh.Faltings.RiemannRochConstruction
