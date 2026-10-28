module

public import RequestProject.Jorgenson.ForwardDeligneSerreActual
public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyGram
public import RequestProject.Jorgenson.ForwardDeligneSerreSpectral

/-!
# Serre duality on Gram determinants: the metric independence of the Serre pairing

The analytic Serre pairing `S(u, t) = ∫ α_u ∧ t` between Dolbeault `H¹(X_σ, L)` and the
complementary holomorphic sections `t ∈ H⁰(X_σ, K ⊗ L⁻¹)` does not depend on the metric data
`(A, H)` (the partition `P` fixed):

* `complexFibreOpenFormDolbeaultClass_smoothRepresentative`: the original smooth
  harmonic representative of `u` (for any `(A, H)`) represents `u` in Dolbeault cohomology;
* `serreOrientedIntegral`: the literal `H`-free integral `Σᵢ ∫ ρᵢ (αᵢ · tᵢ)`;
  `analyticSerrePairing_eq_serreOrientedIntegral`: `S_{A,H}(u,t) = 2i · ∫ α_{A,H}(u) · t`;
* `serreOrientedIntegral_dbar`: boundaries pair to zero (Stokes, already on the branch);
* `analyticSerrePairing_metric_independent`, `serreOneNormalized_metric_independent`.

Combined with the Hermitian structure of the pairing (`serreOneNormalized_isHermitian`: the
pairing is `⟪φ t, u⟫` with `φ = eC⁻¹` and `⟪t, t'⟫_{H⁰(L')} = ⟪φ t', φ t⟫_{H¹(L)}`), an abstract
Gram identity (`det_gram_mul_det_gram_eq_normSq`)

  `det G_{H¹}(γ) · det G_{H⁰(L')}(β) = |det (S(γᵢ, βⱼ))|²`

gives the **Serre isometry on Gram determinants**: for any two metric data `(A, H)`,
`(A₁, H₁)` (same `P`) and fixed bases `γ` of `H¹(L)`, `β` of `H⁰(K ⊗ L⁻¹)`,

  `log det G¹_{A₁,H₁}(γ) − log det G¹_{A,H}(γ) = log det Gᶜ_{A,H}(β) − log det Gᶜ_{A₁,H₁}(β)`

(`log_gram_h1_sub_eq_log_gram_complementary_sub`), where `Gᶜ` is the Gram matrix in the actual
L² metric `Σᵢ ∫ ρᵢ conj(tᵢ) t'ᵢ / Hᵢ` of `H⁰(K ⊗ L⁻¹)` (fibre metric `(A H)⁻¹` on `K ⊗ L⁻¹`, area
`A`; `complementaryL2_inner_eq`). This is the `hH1` input of
`spectralNorm_lineMetric_final` with `H⁰(L')` realized as the complementary sections.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneLineAnomaly
open scoped InnerProductSpace ComplexConjugate Matrix

namespace ArithCoh.Jorgenson.DeligneSerreDual

/-! ### An abstract Gram identity for a Hermitian (Serre) pairing -/

section AbstractGram

variable {n : Type*} [Fintype n] [DecidableEq n]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [DecidableEq n] in
/-- The mixed Gram matrix `⟪γᵢ, wⱼ⟫` in an orthonormal basis: `Γᴴ B`. -/
theorem mixedGram_eq_conjTranspose_mul (e : OrthonormalBasis n ℂ V) (γ w : n → V) :
    (Matrix.of fun i j => ⟪γ i, w j⟫_ℂ) =
      (e.toBasis.toMatrix γ)ᴴ * e.toBasis.toMatrix w := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, RCLike.star_def, inner_conj_symm]
  exact (e.sum_inner_mul_inner (γ i) (w j)).symm

/-- **Abstract Gram identity.** Let `φ : W ≃ₗ⋆ V` with `⟪w, w'⟫_W = ⟪φ w', φ w⟫_V` and let
`M i j = ⟪φ (β j), γ i⟫` (the Hermitian Serre pairing of `γ i` and `β j`). Then
`det G(γ) · det G(β) = |det M|²`. -/
theorem det_gram_mul_det_gram_eq_normSq (e : OrthonormalBasis n ℂ V) (φ : W ≃ₗ⋆[ℂ] V)
    (hφ : ∀ w w' : W, ⟪w, w'⟫_ℂ = ⟪φ w', φ w⟫_ℂ) (γ : n → V) (β : n → W) :
    (gram γ).det * (gram β).det =
      ((Complex.normSq (Matrix.of fun i j => ⟪φ (β j), γ i⟫_ℂ).det : ℝ) : ℂ) := by
  have hβ : gram β = (gram (fun i => φ (β i)))ᵀ := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.transpose_apply, hφ]
  have hM : (Matrix.of fun i j => ⟪φ (β j), γ i⟫_ℂ) =
      ((Matrix.of fun i j => ⟪γ i, φ (β j)⟫_ℂ)ᴴ)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, inner_conj_symm]
  rw [hβ, Matrix.det_transpose, hM, Matrix.det_transpose, Matrix.det_conjTranspose,
    mixedGram_eq_conjTranspose_mul e, det_gram_eq_normSq e, det_gram_eq_normSq e,
    Matrix.det_mul, Matrix.det_conjTranspose, ← Module.Basis.det_apply,
    ← Module.Basis.det_apply]
  simp only [star_mul', RCLike.star_def, Complex.normSq_mul, Complex.normSq_conj]
  push_cast
  ring

end AbstractGram

/-! ### The Dolbeault class of the smooth harmonic representative -/

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance serreDualGramPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth L
local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "eH" => complexFibreIntegratedH1LinearEquivHarmonic C σ hSmooth L P A H
local notation "Graph" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H
local notation "rep" => complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
local notation "cls" => complexFibreOpenFormDolbeaultClass C σ hSmooth L

local instance serreDualGramFormAddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance serreDualGramFormHasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

local instance serreDualGramGraphModule : Module ℂ Graph := Submodule.module Graph
local instance serreDualGramHarmonicModule : Module ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.module (LinearMap.ker (Dstar).toLinearMap)
local instance serreDualGramGraphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph
local instance serreDualGramHarmonicInnerProductSpace :
    InnerProductSpace ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.innerProductSpace (LinearMap.ker (Dstar).toLinearMap)

/-- `eH` sends the Dolbeault class of the smooth representative of `g` to `g`. -/
theorem eH_cls_smoothRepresentative (g : Harm) : eH (cls (rep g)) = g := by
  have h1 : cls (rep g) = complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L
      (Submodule.Quotient.mk (rep g)) := rfl
  have h2 : (LinearEquiv.ofBijective (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
      (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)).symm (cls (rep g)) =
      Submodule.Quotient.mk (rep g) := by
    rw [LinearEquiv.symm_apply_eq, h1]
    rfl
  have h3 : complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H (cls (rep g)) =
      (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H).symm g := by
    change complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A H
      ((LinearEquiv.ofBijective (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
        (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)).symm (cls (rep g))) = _
    rw [h2, complexFibreIntegratedWeakL2H1EquivHarmonicOne_symm_apply]
    change Submodule.Quotient.mk (complexFibreSmoothFormToL2 C σ hSmooth L P H (rep g)) = _
    rw [complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2]
    rfl
  change complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H
    (complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H (cls (rep g))) = g
  rw [h3, LinearEquiv.apply_symm_apply]

/-- **The smooth harmonic representative represents the class.** For any metric data
`(A, H)`, the original smooth harmonic representative of `u` has Dolbeault class `u`. -/
theorem complexFibreOpenFormDolbeaultClass_smoothRepresentative (u : H1) :
    cls (rep (eH u)) = u := by
  apply (eH).injective
  exact eH_cls_smoothRepresentative C σ hSmooth L P A H (eH u)

/-! ### The metric-free oriented Serre integral -/

/-- The literal oriented integral `Σᵢ ∫ ρᵢ (αᵢ · tᵢ)` of an original smooth `(0,1)`-form
against a complementary holomorphic section (the factor `2i` of `dz̄ ∧ dz` omitted). It involves
no metric or area density. -/
def serreOrientedIntegral (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : Comp) : ℂ :=
  ∑ i : P.frames, ∫ z, (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
    (complexFibreOriginalFormCoefficient C σ hSmooth L α i.val z * t.val i.val z)

/-- The smooth representative of the harmonic vector built from `t` is the inverse-metric
form of `t`. -/
theorem smoothRepresentative_complementaryToHarmonic (t : Comp) :
    rep (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t) =
      complexFibreComplementaryInverseMetricForm C σ hSmooth L H t :=
  (complexFibreIntegratedHarmonicOne_smoothRepresentative_unique C σ hSmooth L P A H _ _
    (complexFibreComplementaryHolomorphicToHarmonicOne_input C σ hSmooth L P A H t).symm).symm

/-- The harmonic Serre pairing against the harmonic vector of `t` is `2i` times the
metric-free oriented integral. -/
theorem harmonicSerrePairing_complementary_eq (α : complexFibreOpenSmoothLineOneSubmodule
    C σ hSmooth L ⊤) (t : Comp) :
    complexFibreHarmonicSerrePairing C σ hSmooth L P A H α
        (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t) =
      (2 * Complex.I) * serreOrientedIntegral C σ hSmooth L P α t := by
  rw [complexFibreHarmonicSerrePairing, smoothRepresentative_complementaryToHarmonic]
  unfold complexFibreSmoothMetricConjugateSerrePairing serreOrientedIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [complexFibreSupportedMetricConjugateSerreDensity,
    complexFibreComplementaryInverseMetricForm_metricConjugate, complementary_wedge_coefficient]
  ring

/-- Boundaries pair to zero against complementary holomorphic sections (Stokes). -/
theorem serreOrientedIntegral_dbar (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (t : Comp) :
    serreOrientedIntegral C σ hSmooth L P (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) t = 0 := by
  let A₀ := complexFibreSmoothAreaDensityOfPartition C σ hSmooth L P
  let H₀ := complexFibreSmoothLineCoefficientMetricOfPartition C σ hSmooth L P
  have h := complexFibreHarmonicSerrePairing_dbar C σ hSmooth L P A₀ H₀ f
    (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A₀ H₀ t)
  rw [harmonicSerrePairing_complementary_eq] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- The oriented integral is linear in the form (through its Hermitian expression). -/
theorem serreOrientedIntegral_add_smul
    (α β : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (c : ℂ) (t : Comp) :
    serreOrientedIntegral C σ hSmooth L P (α + c • β) t =
      serreOrientedIntegral C σ hSmooth L P α t + c * serreOrientedIntegral C σ hSmooth L P β t := by
  let A := complexFibreSmoothAreaDensityOfPartition C σ hSmooth L P
  let H := complexFibreSmoothLineCoefficientMetricOfPartition C σ hSmooth L P
  have h2i : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have key : ∀ γ, (2 * Complex.I) * serreOrientedIntegral C σ hSmooth L P γ t =
      (2 * Complex.I) * ⟪complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
          (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t).val,
        complexFibreSmoothFormToL2 C σ hSmooth L P H γ⟫_ℂ := fun γ => by
    rw [← harmonicSerrePairing_complementary_eq C σ hSmooth L P A H,
      complexFibreHarmonicSerrePairing_eq_inner]
  apply mul_left_cancel₀ h2i
  rw [mul_add, key, key, mul_left_comm, key, map_add, map_smul, inner_add_right,
    inner_smul_right]
  ring

/-- **The analytic Serre pairing is the oriented integral of the smooth harmonic
representative**: `S_{A,H}(u, t) = 2i ∫ α_{A,H}(u) · t`. -/
theorem analyticSerrePairing_eq_serreOrientedIntegral (u : H1) (t : Comp) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t =
      (2 * Complex.I) * serreOrientedIntegral C σ hSmooth L P (rep (eH u)) t := by
  rw [complexFibreIntegratedAnalyticSerrePairing_eq_orientedIntegral,
    harmonicSerrePairing_complementary_eq]
  rfl

/-- The oriented integral only depends on the Dolbeault class. -/
theorem serreOrientedIntegral_eq_of_cls_eq
    (α β : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (h : cls α = cls β)
    (t : Comp) :
    serreOrientedIntegral C σ hSmooth L P α t = serreOrientedIntegral C σ hSmooth L P β t := by
  have h0 : cls (α + (-1 : ℂ) • β) = 0 := by
    rw [map_add, map_smul, h, neg_one_smul, add_neg_cancel]
  obtain ⟨f, hf⟩ := (complexFibreOpenFormDolbeaultClass_eq_zero_iff C σ hSmooth L _).mp h0
  have := serreOrientedIntegral_dbar C σ hSmooth L P f t
  rw [hf, serreOrientedIntegral_add_smul C σ hSmooth L P] at this
  linear_combination this

/-- **Metric independence of the analytic Serre pairing.** For the same partition `P`, the
pairing `H¹(X_σ, L) × H⁰(X_σ, K ⊗ L⁻¹) → ℂ` is the same for any two metric data. -/
theorem analyticSerrePairing_metric_independent
    (A₁ : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H₁ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : H1) (t : Comp) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A₁ H₁ u t =
      complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t := by
  rw [analyticSerrePairing_eq_serreOrientedIntegral,
    analyticSerrePairing_eq_serreOrientedIntegral]
  refine congrArg (fun z => (2 * Complex.I) * z)
    (serreOrientedIntegral_eq_of_cls_eq C σ hSmooth L P _ _ ?_ t)
  exact (complexFibreOpenFormDolbeaultClass_smoothRepresentative C σ hSmooth L P A₁ H₁ u).trans
    (complexFibreOpenFormDolbeaultClass_smoothRepresentative C σ hSmooth L P A H u).symm

theorem serreOneNormalized_metric_independent
    (A₁ : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H₁ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : H1) (t : Comp) :
    DeligneSerre.serreOneNormalized C σ hSmooth L P A₁ H₁ u t =
      DeligneSerre.serreOneNormalized C σ hSmooth L P A H u t := by
  change (2 * Complex.I)⁻¹ *
      complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A₁ H₁ u t =
    (2 * Complex.I)⁻¹ * complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t
  rw [analyticSerrePairing_metric_independent C σ hSmooth L P A H A₁ H₁]

/-! ### Gram determinants -/

local notation "Wc" => DeligneSerre.ComplementaryL2 C σ hSmooth L P A H
local notation "n1" => Module.finrank ℂ H1
local notation "b1" => complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A H

/-- **Serre on Gram determinants at one metric:**
`det G¹(γ) · det Gᶜ(β) = |det S(γᵢ, βⱼ)|²`, `S = serreOneNormalized`. -/
theorem det_gram_h1_mul_det_gram_complementary (γ : Fin n1 → H1) (β : Fin n1 → Wc) :
    (gram γ).det * (gram β).det =
      ((Complex.normSq (Matrix.of fun i j =>
        DeligneSerre.serreOneNormalized C σ hSmooth L P A H (γ i) (β j)).det : ℝ) : ℂ) := by
  rw [det_gram_mul_det_gram_eq_normSq b1 (DeligneSerre.complementaryPartner C σ hSmooth L P A H)
    (DeligneSerre.complementaryL2_inner C σ hSmooth L P A H) γ β]
  congr 4
  ext i j
  exact (DeligneSerre.serreOneNormalized_apply C σ hSmooth L P A H (γ i) (β j)).symm

theorem log_sub_eq_of_mul_eq {x0 x1 y0 y1 : ℝ} (p0 : 0 < x0) (p1 : 0 < x1) (q0 : 0 < y0)
    (q1 : 0 < y1) (h : x1 * y1 = x0 * y0) :
    Real.log x1 - Real.log x0 = Real.log y0 - Real.log y1 := by
  have := congrArg Real.log h
  rw [Real.log_mul p1.ne' q1.ne', Real.log_mul p0.ne' q0.ne'] at this
  linarith

theorem log_sub_eq_of_mul_eq_complex {x0 x1 y0 y1 : ℂ} (p0 : 0 < x0.re) (p1 : 0 < x1.re)
    (q0 : 0 < y0.re) (q1 : 0 < y1.re) (hx0 : x0 = (x0.re : ℂ)) (hx1 : x1 = (x1.re : ℂ))
    (hy0 : y0 = (y0.re : ℂ)) (hy1 : y1 = (y1.re : ℂ)) (h : x1 * y1 = x0 * y0) :
    Real.log x1.re - Real.log x0.re = Real.log y0.re - Real.log y1.re := by
  refine log_sub_eq_of_mul_eq p0 p1 q0 q1 ?_
  rw [hx0, hx1, hy0, hy1] at h
  exact_mod_cast h

/-- The complementary sections have dimension `h¹`. -/
theorem finrank_complementaryL2 : Module.finrank ℂ Wc = n1 :=
  complexFibreComplementaryHolomorphic_finrank_eq_h1 C σ hSmooth L P A H

/-- An orthonormal basis of `H⁰(K ⊗ L⁻¹)` with its L² metric, indexed like `H¹`. -/
def complementaryL2OrthonormalBasis : OrthonormalBasis (Fin n1) ℂ Wc :=
  (stdOrthonormalBasis ℂ Wc).reindex (finCongr (finrank_complementaryL2 C σ hSmooth L P A H))

/-- The family `β` of complementary sections, read in `H⁰(K ⊗ L⁻¹)` with the L² metric of
`(A, H)`. -/
abbrev compL2Family (β : Fin n1 → Comp) : Fin n1 → Wc :=
  fun i => (DeligneSerre.ComplementaryL2.toComp C σ hSmooth L P A H).symm (β i)

/-- A basis of the complementary sections has positive Gram determinant in the L² metric. -/
theorem det_gram_complementary_pos (β : Module.Basis (Fin n1) ℂ Comp) :
    0 < (gram (compL2Family C σ hSmooth L P A H β)).det.re := by
  have h := det_gram_basis_pos (complementaryL2OrthonormalBasis C σ hSmooth L P A H)
    (β.map (DeligneSerre.ComplementaryL2.toComp C σ hSmooth L P A H).symm)
  rwa [Module.Basis.coe_map] at h

theorem det_gram_complementary_ofReal (β : Fin n1 → Comp) :
    (gram (compL2Family C σ hSmooth L P A H β)).det =
      (((gram (compL2Family C σ hSmooth L P A H β)).det.re : ℝ) : ℂ) :=
  det_gram_ofReal (complementaryL2OrthonormalBasis C σ hSmooth L P A H) _

/-- **Serre isometry on Gram determinants (`hH1`-type).** For two metric data `(A, H)`,
`(A₁, H₁)` with the same partition, a fixed basis `γ` of Dolbeault `H¹(L)` and a fixed basis
`β` of `H⁰(K ⊗ L⁻¹)`:
`log det G¹_{A₁,H₁}(γ) − log det G¹_{A,H}(γ) = log det Gᶜ_{A,H}(β) − log det Gᶜ_{A₁,H₁}(β)`. -/
theorem log_gram_h1_sub_eq_log_gram_complementary_sub
    (A₁ : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H₁ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (γ : Module.Basis (Fin n1) ℂ H1) (β : Module.Basis (Fin n1) ℂ Comp) :
    Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A₁ H₁) γ).det.re -
        Real.log (gram (V := H1) γ).det.re =
      Real.log (gram (compL2Family C σ hSmooth L P A H β)).det.re -
        Real.log (gram (compL2Family C σ hSmooth L P A₁ H₁ β)).det.re := by
  have e0 := det_gram_h1_mul_det_gram_complementary C σ hSmooth L P A H γ
    (compL2Family C σ hSmooth L P A H β)
  have e1 := det_gram_h1_mul_det_gram_complementary C σ hSmooth L P A₁ H₁ γ
    (compL2Family C σ hSmooth L P A₁ H₁ β)
  have hM : (Matrix.of fun i j => DeligneSerre.serreOneNormalized C σ hSmooth L P A₁ H₁ (γ i)
        (compL2Family C σ hSmooth L P A₁ H₁ β j)) =
      Matrix.of fun i j => DeligneSerre.serreOneNormalized C σ hSmooth L P A H (γ i)
        (compL2Family C σ hSmooth L P A H β j) := by
    ext i j
    exact serreOneNormalized_metric_independent C σ hSmooth L P A H A₁ H₁ _ _
  have e1' := (e1.trans (congrArg (fun M : Matrix (Fin n1) (Fin n1) ℂ =>
    ((Complex.normSq M.det : ℝ) : ℂ)) hM)).trans e0.symm
  have p0 := det_gram_basis_pos b1 γ
  have p1 := det_gram_basis_pos (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A₁ H₁) γ
  have q0 := det_gram_complementary_pos C σ hSmooth L P A H β
  have q1 := det_gram_complementary_pos C σ hSmooth L P A₁ H₁ β
  exact log_sub_eq_of_mul_eq_complex p0 p1 q0 q1 (det_gram_ofReal b1 γ)
    (det_gram_ofReal (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A₁ H₁) γ)
    (det_gram_complementary_ofReal C σ hSmooth L P A H β)
    (det_gram_complementary_ofReal C σ hSmooth L P A₁ H₁ β) e1'

end ArithCoh.Jorgenson.DeligneSerreDual
