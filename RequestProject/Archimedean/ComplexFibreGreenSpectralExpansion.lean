module

public import RequestProject.Archimedean.ComplexFibreGreenSpectralHilbert
public import RequestProject.Archimedean.ComplexFibreScalarMeanZeroInverse
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianGerm
public import RequestProject.Archimedean.ComplexFibreScalarExteriorLaplacianIntegral
public import RequestProject.Archimedean.ComplexFibreNormalizedGreenPotential
public import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen

/-!
# G02: spectrum of the scalar Laplacian of `μ_A` and the L² expansion of the Green function

Faltings, *Calculus on arithmetic surfaces*, pp. 393–394 (and p. 399): `Δ` has kernel the
constants, discrete spectrum `0 = λ₀ < λ₁ ≤ …` with an orthonormal eigenbasis `φ_m` of
`L²(X, μ)`, and `g(P,Q) = -Σ_{m≥1} λ_m⁻¹ φ_m(P) conj(φ_m(Q))`, "in the sense that the two
sides become equal after convolution with some nice function".

Everything here is for an ARBITRARY smooth positive area density `A` (μ_Ar is M3); the
measure `μ_A` need not have mass one. The operator is the HEAD closed scalar operator
`L = ∂̄*∂̄` (`complexFibreScalarPositiveDbar`) on `L²(μ_A)`; Faltings' Laplacian is
`Δ_F = (2/π) L` (`complexFibreScalarPositiveDbar_smooth_faltings`, coefficient
`-(2π A)⁻¹ Δ_Euclid` in every chart).

* `arakelovScalarEigenbasis`: a Hilbert basis of `L²(μ_A)` of eigenvectors of `L`;
  `arakelovFaltingsEigenvalue a ≥ 0` is the eigenvalue of `Δ_F`
  (`arakelovScalarEigenbasis_positiveGraph`).
* discreteness: `arakelovFaltingsEigenvalue_finite_le` (finitely many below any bound,
  hence finite multiplicities); `arakelovFaltingsSpectralGap` (a positive `λ₁`).
* kernel: `arakelovFaltingsEigenvalue_eq_zero_iff` (eigenvalue zero iff the eigenvector is
  constant; uses `hConnected`).
* `arakelovScalarGreenOperator 𝒢`: the bounded operator `-(Δ_F)⁻¹ ∘ (projection onto
  ker Δ_F^⊥)`; `arakelovScalarGreenOperator_hasSum`: for EVERY `f ∈ L²`,
  `𝒢 f = -Σ_a λ_a⁻¹ ⟪φ_a, f⟫ φ_a` (the `λ_a = 0` terms are `0`).
* `arakelovScalarGreenOperator_kernel`: for every smooth `t`, `𝒢 (Δ_F t)` is the class of
  `q ↦ ∫ g(q,p) (Δ_F t)(p) dμ(p)` with `g(q,p) = -u_q(p)`, `u_q` the HEAD normalized
  potential; `g(q,p) = log G_A(q,p)` for `p ≠ q`
  (`arakelovGreenKernel_eq_log_of_ne`). Together with the expansion this is the printed
  identity after convolution with the nice functions `Δ_F t`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set InnerProductSpace Module.End
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovGreenSpectralPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovGreenSpectralPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovGreenSpectralPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "R" => complexFibreScalarWeakResolvent C σ hSmooth P A
local notation "Nperp" => complexFibreScalarPositiveKernelComplement C σ hSmooth P A
local notation "G" => complexFibreScalarReducedInverse C σ hSmooth P A

/-! ### The eigenbasis -/

/-- The Hilbert eigenbasis of the compact self-adjoint injective resolvent `(1 + L)⁻¹`. -/
def arakelovScalarEigenbasis :
    HilbertBasis (ArakelovEigenbasisIndex (complexFibreScalarWeakResolvent C σ hSmooth P A)) ℂ E :=
  arakelovCompactEigenbasis R (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_injective C σ hSmooth P A)

/-- The index type of the eigenbasis. -/
abbrev ArakelovScalarIndex := ArakelovEigenbasisIndex (complexFibreScalarWeakResolvent C σ hSmooth P A)

local notation "B" => arakelovScalarEigenbasis C σ hSmooth P A
local notation "I" => ArakelovScalarIndex C σ hSmooth P A

theorem arakelovScalarEigenbasis_resolvent (a : I) :
    R (B a) = ((a.1.re : ℝ) : ℂ) • B a :=
  arakelovCompactEigenbasis_apply R _ _ _ a

theorem arakelovScalarEigenbasis_resolventValue_ne_zero (a : I) : a.1.re ≠ 0 := by
  intro h
  apply arakelovCompactEigenbasis_eigenvalue_ne_zero R
    (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_injective C σ hSmooth P A) a
  rw [← arakelovCompactEigenbasis_eigenvalue_real R
    (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_injective C σ hSmooth P A) a, h, Complex.ofReal_zero]

/-- The eigenvalue of `L = ∂̄*∂̄` on the basis vector `a`. -/
def arakelovScalarEigenvalue (a : I) : ℝ := (a.1.re)⁻¹ - 1

/-- **The eigenvalue of Faltings' Laplacian** `Δ_F = (2/π) L` on the basis vector `a`. -/
def arakelovFaltingsEigenvalue (a : I) : ℝ := (2 / Real.pi) * arakelovScalarEigenvalue C σ hSmooth P A a

/-- The basis vector is a genuine eigenvector of the closed operator `L`. -/
theorem arakelovScalarEigenbasis_positiveGraph (a : I) :
    (B a, ((arakelovScalarEigenvalue C σ hSmooth P A a : ℝ) : ℂ) • B a) ∈ (L).graph := by
  have hμ : ((a.1.re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (arakelovScalarEigenbasis_resolventValue_ne_zero C σ hSmooth P A a)
  have h := complexFibreScalarWeakResolvent_mem_positiveGraph C σ hSmooth P A
    (((a.1.re : ℝ) : ℂ)⁻¹ • B a)
  have hR : R (((a.1.re : ℝ) : ℂ)⁻¹ • B a) = B a := by
    rw [map_smul, arakelovScalarEigenbasis_resolvent, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hR] at h
  convert h using 2
  rw [arakelovScalarEigenvalue, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one,
    sub_smul, one_smul]

theorem arakelovScalarEigenvalue_nonneg (a : I) : 0 ≤ arakelovScalarEigenvalue C σ hSmooth P A a := by
  have hg := arakelovScalarEigenbasis_positiveGraph C σ hSmooth P A a
  let u : (L).domain := ⟨B a, LinearPMap.mem_domain_of_mem_graph hg⟩
  have hLu : L u = ((arakelovScalarEigenvalue C σ hSmooth P A a : ℝ) : ℂ) • B a :=
    (L).mem_graph_snd_inj ((L).mem_graph u) hg rfl
  have hn := complexFibreScalarPositiveDbar_nonneg C σ hSmooth P A u
  rw [hLu] at hn
  change 0 ≤ (⟪B a, ((arakelovScalarEigenvalue C σ hSmooth P A a : ℝ) : ℂ) • B a⟫_ℂ).re at hn
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, (B).orthonormal.1 a] at hn
  simpa using hn

theorem arakelovFaltingsEigenvalue_nonneg (a : I) : 0 ≤ arakelovFaltingsEigenvalue C σ hSmooth P A a :=
  mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (arakelovScalarEigenvalue_nonneg C σ hSmooth P A a)

/-- The resolvent eigenvalue lies in `(0, 1]`. -/
theorem arakelovScalarEigenbasis_resolventValue_mem (a : I) : 0 < a.1.re ∧ a.1.re ≤ 1 := by
  have h := arakelovScalarEigenvalue_nonneg C σ hSmooth P A a
  rw [arakelovScalarEigenvalue, sub_nonneg] at h
  have hpos : 0 < a.1.re := by
    by_contra hn
    push_neg at hn
    have := inv_nonpos.mpr hn
    linarith
  exact ⟨hpos, (one_le_inv₀ hpos).mp h⟩

/-! ### Discreteness, gap and kernel -/

/-- **Discrete spectrum.** Only finitely many basis eigenvalues of `Δ_F` lie below any bound
(so every eigenvalue has finite multiplicity and there is no finite accumulation point). -/
theorem arakelovFaltingsEigenvalue_finite_le (Λ : ℝ) :
    {a : I | arakelovFaltingsEigenvalue C σ hSmooth P A a ≤ Λ}.Finite := by
  set Λ' := max Λ 0
  have hδ : 0 < (1 + Real.pi / 2 * Λ')⁻¹ := inv_pos.mpr (by positivity)
  have hfin := arakelovCompact_eigen_finite (complexFibreScalarWeakResolvent_isCompactOperator
    C σ hSmooth P A) (B).orthonormal (fun a : I => a.1)
    (fun a => arakelovCompactEigenbasis_apply_complex R _ _ _ a) hδ
  refine hfin.subset ?_
  intro a ha
  simp only [Set.mem_setOf_eq] at ha ⊢
  obtain ⟨hpos, -⟩ := arakelovScalarEigenbasis_resolventValue_mem C σ hSmooth P A a
  have hnorm : ‖a.1‖ = a.1.re := by
    conv_lhs => rw [← arakelovCompactEigenbasis_eigenvalue_real R
      (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
      (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)
      (complexFibreScalarWeakResolvent_injective C σ hSmooth P A) a]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hnorm]
  have hle : arakelovFaltingsEigenvalue C σ hSmooth P A a ≤ Λ' := ha.trans (le_max_left _ _)
  rw [arakelovFaltingsEigenvalue, arakelovScalarEigenvalue] at hle
  have hpi := Real.pi_pos
  have h1 : (a.1.re)⁻¹ ≤ 1 + Real.pi / 2 * Λ' := by
    have : (2 / Real.pi) * ((a.1.re)⁻¹ - 1) ≤ Λ' := hle
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
    nlinarith
  exact (inv_le_comm₀ hpos (by positivity)).mp h1

/-- **Spectral gap**: a positive `λ₁` below every nonzero eigenvalue of `Δ_F`. -/
theorem arakelovFaltingsSpectralGap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ a : I, arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 ∨
      γ ≤ arakelovFaltingsEigenvalue C σ hSmooth P A a := by
  have hfin : {a : I | (1 / 2 : ℝ) ≤ a.1.re}.Finite := by
    refine (arakelovFaltingsEigenvalue_finite_le C σ hSmooth P A (2 / Real.pi)).subset ?_
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    obtain ⟨hpos, -⟩ := arakelovScalarEigenbasis_resolventValue_mem C σ hSmooth P A a
    rw [arakelovFaltingsEigenvalue, arakelovScalarEigenvalue]
    have : (a.1.re)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos two_pos]; linarith
    have hpi : 0 < 2 / Real.pi := by positivity
    nlinarith
  obtain ⟨γ, hγ, hgap⟩ := arakelovSpectralGap (fun a : I => a.1.re)
    (fun a => (arakelovScalarEigenbasis_resolventValue_mem C σ hSmooth P A a).1) hfin
  refine ⟨(2 / Real.pi) * γ, by positivity, fun a => ?_⟩
  obtain ⟨hpos, hle⟩ := arakelovScalarEigenbasis_resolventValue_mem C σ hSmooth P A a
  rcases hle.lt_or_eq with hlt | heq
  · right
    exact mul_le_mul_of_nonneg_left (hgap a hlt) (by positivity)
  · left
    rw [arakelovFaltingsEigenvalue, arakelovScalarEigenvalue, heq]
    norm_num

theorem arakelovScalarEigenvalue_eq_zero_iff (a : I) :
    arakelovScalarEigenvalue C σ hSmooth P A a = 0 ↔ a.1.re = 1 := by
  obtain ⟨hpos, -⟩ := arakelovScalarEigenbasis_resolventValue_mem C σ hSmooth P A a
  rw [arakelovScalarEigenvalue, sub_eq_zero, inv_eq_one]

/-- A basis vector with eigenvalue one for `R` lies in the actual positive kernel. -/
theorem arakelovScalarEigenbasis_mem_kernel (a : I) (h : a.1.re = 1) :
    B a ∈ complexFibreScalarPositiveKernel C σ hSmooth P A := by
  rw [complexFibreScalarPositiveKernel_eq_resolventKernel, LinearMap.mem_ker]
  change B a - R (B a) = 0
  rw [arakelovScalarEigenbasis_resolvent, h, Complex.ofReal_one, one_smul, sub_self]

/-- A basis vector with resolvent eigenvalue `≠ 1` is orthogonal to the kernel. -/
theorem arakelovScalarEigenbasis_mem_complement (a : I) (h : a.1.re ≠ 1) : B a ∈ Nperp := by
  intro k hk
  rw [complexFibreScalarPositiveKernel_eq_resolventKernel, LinearMap.mem_ker] at hk
  have hk' : R k = k := (sub_eq_zero.mp hk).symm
  have hs := (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A).isSymmetric k (B a)
  change ⟪R k, B a⟫_ℂ = ⟪k, R (B a)⟫_ℂ at hs
  rw [hk', arakelovScalarEigenbasis_resolvent, inner_smul_right] at hs
  have h1 : ((a.1.re : ℝ) : ℂ) ≠ 1 := by exact_mod_cast h
  have : (1 - ((a.1.re : ℝ) : ℂ)) * ⟪k, B a⟫_ℂ = 0 := by linear_combination hs
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h1))

/-- **Kernel = constants.** Under preconnectedness, the eigenvalue of `Δ_F` on `φ_a` is `0`
iff `φ_a` is (the L² class of) a constant function. -/
theorem arakelovFaltingsEigenvalue_eq_zero_iff
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (a : I) :
    arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 ↔
      B a ∈ LinearMap.range (complexFibreScalarAreaL2Constants C σ hSmooth P A) := by
  rw [← complexFibreScalarPositiveKernel_eq_constants C σ hSmooth P A hConnected,
    arakelovFaltingsEigenvalue, mul_eq_zero, arakelovScalarEigenvalue_eq_zero_iff]
  simp only [div_eq_zero_iff, two_ne_zero, Real.pi_ne_zero, or_self, false_or]
  constructor
  · exact arakelovScalarEigenbasis_mem_kernel C σ hSmooth P A a
  · intro hk
    by_contra hne
    have hc := arakelovScalarEigenbasis_mem_complement C σ hSmooth P A a hne
    have h0 : ⟪B a, B a⟫_ℂ = 0 := hc (B a) hk
    rw [inner_self_eq_zero] at h0
    have hn := (B).orthonormal.1 a
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn

/-! ### The Green operator and its spectral expansion -/

local instance arakelovScalarComplementComplete : CompleteSpace Nperp :=
  (show IsClosed ((complexFibreScalarPositiveKernel C σ hSmooth P A)ᗮ : Set E) from
    Submodule.isClosed_orthogonal _).completeSpace_coe

/-- **The Green operator** `𝒢 = -(Δ_F)⁻¹ ∘ Π`, with `Π` the orthogonal projection onto the
complement of the kernel; it is the operator of the kernel `g` (see
`arakelovScalarGreenOperator_kernel`). -/
def arakelovScalarGreenOperator : E →L[ℂ] E :=
  (-((Real.pi / 2 : ℝ) : ℂ)) • ((Nperp).subtypeL.comp
    ((complexFibreScalarReducedInverse C σ hSmooth P A).comp (Nperp).orthogonalProjection))

theorem arakelovScalarGreenOperator_apply (f : E) :
    arakelovScalarGreenOperator C σ hSmooth P A f =
      (-((Real.pi / 2 : ℝ) : ℂ)) • ((G ((Nperp).orthogonalProjection f) : Nperp) : E) := rfl

/-- **G02, the L² expansion**: `𝒢 f = -Σ_a λ_a⁻¹ ⟪φ_a, f⟫ φ_a` for every `f ∈ L²(μ_A)`, with
`λ_a` the eigenvalues of `Δ_F` (terms with `λ_a = 0` vanish since `0⁻¹ = 0`). -/
theorem arakelovScalarGreenOperator_hasSum (f : E) :
    HasSum (fun a : I => (-((arakelovFaltingsEigenvalue C σ hSmooth P A a : ℝ) : ℂ)⁻¹ *
        ⟪B a, f⟫_ℂ) • B a) (arakelovScalarGreenOperator C σ hSmooth P A f) := by
  let fp : Nperp := (Nperp).orthogonalProjection f
  have hu : ((G fp : Nperp) : E) = R (((G fp : Nperp) : E) + (fp : E)) :=
    complexFibreScalarReducedInverse_resolvent C σ hSmooth P A fp
  have hker : ∀ a : I, a.1.re = 1 → ⟪B a, ((G fp : Nperp) : E)⟫_ℂ = 0 := by
    intro a ha
    exact Submodule.inner_right_of_mem_orthogonal
      (arakelovScalarEigenbasis_mem_kernel C σ hSmooth P A a ha) (G fp).property
  have hs := arakelovResolvent_hasSum (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)
    B (fun a : I => a.1.re) (arakelovScalarEigenbasis_resolvent C σ hSmooth P A)
    _ _ hu hker
  rw [arakelovScalarGreenOperator_apply]
  convert hs.const_smul (-((Real.pi / 2 : ℝ) : ℂ)) using 2 with a
  rw [smul_smul]
  congr 1
  obtain ⟨hpos, -⟩ := arakelovScalarEigenbasis_resolventValue_mem C σ hSmooth P A a
  by_cases h1 : a.1.re = 1
  · have h0 : arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 := by
      rw [arakelovFaltingsEigenvalue, (arakelovScalarEigenvalue_eq_zero_iff C σ hSmooth P A a).mpr h1,
        mul_zero]
    simp [h0, h1]
  · have hin : ⟪B a, (fp : E)⟫_ℂ = ⟪B a, f⟫_ℂ :=
      Submodule.inner_orthogonalProjection_eq_of_mem_left
        ⟨B a, arakelovScalarEigenbasis_mem_complement C σ hSmooth P A a h1⟩ f
    rw [hin, arakelovResolvent_coeff_eq_inv _ hpos.ne', arakelovFaltingsEigenvalue,
      arakelovScalarEigenvalue]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp

/-- **Spectral bounds for the Green operator.** With `γ = λ₁ > 0` a spectral gap,
`0 ≤ re⟪f, -𝒢 f⟫ ≤ γ⁻¹ ‖f‖²`. -/
theorem arakelovScalarGreenOperator_form_bounds {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ a : I, arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 ∨
      γ ≤ arakelovFaltingsEigenvalue C σ hSmooth P A a) (f : E) :
    0 ≤ (⟪f, -arakelovScalarGreenOperator C σ hSmooth P A f⟫_ℂ).re ∧
      (⟪f, -arakelovScalarGreenOperator C σ hSmooth P A f⟫_ℂ).re ≤ γ⁻¹ * ‖f‖ ^ 2 := by
  have hs := (arakelovScalarGreenOperator_hasSum C σ hSmooth P A f).neg
  have hs' : HasSum (fun a : I => (((((arakelovFaltingsEigenvalue C σ hSmooth P A a)⁻¹ : ℝ) : ℂ) *
      ⟪B a, f⟫_ℂ) • B a)) (-arakelovScalarGreenOperator C σ hSmooth P A f) := by
    convert hs using 2 with a
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  refine arakelovDiagonal_inner_bounds B _ (inv_nonneg.mpr hγ.le)
    (fun a => inv_nonneg.mpr (arakelovFaltingsEigenvalue_nonneg C σ hSmooth P A a)) ?_ f _ hs'
  intro a
  rcases hgap a with h | h
  · rw [h, inv_zero]; exact (inv_nonneg.mpr hγ.le)
  · exact inv_anti₀ hγ h

/-! ### The kernel of the Green operator is the Green function -/

/-- The Green kernel `g(q, p) = -u_q(p)`, with `u_q` the HEAD normalized potential
(`Δ_F u_q = δ_q - V⁻¹` weakly, `∫ u_q dμ_A = 0`). -/
def arakelovGreenKernel (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (q p : ComplexRationalPoint C σ) : ℂ :=
  -complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p

/-- Off the diagonal `g(q,p) = log G_A(q,p)`. -/
theorem arakelovGreenKernel_eq_log_of_ne (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (q p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    arakelovGreenKernel C σ hSmooth P A hConnected q p =
      ((Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p) : ℝ) : ℂ) := by
  rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q p hpq,
    Real.log_exp, arakelovGreenKernel]
  have him := complexFibreNormalizedLogPotential_im C σ hSmooth P A hConnected q p
  apply Complex.ext <;> simp [him]

/-- Pointwise: `∫ g(q,p) (Δ_F t)(p) dμ_A(p) = -(t(q) - V⁻¹ ∫ t dμ_A)`. -/
theorem arakelovGreenKernel_convolution (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) (q : ComplexRationalPoint C σ) :
    (∫ p, arakelovGreenKernel C σ hSmooth P A hConnected q p *
        (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p ∂μA) =
      -(t.val q - (((Measure.real μA univ)⁻¹ : ℝ) : ℂ) * ∫ p, t.val p ∂μA) := by
  have hw := complexFibreNormalizedLogPotential_faltings_weak_identity C σ hSmooth P A hConnected q t
  simp only [arakelovGreenKernel, neg_mul]
  rw [integral_neg, hw.2]

/-- `𝒢 f = -u` whenever `f, u ⊥ ker L` and `L u = (π/2) f` (i.e. `Δ_F u = f`). -/
theorem arakelovScalarGreenOperator_of_graph (f : E) (hf : f ∈ Nperp) (u : E) (hu : u ∈ Nperp)
    (hg : (u, ((Real.pi / 2 : ℝ) : ℂ) • f) ∈ (L).graph) :
    arakelovScalarGreenOperator C σ hSmooth P A f = -u := by
  set k : ℂ := ((Real.pi / 2 : ℝ) : ℂ) with hk
  have hk0 : k ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let fN : Nperp := ⟨f, hf⟩
  let uN : Nperp := ⟨u, hu⟩
  have huniq : uN = G (k • fN) :=
    complexFibreScalarReducedInverse_unique C σ hSmooth P A (k • fN) uN hg
  have hproj : (Nperp).orthogonalProjection f = fN :=
    Submodule.orthogonalProjection_mem_subspace_eq_self fN
  have h1 : uN = k • G fN := by rw [huniq, map_smul]
  have h2 : u = k • ((G fN : Nperp) : E) := congrArg Subtype.val h1
  have hGf : ((G fN : Nperp) : E) = k⁻¹ • u := by
    rw [h2, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  rw [arakelovScalarGreenOperator_apply, hproj, hGf, smul_smul, neg_mul, mul_inv_cancel₀ hk0,
    neg_smul, one_smul]

local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- **The Green operator has kernel `g`.** For every smooth `t`, the Green operator applied to
`Δ_F t` is the L² class of `q ↦ ∫ g(q,p) (Δ_F t)(p) dμ_A(p)`. With
`arakelovScalarGreenOperator_hasSum` this is Faltings' expansion
`g(P,Q) = -Σ λ_m⁻¹ φ_m(P) conj φ_m(Q)` after convolution with `Δ_F t`. -/
theorem arakelovScalarGreenOperator_kernel
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    arakelovScalarGreenOperator C σ hSmooth P A (J (LF t)) =ᵐ[μA]
      fun q => ∫ p, arakelovGreenKernel C σ hSmooth P A hConnected q p * (LF t).val p ∂μA := by
  rcases isEmpty_or_nonempty (ComplexRationalPoint C σ) with he | ⟨⟨q0⟩⟩
  · exact Filter.Eventually.of_forall fun q => isEmptyElim q
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  set V : ℝ := Measure.real μA univ with hVdef
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q0
  set c : ℂ := ((V⁻¹ : ℝ) : ℂ) * ∫ p, t.val p ∂μA with hcdef
  set t' := t - complexFibreSmoothScalarConstant C σ hSmooth c with ht'
  have hNperp : Nperp = complexFibreScalarAreaMeanZero C σ hSmooth P A :=
    complexFibreScalarPositiveKernel_orthogonal_eq_meanZero C σ hSmooth P A hConnected
  have hint_t : Integrable t.val μA := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth t)
  -- the normalized solution `J t'` lies in the complement
  have huN : J t' ∈ Nperp := by
    rw [hNperp, complexFibreScalarAreaMeanZero_mem]
    rw [integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t')]
    change (∫ p, (t.val p - c) ∂μA) = 0
    rw [integral_sub hint_t (integrable_const c), integral_const, Complex.real_smul, hcdef]
    change (∫ p, t.val p ∂μA) - (V : ℂ) * (((V⁻¹ : ℝ) : ℂ) * ∫ p, t.val p ∂μA) = 0
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hV, Complex.ofReal_one, one_mul,
      sub_self]
  -- the forcing lies in the complement
  have hfN : J (LF t) ∈ Nperp := by
    rw [hNperp, complexFibreScalarAreaMeanZero_mem]
    rw [integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A (LF t))]
    change (∫ p, (2 / (Real.pi : ℂ)) * (complexFibreSmoothScalarLaplacian C σ hSmooth A t).val p ∂μA) = 0
    rw [integral_const_mul, complexFibreSmoothScalarLaplacian_integral_zero, mul_zero]
  set k : ℂ := ((Real.pi / 2 : ℝ) : ℂ) with hk
  have hk2 : k * (2 / (Real.pi : ℂ)) = 1 := by
    rw [hk]; push_cast
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hk2; exact zero_ne_one hk2
  -- the graph relation `L (J t') = k • J (Δ_F t)`
  have hgraph : (J t', k • J (LF t)) ∈ (L).graph := by
    have h1 := complexFibreScalarPositiveDbar_smooth_faltings C σ hSmooth P A t'
    rw [ht', complexFibreSmoothScalarFaltingsLaplacian_sub_constant] at h1
    have h2 : L ⟨J t', complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A t'⟩ =
        k • J (LF t) := by
      rw [← h1, smul_smul, hk2, one_smul]
    have h3 := (L).mem_graph ⟨J t', complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A t'⟩
    rw [h2] at h3
    exact h3
  have hG : arakelovScalarGreenOperator C σ hSmooth P A (J (LF t)) = -(J t') :=
    arakelovScalarGreenOperator_of_graph C σ hSmooth P A _ hfN _ huN hgraph
  rw [hG]
  filter_upwards [Lp.coeFn_neg (J t'), complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t']
    with q hq1 hq2
  rw [hq1, Pi.neg_apply, hq2, arakelovGreenKernel_convolution]
  rfl

end ArithCoh.Archimedean
