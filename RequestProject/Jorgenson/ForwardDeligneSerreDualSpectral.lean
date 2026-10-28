module

public import RequestProject.Jorgenson.ForwardDeligneSerreDualAnomaly
public import RequestProject.Jorgenson.ForwardDeligneQuillenSpectralCore
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveDegreeComparison
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZetaHolomorphy

/-!
# `det'` is determined by the multiplicities of the actual unbounded Laplacian

For actual data `(C, σ, L, P, A, H)` on X_σ, the branch's regularized determinant
`complexFibreIntegratedZetaDeterminant` (defined through the resolvent Hilbert eigenbasis and a
heat-kernel continuation) only depends on the dimensions of the eigenspaces
`complexFibreIntegratedWeakLaplacianEigenspace r` (`∂̄*∂̄`, both domain conditions) for `r > 0`:

* `card_fiber_positiveIndex`: the multiplicity of `r > 0` in the zeta eigenvalue family is
  `finrank (E₀ r)` (through `complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent` and the
  reality of resolvent eigenvalues); `r ≤ 0` has multiplicity `0`;
* **`zetaDeterminant_eq_of_finrank_eq`**: two data (possibly different lines) with the same
  `finrank (E₀ r)` for all `r > 0` have the same `det'` (Dirichlet series agree on `Re s > 1`;
  uniqueness of the continuation on a convex open set containing `0`, `zetaDet_eq_of_dirichlet`);
* `zetaDeterminant_eq_of_finrank_one_eq`: the same with the degree-one eigenspaces
  `complexFibreIntegratedWeakOneLaplacianEigenspace r` (`∂̄∂̄*` on `(0,1)`-forms) of the first datum
  (nonzero spectra of `∂̄*∂̄`, `∂̄∂̄*` agree: `complexFibreIntegratedNonzeroDegreeEigenspaceEquiv`);
* `SerreDualRemaining.ofMultiplicities`: the determinant fields `det_conformal`, `det_line` of the
  Serre-dual data follow from the multiplicity identities
  `finrank E₁_{L}(r) = finrank E₀_{L'}(r)` (the Hodge-star map `α ↦ H·conj α` on eigenspaces).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneQuillen

namespace ArithCoh.Jorgenson.DeligneSerreDual

section Multiplicity

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance serreDualSpectralPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "V" => complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H
local notation "E0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "PI" => HeatZetaBridge.PositiveIndex ev

/-- A resolvent index lives at a real eigenvalue. -/
theorem resolventIndex_real (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H) :
    ((i.1.re : ℝ) : ℂ) = i.1 := by
  have hne : V i.1 ≠ ⊥ := by
    intro h
    have hk := i.2.isLt
    have h0 : Module.finrank ℂ (V i.1) = 0 := by rw [h]; exact finrank_bot ℂ _
    omega
  exact complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A H
    (Module.End.hasEigenvalue_iff.mpr hne)

/-- The fibre of the zeta eigenvalue family over `r > 0` is `Fin (finrank V((1+r)⁻¹))`. -/
def fiberEquiv (r : ℝ) (hr : 0 < r) :
    {i : PI // ev i.val = r} ≃ Fin (Module.finrank ℂ (V ((((1 + r)⁻¹ : ℝ)) : ℂ))) where
  toFun x := Fin.cast (by
      have hμ : x.1.1.1 = ((((1 + r)⁻¹ : ℝ)) : ℂ) := by
        have h1 := x.2
        change x.1.1.1.re⁻¹ - 1 = r at h1
        rw [← resolventIndex_real C σ hSmooth L P A H x.1.1]
        congr 1
        have : x.1.1.1.re⁻¹ = 1 + r := by linarith
        rw [← this, inv_inv]
      rw [hμ]) x.1.1.2
  invFun k := ⟨⟨⟨((((1 + r)⁻¹ : ℝ)) : ℂ), k⟩, by
      change (((((1 + r)⁻¹ : ℝ)) : ℂ)).re⁻¹ - 1 ≠ 0
      rw [Complex.ofReal_re, inv_inv]
      linarith⟩, by
      change (((((1 + r)⁻¹ : ℝ)) : ℂ)).re⁻¹ - 1 = r
      rw [Complex.ofReal_re, inv_inv]
      ring⟩
  left_inv x := by
    obtain ⟨⟨⟨μ, k⟩, hne⟩, heq⟩ := x
    have hμ : μ = ((((1 + r)⁻¹ : ℝ)) : ℂ) := by
      have h1 := heq
      change μ.re⁻¹ - 1 = r at h1
      have hreal : ((μ.re : ℝ) : ℂ) = μ := resolventIndex_real C σ hSmooth L P A H ⟨μ, k⟩
      rw [← hreal]
      congr 1
      have : μ.re⁻¹ = 1 + r := by linarith
      rw [← this, inv_inv]
    subst hμ
    rfl
  right_inv k := by
    ext
    rfl

theorem card_fiber_positiveIndex (r : ℝ) :
    Nat.card {i : PI // ev i.val = r} =
      if 0 < r then Module.finrank ℂ (E0 (r : ℂ)) else 0 := by
  split_ifs with hr
  · rw [Nat.card_congr (fiberEquiv C σ hSmooth L P A H r hr), Nat.card_eq_fintype_card,
      Fintype.card_fin,
      complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent C σ hSmooth L P A H (r : ℂ)
        (by
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith)]
    rw [show (((1 + r)⁻¹ : ℝ) : ℂ) = (1 + (r : ℂ))⁻¹ by push_cast; ring]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun x => ?_⟩
    have h0 := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P A H
      x.1.1
    have h1 := x.1.2
    have h2 := x.2
    exact h1 (by linarith [lt_of_le_of_ne h0 (Ne.symm h1)])

instance fiber_finite (r : ℝ) : Finite {i : PI // ev i.val = r} := by
  by_cases hr : 0 < r
  · exact Finite.of_equiv _ (fiberEquiv C σ hSmooth L P A H r hr).symm
  · have hE : IsEmpty {i : PI // ev i.val = r} := ⟨fun x => by
      have h0 := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
        C σ hSmooth L P A H x.1.1
      exact x.1.2 (by linarith [lt_of_le_of_ne h0 (Ne.symm x.1.2), x.2])⟩
    exact Finite.of_injective (fun x => (hE.false x).elim : _ → Fin 0)
      (fun x => (hE.false x).elim)

end Multiplicity

/-! ### The comparison domain -/

/-- A convex open set containing `0` and `2 + 2i`, avoiding the pole `1`, inside
`Re s > -1/2`. -/
def zetaDomain : Set ℂ := {s | -(1 / 2 : ℝ) < s.re} ∩ {s | -(1 / 4 : ℝ) < s.im - s.re / 2}

theorem zetaDomain_isOpen : IsOpen zetaDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (Complex.continuous_im.sub (Complex.continuous_re.div_const 2)))

theorem zetaDomain_convex : Convex ℝ zetaDomain := by
  refine Convex.inter ?_ ?_
  · exact convex_halfSpace_gt Complex.reLm.isLinear _
  · have hl : IsLinearMap ℝ (fun s : ℂ => s.im - s.re / 2) :=
      ⟨fun x y => by simp only [Complex.add_im, Complex.add_re]; ring,
       fun c x => by simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul]; ring⟩
    exact convex_halfSpace_gt hl _

theorem zetaDomain_subset : zetaDomain ⊆ {s : ℂ | -(1 / (2 : ℝ)) < s.re} \ {1} := by
  intro s hs
  refine ⟨hs.1, fun h1 => ?_⟩
  have h := hs.2
  rw [Set.mem_singleton_iff.mp h1] at h
  simp at h
  linarith

theorem zero_mem_zetaDomain : (0 : ℂ) ∈ zetaDomain := by
  refine ⟨?_, ?_⟩ <;> simp

theorem point_mem_zetaDomain : (2 + 2 * Complex.I : ℂ) ∈ zetaDomain := by
  refine ⟨?_, ?_⟩ <;> simp <;> norm_num

/-! ### `det'` from multiplicities -/

section Compare

variable {K₁ : Type} [Field K₁] [NumberField K₁]
  (C₁ : ProjectiveFlatRelativeCurve K₁) (σ₁ : K₁ →+* ℂ)
  (hS₁ : SmoothOfRelativeDimension 1 (genericFibreMap C₁)) (L₁ : C₁.X.Modules)
  {K₂ : Type} [Field K₂] [NumberField K₂]
  (C₂ : ProjectiveFlatRelativeCurve K₂) (σ₂ : K₂ →+* ℂ)
  (hS₂ : SmoothOfRelativeDimension 1 (genericFibreMap C₂)) (L₂ : C₂.X.Modules)

local instance serreDualSpectralPointTopology₁ :
    TopologicalSpace (ComplexRationalPoint C₁ σ₁) := complexRationalPointTopology C₁ σ₁
local instance serreDualSpectralPointTopology₂ :
    TopologicalSpace (ComplexRationalPoint C₂ σ₂) := complexRationalPointTopology C₂ σ₂

variable (P₁ : ComplexFibreFiniteFramePartition C₁ σ₁ hS₁ L₁)
  (A₁ : ComplexFibreSmoothAreaDensity C₁ σ₁ hS₁ L₁)
  (H₁ : ComplexFibreSmoothLineCoefficientMetric C₁ σ₁ hS₁ L₁)
  (P₂ : ComplexFibreFiniteFramePartition C₂ σ₂ hS₂ L₂)
  (A₂ : ComplexFibreSmoothAreaDensity C₂ σ₂ hS₂ L₂)
  (H₂ : ComplexFibreSmoothLineCoefficientMetric C₂ σ₂ hS₂ L₂)

/-- **`det'` is determined by the multiplicities of the actual `∂̄*∂̄`.** -/
theorem zetaDeterminant_eq_of_finrank_eq
    (h : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ r) =
        Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace C₂ σ₂ hS₂ L₂ P₂ A₂ H₂ r)) :
    complexFibreIntegratedZetaDeterminant C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ =
      complexFibreIntegratedZetaDeterminant C₂ σ₂ hS₂ L₂ P₂ A₂ H₂ := by
  let ev₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue C₁ σ₁ hS₁ L₁ P₁ A₁ H₁
  let ev₂ := complexFibreIntegratedResolventBasisLaplacianEigenvalue C₂ σ₂ hS₂ L₂ P₂ A₂ H₂
  let lam₁ : HeatZetaBridge.PositiveIndex ev₁ → ℝ := fun i => ev₁ i.val
  let lam₂ : HeatZetaBridge.PositiveIndex ev₂ → ℝ := fun i => ev₂ i.val
  haveI : ∀ r, Finite {i // lam₁ i = r} := fiber_finite C₁ σ₁ hS₁ L₁ P₁ A₁ H₁
  haveI : ∀ r, Finite {i // lam₂ i = r} := fiber_finite C₂ σ₂ hS₂ L₂ P₂ A₂ H₂
  have hcard : ∀ r, Nat.card {i // lam₁ i = r} = Nat.card {i // lam₂ i = r} := by
    intro r
    rw [card_fiber_positiveIndex C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ r,
      card_fiber_positiveIndex C₂ σ₂ hS₂ L₂ P₂ A₂ H₂ r]
    split_ifs with hr
    · exact h r hr
    · rfl
  change zetaDet (complexFibreIntegratedSpectralZeta C₁ σ₁ hS₁ L₁ P₁ A₁ H₁) =
    zetaDet (complexFibreIntegratedSpectralZeta C₂ σ₂ hS₂ L₂ P₂ A₂ H₂)
  refine zetaDet_eq_of_dirichlet
    ((complexFibreIntegratedSpectralZeta_analyticOnNhd C₁ σ₁ hS₁ L₁ P₁ A₁ H₁).mono
      zetaDomain_subset)
    ((complexFibreIntegratedSpectralZeta_analyticOnNhd C₂ σ₂ hS₂ L₂ P₂ A₂ H₂).mono
      zetaDomain_subset)
    zetaDomain_convex.isPreconnected zetaDomain_isOpen zero_mem_zetaDomain point_mem_zetaDomain
    (by simp) (D := fun s => ∑' i, ((lam₂ i : ℂ) ^ (-s))) ?_ ?_
  · intro s _ hs
    rw [complexFibreIntegratedSpectralZeta_eq_tsum C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ hs]
    exact dirichlet_eq_of_fiber_card lam₁ lam₂ hcard s
  · intro s _ hs
    exact complexFibreIntegratedSpectralZeta_eq_tsum C₂ σ₂ hS₂ L₂ P₂ A₂ H₂ hs

/-- The same with the degree-one (`∂̄∂̄*` on `(0,1)`-forms) eigenspaces of the first datum. -/
theorem zetaDeterminant_eq_of_finrank_one_eq
    (h : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ r) =
        Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace C₂ σ₂ hS₂ L₂ P₂ A₂ H₂ r)) :
    complexFibreIntegratedZetaDeterminant C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ =
      complexFibreIntegratedZetaDeterminant C₂ σ₂ hS₂ L₂ P₂ A₂ H₂ := by
  refine zetaDeterminant_eq_of_finrank_eq C₁ σ₁ hS₁ L₁ C₂ σ₂ hS₂ L₂ P₁ A₁ H₁ P₂ A₂ H₂
    (fun r hr => ?_)
  rw [← h r hr]
  exact (complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C₁ σ₁ hS₁ L₁ P₁ A₁ H₁ (r : ℂ)
    (Complex.ofReal_ne_zero.mpr hr.ne')).finrank_eq

end Compare

/-! ### The determinant fields of the Serre-dual data from multiplicities -/

section SerreData

open ArithCoh.SerreLambda ArithCoh.Jorgenson.DeligneDualLine

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L)

local instance serreDualSpectralLCIPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

/-- **`SerreDualRemaining` from the multiplicity identities.** The determinant fields follow
from equality of the multiplicities of `∂̄∂̄*` on `L`-valued `(0,1)`-forms and of `∂̄*∂̄` on `L'`
(the Hodge-star map `α ↦ H·conj α` on eigenspaces), at the two points of the families. -/
theorem SerreDualRemaining.ofMultiplicities
    (hconf : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace
        C.toProjectiveFlatRelativeCurve σ hSmooth L P (W.conformalArea A 1) H r) =
      Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace
        C.toProjectiveFlatRelativeCurve σ hSmooth (arithmeticSerreTarget C L hL)
        (serrePartition C σ L hL hSmooth Dat)
        ((serreWeight C σ L hL hSmooth Dat W).conformalArea (serreArea C σ L hL hSmooth Dat A) 1)
        (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) r))
    (hline : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace
        C.toProjectiveFlatRelativeCurve σ hSmooth L P A (W.lineMetric H 1) r) =
      Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace
        C.toProjectiveFlatRelativeCurve σ hSmooth (arithmeticSerreTarget C L hL)
        (serrePartition C σ L hL hSmooth Dat) (serreArea C σ L hL hSmooth Dat A)
        (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1)) r))
    (curv : (complexFibreWeightedCurvatureIntegral C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL) (serrePartition C σ L hL hSmooth Dat)
        (serreArea C σ L hL hSmooth Dat A)
        ((serreWeight C σ L hL hSmooth Dat W).charts (serrePartition C σ L hL hSmooth Dat))).re =
      (complexFibreWeightedCurvatureIntegral C.toProjectiveFlatRelativeCurve σ hSmooth L P A
        (W.charts P)).re)
    (lap : ((serreWeight C σ L hL hSmooth Dat W).weightedLaplacianIntegral
        (serrePartition C σ L hL hSmooth Dat)
        ((serreWeight C σ L hL hSmooth Dat W).charts (serrePartition C σ L hL hSmooth Dat))).re =
      (W.weightedLaplacianIntegral P (W.charts P)).re)
    (lineLog : (complexFibreWeightedHeatLineLogIntegral C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL) (serrePartition C σ L hL hSmooth Dat)
        (serreMetric C σ L hL hSmooth Dat A (W.lineMetric H 1))
        ((serreWeight C σ L hL hSmooth Dat W).charts (serrePartition C σ L hL hSmooth Dat))).re =
      2 * (complexFibreWeightedCurvatureIntegral C.toProjectiveFlatRelativeCurve σ hSmooth L P A
          (W.charts P)).re -
        (complexFibreWeightedHeatLineLogIntegral C.toProjectiveFlatRelativeCurve σ hSmooth L P H
          (W.charts P)).re -
        (W.weightedLaplacianIntegral P (W.charts P)).re) :
    SerreDualRemaining C σ L hL hSmooth Dat P A H W where
  det_conformal := zetaDeterminant_eq_of_finrank_one_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hconf
  det_line := zetaDeterminant_eq_of_finrank_one_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hline
  curv := curv
  lap := lap
  lineLog := lineLog

end SerreData

end ArithCoh.Jorgenson.DeligneSerreDual
