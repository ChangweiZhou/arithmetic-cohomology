module

public import RequestProject.Theta.Surface.FaltingsLambdaXSigma
public import RequestProject.Theta.Surface.FaltingsTheorem1Square

/-!
# The local compatibilities of the square identity on `X_σ`

For the insertion data `xSigmaInsertionData` and `P ≠ P'`:

* `xSigma_cL`, `xSigma_cΩ`: the inclusions `L(D − P − P') → L(D)`, `Ω(D) → Ω(D − P − P')`
  do not depend on the order (all maps are the identity away from finitely many points);
* `xSigmaLead_eq_germ`, `xSigma_lL1`, `xSigma_lL2`, `xSigma_rΩ1`, `xSigma_rΩ2`: leading and
  residue coefficients at `P'` do not see the removal of `P ≠ P'`;
* **`xSigmaFibreWeight_square`**: `κ(D,P) κ(D−P,P') = κ(D,P') κ(D−P',P)` for a symmetric `G`
  (Faltings' "consequence of `G(P, Q) = G(Q, P)`").
-/

@[expose] public noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter Module
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.Theta.LambdaLine

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsLambdaXSigmaSquareTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem germCoeff_congr {m : ℤ} {z : ℂ} {F G : ℂ → ℂ} (h : F =ᶠ[𝓝[≠] z] G) :
    germCoeff m z F = germCoeff m z G := by
  unfold germCoeff limUnder
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [h] with w hw
  rw [hw]

/-- The leading coefficient is the coefficient of `z^{−D(P)}`. -/
theorem xSigmaLead_eq_germ (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaLead D P f = germCoeff (-D P) (complexFibreRRCentreAt (hSmooth := hSmooth) P)
      (f.val (complexFibreRRChartAt (hSmooth := hSmooth) P)) := by
  have he : (subPt D P) P + 1 = -(-D P) := by rw [subPt_apply_self]; ring
  change limUnder _ (fun w => (w - _) ^ ((subPt D P) P + 1) * f.val _ w) =
    limUnder _ (fun w => (w - _) ^ (-(-D P)) * f.val _ w)
  rw [he]

/-- All supports in the square `D, D − P, D − P', D − P − P', D − P' − P`. -/
def squareSupp (D : ComplexFibreAnalyticDivisor C σ) (P P' : ComplexRationalPoint C σ) :
    Finset (ComplexRationalPoint C σ) := by
  classical
  exact D.support ∪ (subPt D P).support ∪ (subPt D P').support ∪
    (subPt (subPt D P) P').support ∪ (subPt (subPt D P') P).support

section Supp

variable {D : ComplexFibreAnalyticDivisor C σ} {P P' q : ComplexRationalPoint C σ}

open Classical in
theorem not_mem_squareSupp (h : q ∉ squareSupp D P P') :
    q ∉ D.support ∧ q ∉ (subPt D P).support ∧ q ∉ (subPt D P').support ∧
      q ∉ (subPt (subPt D P) P').support ∧ q ∉ (subPt (subPt D P') P).support := by
  classical
  simp only [squareSupp, Finset.mem_union, not_or] at h
  convert h using 0
  tauto

end Supp

theorem eventually_not_mem_target {S : Finset (ComplexRationalPoint C σ)} {j : I} {z : ℂ}
    (hz : z ∈ (φ j).target) : ∀ᶠ w in 𝓝[≠] z, w ∈ (φ j).target ∧ (φ j).symm w ∉ S :=
  complexFibreRR_eventually_ne_not_mem hz

variable (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

variable [ConnectedSpace (ComplexRationalPoint C σ)]

local notation "dX" => xSigmaInsertionData C σ hSmooth G hG hR

open Classical in
theorem xSigma_incL_val {D : ComplexFibreAnalyticDivisor C σ} {P : ComplexRationalPoint C σ}
    (x : complexFibreAnalyticLSubmodule C σ hSmooth (subPt D P)) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) (h1 : (φ i).symm z ∉ D.support)
    (h2 : (φ i).symm z ∉ (subPt D P).support) :
    (xSigmaIncL (hSmooth := hSmooth) D P x).val i z = x.val i z :=
  complexFibreRRLMono_apply_eq _ _ _ x hz (by
    rw [Finset.mem_union, not_or]; exact ⟨h1, h2⟩)

open Classical in
theorem xSigma_incΩ_val {D : ComplexFibreAnalyticDivisor C σ} {P : ComplexRationalPoint C σ}
    (x : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) (h1 : (φ i).symm z ∉ D.support)
    (h2 : (φ i).symm z ∉ (subPt D P).support) :
    (xSigmaIncΩ (hSmooth := hSmooth) D P x).val i z = x.val i z :=
  xSigmaOmegaMono_apply_eq _ _ _ x hz (by
    rw [Finset.mem_union, not_or]; exact ⟨h2, h1⟩)

theorem xSigma_cL (D : ComplexFibreAnalyticDivisor C σ) (P P' : ComplexRationalPoint C σ)
    (x : (dX).L (subPt (subPt D P) P')) :
    (dX).incL D P ((dX).incL (subPt D P) P' x) =
      (dX).incL D P' ((dX).incL (subPt D P') P ((dX).eqL (InsertionData.subPt_comm D P P') x)) := by
  classical
  apply complexFibreRRL_ext (squareSupp D P P')
  intro i z hz hS
  obtain ⟨s1, s2, s3, s4, s5⟩ := not_mem_squareSupp hS
  change (xSigmaIncL D P (xSigmaIncL (subPt D P) P' x)).val i z =
    (xSigmaIncL D P' (xSigmaIncL (subPt D P') P ((dX).eqL _ x))).val i z
  rw [xSigma_incL_val _ hz s1 s2, xSigma_incL_val _ hz s2 s4, xSigma_incL_val _ hz s1 s3,
    xSigma_incL_val _ hz s3 s5]
  rfl

theorem xSigma_cΩ (D : ComplexFibreAnalyticDivisor C σ) (P P' : ComplexRationalPoint C σ)
    (w : (dX).Ω D) :
    (dX).eqΩ (InsertionData.subPt_comm D P P') ((dX).incΩ (subPt D P) P' ((dX).incΩ D P w)) =
      (dX).incΩ (subPt D P') P ((dX).incΩ D P' w) := by
  classical
  apply complexFibreRROmega_ext (squareSupp D P P')
  intro i z hz hS
  obtain ⟨s1, s2, s3, s4, s5⟩ := not_mem_squareSupp hS
  change (xSigmaIncΩ (subPt D P) P' (xSigmaIncΩ D P w)).val i z =
    (xSigmaIncΩ (subPt D P') P (xSigmaIncΩ D P' w)).val i z
  rw [xSigma_incΩ_val _ hz s2 s4, xSigma_incΩ_val _ hz s1 s2, xSigma_incΩ_val _ hz s3 s5,
    xSigma_incΩ_val _ hz s1 s3]

theorem xSigma_lL1 {D : ComplexFibreAnalyticDivisor C σ} {P P' : ComplexRationalPoint C σ}
    (hP : P ≠ P') (x : (dX).L (subPt D P)) :
    (dX).lead D P' ((dX).incL D P x) = (dX).lead (subPt D P) P' x := by
  classical
  change xSigmaLead D P' (xSigmaIncL D P x) = xSigmaLead (subPt D P) P' x
  rw [xSigmaLead_eq_germ, xSigmaLead_eq_germ, subPt_apply_ne D hP.symm]
  apply germCoeff_congr
  filter_upwards [eventually_not_mem_target (S := D.support ∪ (subPt D P).support)
    (xSigma_centre_mem (hSmooth := hSmooth) P')] with w hw
  rw [Finset.mem_union, not_or] at hw
  exact xSigma_incL_val x hw.1 hw.2.1 hw.2.2

theorem xSigma_lL2 {D : ComplexFibreAnalyticDivisor C σ} {P P' : ComplexRationalPoint C σ}
    (hP : P ≠ P') (y : (dX).L (subPt D P')) :
    (dX).lead D P ((dX).incL D P' y) = (dX).lead (subPt D P') P y := by
  classical
  change xSigmaLead D P (xSigmaIncL D P' y) = xSigmaLead (subPt D P') P y
  rw [xSigmaLead_eq_germ, xSigmaLead_eq_germ, subPt_apply_ne D hP]
  apply germCoeff_congr
  filter_upwards [eventually_not_mem_target (S := D.support ∪ (subPt D P').support)
    (xSigma_centre_mem (hSmooth := hSmooth) P)] with w hw
  rw [Finset.mem_union, not_or] at hw
  exact xSigma_incL_val y hw.1 hw.2.1 hw.2.2

theorem xSigma_rΩ1 {D : ComplexFibreAnalyticDivisor C σ} {P P' : ComplexRationalPoint C σ}
    (hP : P ≠ P') (ω : (dX).Ω (subPt D P)) :
    (dX).res (subPt D P') P ((dX).eqΩ (InsertionData.subPt_comm D P P')
      ((dX).incΩ (subPt D P) P' ω)) = (dX).res D P ω := by
  classical
  change xSigmaRes (subPt D P') P ((dX).eqΩ _ (xSigmaIncΩ (subPt D P) P' ω)) = xSigmaRes D P ω
  rw [xSigmaRes_eq, xSigmaRes_eq, subPt_apply_self, subPt_apply_self, subPt_apply_ne D hP]
  apply germCoeff_congr
  filter_upwards [eventually_not_mem_target (S := (subPt D P).support ∪
    (subPt (subPt D P) P').support) (xSigma_centre_mem (hSmooth := hSmooth) P)] with w hw
  rw [Finset.mem_union, not_or] at hw
  exact xSigma_incΩ_val ω hw.1 hw.2.1 hw.2.2

theorem xSigma_rΩ2 {D : ComplexFibreAnalyticDivisor C σ} {P P' : ComplexRationalPoint C σ}
    (hP : P ≠ P') (ω : (dX).Ω (subPt D P')) :
    (dX).res (subPt D P) P' (((dX).eqΩ (InsertionData.subPt_comm D P P')).symm
      ((dX).incΩ (subPt D P') P ω)) = (dX).res D P' ω := by
  classical
  change xSigmaRes (subPt D P) P' (((dX).eqΩ _).symm (xSigmaIncΩ (subPt D P') P ω)) =
    xSigmaRes D P' ω
  rw [xSigmaRes_eq, xSigmaRes_eq, subPt_apply_self, subPt_apply_self, subPt_apply_ne D hP.symm]
  apply germCoeff_congr
  filter_upwards [eventually_not_mem_target (S := (subPt D P').support ∪
    (subPt (subPt D P') P).support) (xSigma_centre_mem (hSmooth := hSmooth) P')] with w hw
  rw [Finset.mem_union, not_or] at hw
  exact xSigma_incΩ_val ω hw.1 hw.2.1 hw.2.2

/-! ### The fibre weights -/

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
open Classical in
theorem xSigmaFibreWeight_eq_of_subset {D : ComplexFibreAnalyticDivisor C σ}
    {T : Finset (ComplexRationalPoint C σ)} (hT : D.support ⊆ T) (P : ComplexRationalPoint C σ) :
    xSigmaFibreWeight (hSmooth := hSmooth) G D P =
      xSigmaResNorm (hSmooth := hSmooth) G P ^ (-D P) * ∏ y ∈ T.erase P, G y P ^ (D y) := by
  unfold xSigmaFibreWeight
  congr 1
  refine Finset.prod_subset (Finset.erase_subset_erase _ hT) fun y _ hy => ?_
  have : D y = 0 := by
    by_contra h
    exact hy (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 ‹y ∈ T.erase P›).1,
      Finsupp.mem_support_iff.2 h⟩)
  rw [this, zpow_zero]

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
include hG in
/-- **`κ(D,P) κ(D−P,P') = κ(D,P') κ(D−P',P)`** for symmetric `G`. -/
theorem xSigmaFibreWeight_square (hGs : ∀ p q, G p q = G q p)
    (D : ComplexFibreAnalyticDivisor C σ) {P P' : ComplexRationalPoint C σ} (hP : P ≠ P') :
    xSigmaFibreWeight (hSmooth := hSmooth) G D P *
        xSigmaFibreWeight (hSmooth := hSmooth) G (subPt D P) P' =
      xSigmaFibreWeight (hSmooth := hSmooth) G D P' *
        xSigmaFibreWeight (hSmooth := hSmooth) G (subPt D P') P := by
  classical
  set T := squareSupp D P P' ∪ {P, P'}
  have hT : ∀ E ∈ [D, subPt D P, subPt D P'], E.support ⊆ T := by
    intro E hE y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    simp only [T, squareSupp, Finset.mem_union]
    rcases hE with rfl | rfl | rfl <;> tauto
  rw [xSigmaFibreWeight_eq_of_subset G (hT D (by simp)) P,
    xSigmaFibreWeight_eq_of_subset G (hT _ (by simp)) P',
    xSigmaFibreWeight_eq_of_subset G (hT D (by simp)) P',
    xSigmaFibreWeight_eq_of_subset G (hT _ (by simp)) P]
  have hPT : P ∈ T.erase P' := Finset.mem_erase.2 ⟨hP, by simp [T]⟩
  have hP'T : P' ∈ T.erase P := Finset.mem_erase.2 ⟨hP.symm, by simp [T]⟩
  rw [← Finset.mul_prod_erase _ _ hPT, ← Finset.mul_prod_erase _ _ hPT,
    ← Finset.mul_prod_erase _ _ hP'T, ← Finset.mul_prod_erase _ _ hP'T]
  have e1 : ∏ y ∈ (T.erase P').erase P, G y P' ^ ((subPt D P) y) =
      ∏ y ∈ (T.erase P').erase P, G y P' ^ (D y) :=
    Finset.prod_congr rfl fun y hy => by
      rw [subPt_apply_ne D (Finset.mem_erase.1 hy).1]
  have e2 : ∏ y ∈ (T.erase P).erase P', G y P ^ ((subPt D P') y) =
      ∏ y ∈ (T.erase P).erase P', G y P ^ (D y) :=
    Finset.prod_congr rfl fun y hy => by
      rw [subPt_apply_ne D (Finset.mem_erase.1 hy).1]
  rw [e1, e2, subPt_apply_self, subPt_apply_self, subPt_apply_ne D hP.symm,
    subPt_apply_ne D hP, hGs P' P]
  have hγ : 0 < G P P' := hG P P' (Ne.symm hP)
  have hz1 : G P P' ^ (D P - 1) = G P P' ^ D P * (G P P')⁻¹ := by
    rw [zpow_sub₀ hγ.ne', zpow_one, div_eq_mul_inv]
  have hz2 : G P P' ^ (D P' - 1) = G P P' ^ D P' * (G P P')⁻¹ := by
    rw [zpow_sub₀ hγ.ne', zpow_one, div_eq_mul_inv]
  rw [hz1, hz2]
  ring

end ArithCoh.Theta.LambdaLine
