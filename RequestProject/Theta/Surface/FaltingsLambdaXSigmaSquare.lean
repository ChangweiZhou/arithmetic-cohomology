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

/-! ### Residues -/

namespace ArithCoh.Theta.LambdaLine

open Complex MeasureTheory
open scoped Distributions

theorem germCoeff_mul {m n : ℤ} {z : ℂ} {F G : ℂ → ℂ} (hF : MeromorphicAt F z)
    (hG : MeromorphicAt G z) (hFo : (m : WithTop ℤ) ≤ meromorphicOrderAt F z)
    (hGo : (n : WithTop ℤ) ≤ meromorphicOrderAt G z) :
    germCoeff (m + n) z (fun w => F w * G w) = germCoeff m z F * germCoeff n z G := by
  have h := (germCoeff_tendsto hF hFo).mul (germCoeff_tendsto hG hGo)
  refine (h.congr' ?_).limUnder_eq
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w - z ≠ 0 := sub_ne_zero.2 hw
  rw [neg_add, zpow_add₀ hw']
  ring

theorem germCoeff_eq_of_eventually_const {m : ℤ} {z a : ℂ} {F : ℂ → ℂ}
    (h : ∀ᶠ w in 𝓝[≠] z, (w - z) ^ (-m) * F w = a) : germCoeff m z F = a :=
  (tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm)).limUnder_eq

/-- **Stokes against a simple pole**: `∫ ∂̄ψ · G = −π · Res_{z₀} G` for `ψ = 1` near `z₀` and `G`
holomorphic on `Ω ∖ {z₀}` with at most a simple pole at `z₀`. -/
theorem integral_localDbar_eq_germCoeff {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℂ)) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hψ1 : ∀ᶠ w in 𝓝 z₀, ψ w = 1) {G : ℂ → ℂ} (hG : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ G w)
    (hGm : MeromorphicAt G z₀) (ho : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt G z₀) :
    (∫ w, localDbar ψ w * G w) = -(Real.pi : ℂ) * germCoeff (-1) z₀ G := by
  classical
  set a := germCoeff (-1) z₀ G
  let H : ℂ → ℂ := fun w => G w - a * (w - z₀)⁻¹
  have hHreg : ∀ w ∈ (Ω : Set ℂ), w ≠ z₀ → AnalyticAt ℂ H w := fun w hw hwz =>
    (hG w hw hwz).sub (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr hwz)))
  have hpm : MeromorphicAt (fun w : ℂ => (-1 : ℂ) * (a * (w - z₀)⁻¹)) z₀ := by fun_prop
  have hpo : ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w : ℂ => (-1 : ℂ) * (a * (w - z₀)⁻¹)) z₀ := by
    have h1 : (fun w : ℂ => (-1 : ℂ) * (a * (w - z₀)⁻¹)) = fun w => (-a) * (w - z₀) ^ (-1 : ℤ) := by
      funext w; rw [zpow_neg_one]; ring
    rw [h1]
    exact complexFibreRR_order_smul (-a) (le_of_eq (complexFibreRR_order_sub_zpow z₀ (-1)).symm)
  have hHeq : H = G + fun w : ℂ => (-1 : ℂ) * (a * (w - z₀)⁻¹) := by
    funext w; simp only [H, Pi.add_apply]; ring
  have hHm : MeromorphicAt H z₀ := by rw [hHeq]; exact hGm.add hpm
  have hpc : germCoeff (-1) z₀ (fun w : ℂ => (-1 : ℂ) * (a * (w - z₀)⁻¹)) = -a := by
    apply germCoeff_eq_of_eventually_const
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - z₀ ≠ 0 := sub_ne_zero.2 hw
    rw [neg_neg, zpow_one]
    field_simp
  have hHc : germCoeff (-1) z₀ H = 0 := by
    rw [hHeq, germCoeff_add hGm hpm ho hpo, hpc]
    ring
  have hHo : 0 ≤ meromorphicOrderAt H z₀ := by
    have hHo1 : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt H z₀ := by
      rw [hHeq]
      exact complexFibreRR_order_add hGm hpm ho hpo
    have := (germCoeff_eq_zero_iff hHm hHo1).1 hHc
    simpa using this
  obtain ⟨Hh, hHh, hHhe⟩ := complexFibreRR_removable Ω.isOpen hz₀ hHreg hHm hHo
  have h0 := (complexFibreRR_localDbar_eventually_zero ψ hψ1).self_of_nhds
  have hpt : (fun w => localDbar ψ w * G w) =
      fun w => a * ((w - z₀)⁻¹ * localDbar ψ w) + localDbar ψ w * Hh w := by
    funext w
    by_cases hw : w = z₀
    · subst hw
      simp only [h0, zero_mul, mul_zero, zero_add]
    · by_cases hwΩ : w ∈ (Ω : Set ℂ)
      · rw [hHhe w hwΩ hw]
        simp only [H]
        ring
      · have hz : localDbar ψ w = 0 := by
          change (chartDbar Ω ψ) w = 0
          exact image_eq_zero_of_notMem_tsupport
            (fun hs => hwΩ ((chartDbar Ω ψ).tsupport_subset hs))
        simp only [hz, zero_mul, mul_zero, add_zero]
  rw [hpt, integral_add ((complexFibreRR_cauchyPompeiu_integrable ψ.hasCompactSupport
      (ψ.contDiff.of_le (by simp)) z₀).const_mul a)
      (integrable_localDbar_test_mul_analytic ψ Hh hHh),
    integral_const_mul, complexFibreRR_cauchyPompeiu ψ.hasCompactSupport
      (ψ.contDiff.of_le (by simp)) z₀,
    integral_localDbar_test_mul_analytic_eq_zero ψ Hh hHh, hψ1.self_of_nhds]
  ring

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Theta.LambdaLine

open Complex MeasureTheory
open scoped Distributions

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsLambdaXSigmaSquareTopology' :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Point charts for the residue theorem, in MDol's chosen charts `complexFibreRRChartAt`. -/
theorem xSigmaPointCharts_exists (S : Finset (ComplexRationalPoint C σ)) :
    ∃ dat : ComplexFibreRRPointCharts C σ hSmooth S,
      ∀ q, dat.chart q = complexFibreRRChartAt (hSmooth := hSmooth) q := by
  classical
  letI := complexRationalPoint_t2Space C σ
  obtain ⟨U, hU, hdisj⟩ := (S : Set (ComplexRationalPoint C σ)).toFinite.t2_separation
  have hex : ∀ q : ComplexRationalPoint C σ, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall ((φ (complexFibreRRChartAt (hSmooth := hSmooth) q)) q) r ⊆
        (φ (complexFibreRRChartAt (hSmooth := hSmooth) q)).target ∩
          (φ (complexFibreRRChartAt (hSmooth := hSmooth) q)).symm ⁻¹' U q := by
    intro q
    set i := complexFibreRRChartAt (hSmooth := hSmooth) q
    have hi : q ∈ (φ i).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
    have hV : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' U q) :=
      (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target (hU q).2
    have hmem : (φ i) q ∈ (φ i).target ∩ (φ i).symm ⁻¹' U q :=
      ⟨(φ i).map_source hi, by
        change (φ i).symm ((φ i) q) ∈ U q
        rw [(φ i).left_inv hi]
        exact (hU q).1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hmem
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr hsub using hex
  refine ⟨⟨fun q => complexFibreRRChartAt (hSmooth := hSmooth) q,
    fun q => complexFibreRRChartAt_mem (hSmooth := hSmooth) q, r, hr,
    fun q => (hsub q).trans inter_subset_left, ?_⟩, fun _ => rfl⟩
  intro q hq q' hq' hne w hw w' hw' heq
  have h1 := (hsub q hw).2
  have h2 := (hsub q' hw').2
  simp only [mem_preimage] at h1 h2
  rw [heq] at h1
  exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hq') hne) h1 h2

variable [ConnectedSpace (ComplexRationalPoint C σ)]
  {ω₀ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth} (hω₀ : ω₀ ≠ 0)

include hω₀ in
/-- **The residue relation on `X_σ`**: for `P ≠ P'`, `f ∈ L(D)` and `ω ∈ Ω(D − P − P')`, the form
`f ω` has at most simple poles at `P`, `P'`, with residues `lead_P f · res_P ω` and
`lead_{P'} f · res_{P'} ω`, and these add up to zero (`complexFibreRR_residue_theorem`). -/
theorem xSigma_resid {D : ComplexFibreAnalyticDivisor C σ} {P P' : ComplexRationalPoint C σ}
    (hP : P ≠ P') (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt (subPt D P) P')) :
    xSigmaLead D P f * xSigmaRes (subPt D P') P (LinearEquiv.ofEq _ _
        (congrArg (complexFibreAnalyticOmegaSubmodule C σ hSmooth)
          (InsertionData.subPt_comm D P P')) ω) +
      xSigmaLead D P' f * xSigmaRes (subPt D P) P' ω = 0 := by
  classical
  set Kd := complexFibreRRCanonicalDivisor hω₀
  set h := complexFibreRROmegaToLFun hω₀ (subPt (subPt D P) P') ω
  set Kp : ComplexFibreAnalyticDivisor C σ := Kd + Finsupp.single P 1 + Finsupp.single P' 1
  have hsum : ∀ q, D q + (Kd - (subPt (subPt D P) P')) q = Kp q := by
    intro q
    simp only [Kp, subPt, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    ring
  set S := D.support ∪ (Kd - (subPt (subPt D P) P')).support ∪ Kp.support
  let Fp : complexFibreAnalyticLSubmodule C σ hSmooth Kp :=
    ⟨complexFibreRRNormalize (hSmooth := hSmooth) S Kp (fun i z => f.val i z * h.val i z),
      complexFibreRRNormalize_memL _ _ (fun q hq => by
          simp only [S, Finset.mem_union, Finsupp.mem_support_iff]; exact Or.inr hq) _
        (fun i z hz hS => by
          simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hS
          exact (f.property.1 i z hz hS.1.1).mul (h.property.1 i z hz hS.1.2))
        (fun i z hz _ => by
          have hm1 := complexFibreRRL_meromorphicAt f hz
          have hm2 := complexFibreRRL_meromorphicAt h hz
          refine ⟨hm1.mul hm2, ?_⟩
          change _ ≤ meromorphicOrderAt (f.val i * h.val i) z
          rw [meromorphicOrderAt_mul hm1 hm2]
          calc ((-Kp ((φ i).symm z) : ℤ) : WithTop ℤ) =
              ((-D ((φ i).symm z) : ℤ) : WithTop ℤ) +
                ((-(Kd - (subPt (subPt D P) P')) ((φ i).symm z) : ℤ) : WithTop ℤ) := by
                rw [← WithTop.coe_add, ← hsum]; congr 1; ring
            _ ≤ _ := add_le_add (complexFibreRRL_order_ge f hz) (complexFibreRRL_order_ge h hz))
        (fun i j z hz _ => by
          change f.val i z * h.val i z = f.val j _ * h.val j _
          rw [f.property.2.2.1 i j z hz, h.property.2.2.1 i j z hz])⟩
  obtain ⟨dat, hdat⟩ := xSigmaPointCharts_exists (hSmooth := hSmooth) Kp.support
  have hres := complexFibreRR_residue_theorem dat
    (fun q hq => Finsupp.mem_support_iff.mpr hq) Fp ω₀
  -- each term is `−π` times a residue
  have hterm : ∀ a : Kp.support, (∫ w, localDbar (dat.cutoff a.val) w *
      (Fp.val (dat.chart a.val) w * ω₀.val (dat.chart a.val) w)) =
      -(Real.pi : ℂ) * germCoeff (-1) (dat.centre a.val)
        (fun w => Fp.val (dat.chart a.val) w * ω₀.val (dat.chart a.val) w) := by
    intro a
    have hct := dat.centre_mem_target a.val
    refine integral_localDbar_eq_germCoeff (dat.cutoff a.val)
      (Metric.mem_ball_self (dat.rad_pos a.val)) (dat.cutoff_eq_one_centre _)
      (fun w hw hwz => (dat.L_analytic_ball Fp a.property hw hwz).mul
        (ω₀.property.1 _ w (dat.ball_sub_target a.val hw)))
      ((complexFibreRRL_meromorphicAt Fp hct).mul (ω₀.property.1 _ _ hct).meromorphicAt) ?_
    change _ ≤ meromorphicOrderAt (Fp.val (dat.chart a.val) * ω₀.val (dat.chart a.val)) _
    rw [meromorphicOrderAt_mul (complexFibreRRL_meromorphicAt Fp hct)
      (ω₀.property.1 _ _ hct).meromorphicAt, complexFibreRR_order_omega₀ hω₀ hct]
    have h1 := complexFibreRRL_order_ge Fp hct
    have hKp : ∀ q, Kp q ≤ Kd q + 1 := by
      intro q
      simp only [Kp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> simp_all
    calc ((-1 : ℤ) : WithTop ℤ)
        ≤ ((-Kp ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) +
          ((Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]
          have := hKp ((φ (dat.chart a.val)).symm (dat.centre a.val))
          exact WithTop.coe_le_coe.2 (by linarith)
      _ ≤ _ := add_le_add_left h1 _
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum] at hres
  have hpi : -(Real.pi : ℂ) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero)
  replace hres := (mul_eq_zero.1 hres).resolve_left hpi
  -- the residue at a point `Q ∈ {P, P'}` in the chart of `Q`
  have hloc : ∀ Q : ComplexRationalPoint C σ, ∀ᶠ w in 𝓝[≠] complexFibreRRCentreAt (hSmooth := hSmooth) Q,
      Fp.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w *
          ω₀.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w =
        f.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w *
          ω.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w := by
    intro Q
    filter_upwards [complexFibreRR_eventually_ne_not_mem (S := S ∪ complexFibreRRCanonicalSet hω₀ (subPt (subPt D P) P'))
      (xSigma_centre_mem (hSmooth := hSmooth) Q)] with w hw
    rw [Finset.mem_union, not_or] at hw
    have hF : Fp.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w =
        f.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w *
          h.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w :=
      complexFibreRRNormalize_of_not_mem (hSmooth := hSmooth) S Kp
        (fun i z => f.val i z * h.val i z) hw.1 hw.2.1
    rw [hF, complexFibreRROmegaToLFun_eq hω₀ (subPt (subPt D P) P') ω hw.1 hw.2.2]
    have h0 := complexFibreRR_omega₀_ne_zero hω₀ hw.1
      (complexFibreRR_not_mem_canonicalSet hω₀ (subPt (subPt D P) P') hw.2.2).2
    field_simp
  have hcoef : ∀ Q : ComplexRationalPoint C σ, ∀ n : ℤ, (subPt (subPt D P) P') Q = D Q - 1 →
      germCoeff (-1) (complexFibreRRCentreAt (hSmooth := hSmooth) Q)
        (fun w => Fp.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w *
          ω₀.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w) =
      germCoeff (-D Q) (complexFibreRRCentreAt (hSmooth := hSmooth) Q)
          (f.val (complexFibreRRChartAt (hSmooth := hSmooth) Q)) *
        germCoeff (D Q - 1) (complexFibreRRCentreAt (hSmooth := hSmooth) Q)
          (ω.val (complexFibreRRChartAt (hSmooth := hSmooth) Q)) := by
    intro Q _ hEQ
    rw [germCoeff_congr (hloc Q)]
    have hz := xSigma_centre_mem (hSmooth := hSmooth) Q
    have hzQ := xSigma_centre_symm (hSmooth := hSmooth) Q
    have hfo := complexFibreRRL_order_ge f hz
    have hωo := complexFibreRROmega_order_ge ω hz
    rw [hzQ] at hfo hωo
    rw [hEQ] at hωo
    rw [show (-1 : ℤ) = -D Q + (D Q - 1) by ring]
    exact germCoeff_mul (complexFibreRRL_meromorphicAt f hz)
      (complexFibreRROmega_meromorphicAt ω hz) hfo hωo
  have hEP : (subPt (subPt D P) P') P = D P - 1 := by
    rw [subPt_apply_ne _ hP, subPt_apply_self]
  have hEP' : (subPt (subPt D P) P') P' = D P' - 1 := by
    rw [subPt_apply_self, subPt_apply_ne _ hP.symm]
  have hPm : P ∈ Kp.support := by
    rw [Finsupp.mem_support_iff]
    have : 0 ≤ Kd P := complexFibreRRCanonicalDivisor_nonneg hω₀ P
    simp only [Kp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg hP.symm]
    omega
  have hP'm : P' ∈ Kp.support := by
    rw [Finsupp.mem_support_iff]
    have : 0 ≤ Kd P' := complexFibreRRCanonicalDivisor_nonneg hω₀ P'
    simp only [Kp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg hP]
    omega
  rw [Finset.sum_eq_add_of_mem (⟨P, hPm⟩ : Kp.support) ⟨P', hP'm⟩ (Finset.mem_univ _)
    (Finset.mem_univ _) (fun h' => hP (congrArg Subtype.val h')) ?_] at hres
  · have hc : ∀ Q : ComplexRationalPoint C σ,
        germCoeff (-1) (dat.centre Q)
          (fun w => Fp.val (dat.chart Q) w * ω₀.val (dat.chart Q) w) =
        germCoeff (-1) (complexFibreRRCentreAt (hSmooth := hSmooth) Q)
          (fun w => Fp.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w *
            ω₀.val (complexFibreRRChartAt (hSmooth := hSmooth) Q) w) := by
      intro Q
      rw [ComplexFibreRRPointCharts.centre, hdat]
    change germCoeff (-1) (dat.centre P) _ + germCoeff (-1) (dat.centre P') _ = 0 at hres
    rw [hc, hc, hcoef P 0 hEP, hcoef P' 0 hEP'] at hres
    rw [xSigmaLead_eq_germ, xSigmaLead_eq_germ, xSigmaRes_eq, xSigmaRes_eq]
    have e1 : (subPt (subPt D P') P) P = D P - 1 := by
      rw [subPt_apply_self, subPt_apply_ne _ hP]
    rw [e1, hEP', LinearEquiv.coe_ofEq_apply]
    exact hres
  · intro a _ ha
    have hct := dat.centre_mem_target a.val
    have hne : (φ (dat.chart a.val)).symm (dat.centre a.val) ≠ P ∧
        (φ (dat.chart a.val)).symm (dat.centre a.val) ≠ P' := by
      rw [ComplexFibreRRPointCharts.centre, (φ _).left_inv (dat.mem a.val)]
      exact ⟨fun h' => ha.1 (Subtype.ext h'), fun h' => ha.2 (Subtype.ext h')⟩
    have hm : MeromorphicAt (fun w => Fp.val (dat.chart a.val) w * ω₀.val (dat.chart a.val) w)
        (dat.centre a.val) :=
      (complexFibreRRL_meromorphicAt Fp hct).mul (ω₀.property.1 _ _ hct).meromorphicAt
    rw [germCoeff_eq_zero_iff hm ?_]
    · change _ ≤ meromorphicOrderAt (Fp.val (dat.chart a.val) * ω₀.val (dat.chart a.val)) _
      rw [meromorphicOrderAt_mul (complexFibreRRL_meromorphicAt Fp hct)
        (ω₀.property.1 _ _ hct).meromorphicAt, complexFibreRR_order_omega₀ hω₀ hct]
      have h1 := complexFibreRRL_order_ge Fp hct
      have hKp : Kp ((φ (dat.chart a.val)).symm (dat.centre a.val)) =
          Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) := by
        simp [Kp, Ne.symm hne.1, Ne.symm hne.2]
      rw [hKp] at h1
      calc (((-1 : ℤ) + 1 : ℤ) : WithTop ℤ) =
          ((-Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) +
            ((Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; congr 1; ring
        _ ≤ _ := add_le_add_left h1 _
    · change _ ≤ meromorphicOrderAt (Fp.val (dat.chart a.val) * ω₀.val (dat.chart a.val)) _
      rw [meromorphicOrderAt_mul (complexFibreRRL_meromorphicAt Fp hct)
        (ω₀.property.1 _ _ hct).meromorphicAt, complexFibreRR_order_omega₀ hω₀ hct]
      have h1 := complexFibreRRL_order_ge Fp hct
      have hKp : Kp ((φ (dat.chart a.val)).symm (dat.centre a.val)) =
          Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) := by
        simp [Kp, Ne.symm hne.1, Ne.symm hne.2]
      rw [hKp] at h1
      calc ((-1 : ℤ) : WithTop ℤ) ≤
          ((-Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) +
            ((Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; exact_mod_cast (by omega)
        _ ≤ _ := add_le_add_left h1 _

end ArithCoh.Theta.LambdaLine

/-! ### Existence of the Theorem-1 metric system on `X_σ` -/

namespace ArithCoh.Theta.LambdaLine

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance faltingsLambdaXSigmaSquareTopology'' :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]
  (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

/-- **All local compatibilities of the square identity hold on `X_σ`** (`g ≥ 1`, `G` symmetric). -/
theorem xSigma_squareCompat (hGs : ∀ p q, G p q = G q p)
    {ω₀ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth} (hω₀ : ω₀ ≠ 0)
    (D : ComplexFibreAnalyticDivisor C σ) {P P' : ComplexRationalPoint C σ} (hP : P ≠ P') :
    (xSigmaInsertionData C σ hSmooth G hG hR).SquareCompat D P P' where
  cL := xSigma_cL G hG hR D P P'
  cΩ := xSigma_cΩ G hG hR D P P'
  lL1 := xSigma_lL1 G hG hR hP
  lL2 := xSigma_lL2 G hG hR hP
  rΩ1 := xSigma_rΩ1 G hG hR hP
  rΩ2 := xSigma_rΩ2 G hG hR hP
  resid := xSigma_resid hω₀ hP
  hκ := xSigmaFibreWeight_square G hG hGs D hP

theorem exists_holomorphicForm_ne_zero (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) :
    ∃ ω₀ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth, ω₀ ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero.1 hg

/-- **Theorem 1, existence, on `X_σ`** (Faltings p.395–396): for a symmetric Green function `G`
(positive off the diagonal, with positive residue metric) and `g ≥ 1`, there is a system of metrics
on all `λ(RΓ(X_σ, O(D)))` making every insertion isomorphism `λ(D) ≅ λ(D − P) ⊗ O(D)[P]` an
isometry, with any prescribed metric `c` on `λ(RΓ(X_σ, O))`; it is unique
(`IsSystem.eq_of_base`). -/
theorem xSigma_exists_system (hGs : ∀ p q, G p q = G q p)
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) {c : ℝ} (hc : 0 < c) :
    ∃ ν : ComplexFibreAnalyticDivisor C σ → ℝ,
      (xSigmaInsertionData C σ hSmooth G hG hR).IsSystem ν ∧ ν 0 = c := by
  obtain ⟨ω₀, hω₀⟩ := exists_holomorphicForm_ne_zero (hSmooth := hSmooth) hg
  exact (xSigmaInsertionData C σ hSmooth G hG hR).exists_system_of_compat
    (fun D P P' hP => xSigma_squareCompat G hG hR hGs hω₀ D hP) hc

end ArithCoh.Theta.LambdaLine
