module

public import RequestProject.Jorgenson.Gluing.CappedInputsUpper
public import RequestProject.Jorgenson.Gluing.CappedDensitySplit
public import RequestProject.Jorgenson.Gluing.ExteriorIsoSmooth

/-!
# Capped inputs, part 6: the cap-pair DtN is the mode-block operator; `hX` (T6)

* `KerFormData.dtn_eq_of_dense_dirichlet_eps`: the density version of the identification
  criterion with attainment up to every `ε > 0`;
* `dense_finTrace`: the traces with finitely many nonzero modes are dense in
  `TwoCircleTraceSpace`;
* **`capKerForm_R_eq`**: for the local cap-pair model with the matched weights
  (`matchedWq L`, `matchedWm L`) and cut radii `√2 δ < r₁, r₂` (`δ = capRadius L`), and every
  `μ > 0`, the DtN family is the mode-block operator of the decaying cap mode solutions:
  `R(μ) = capDiskOp₂ (capModeSolutions δ μ (log r₁)) (capModeSolutions δ μ (log r₂))`;
* **`matchedCapPair_R_eq`**: the same for the cap pair of the matched capped base, and
  `matchedCapPair_R_eq_capDiskOp` (`r₁ = r₂ = r₀`: literally `capDiskOp C C` of `CapDtNPair`);
* **`matchedCap_hX`**: `hX` modulo `ExteriorSmoothTransfer`:
  `conjL U (R_cap(μ) − capDiskOp₂ C₁ C₂) = R°_fib(μ)`, `U = capFibreIso p q`;
  `cappedForm_hX` its equal-radii form in the normalization of
  `fibre_cap_norm_R_sub_conjL_le` (`cappedForm`, `nsOutside` with the analytic partitions),
  and `fibre_cap_norm_R_sub_conjL_le_of_transfer` the resulting `a`-bound with `hX` discharged
  by a smooth exterior transfer.
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology InnerProductSpace Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar dbarCoefficient)

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedInputs

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Convergence

/-! ### The identification criterion with attainment up to `ε` -/

section Criterion

variable {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- **Identification criterion, density version with `ε`-attainment.** -/
theorem dtn_eq_of_dense_dirichlet_eps (S : KerFormData V B) {N : B →L[ℝ] B}
    (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hle : ∀ w : V, ⟪N (S.γ w), S.γ w⟫_ℝ ≤ S.a w w) {D : Set B} (hD : Dense D)
    (hatt : ∀ φ ∈ D, ∀ ε > 0, ∃ w : V, S.γ w = φ ∧ S.a w w ≤ ⟪N φ, φ⟫_ℝ + ε) : S.dtn = N := by
  refine CollarDtN.eq_of_inner_self_eq S.dtn_symm hN fun φ => ?_
  have hclosed : IsClosed {φ : B | ⟪S.dtn φ, φ⟫_ℝ = ⟪N φ, φ⟫_ℝ} :=
    isClosed_eq (S.dtn.continuous.inner continuous_id) (N.continuous.inner continuous_id)
  have hsub : D ⊆ {φ : B | ⟪S.dtn φ, φ⟫_ℝ = ⟪N φ, φ⟫_ℝ} := by
    intro ψ hψ
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
    · obtain ⟨w, hw, he⟩ := hatt ψ hψ ε hε
      exact (S.inner_dtn_le ψ hw).trans he
    · have := hle (S.ext ψ)
      rwa [S.γ_ext, ← S.inner_dtn] at this
  have := hclosed.closure_subset_iff.2 hsub
  rw [hD.closure_eq] at this
  exact this (Set.mem_univ φ)

end Criterion

/-! ### Traces with finitely many modes are dense -/

/-- Traces with finitely many nonzero modes. -/
def finTrace : Set TwoCircleTraceSpace :=
  {φ | ∃ F : Finset ℤ, ∀ n ∉ F, (Realify.down φ.fst : lp (fun _ : ℤ => ℂ) 2) n = 0 ∧
    (Realify.down φ.snd : lp (fun _ : ℤ => ℂ) 2) n = 0}

/-- The truncation of an `ℓ²` sequence to a finite set of modes. -/
def lpTrunc (F : Finset ℤ) (x : lp (fun _ : ℤ => ℂ) 2) : lp (fun _ : ℤ => ℂ) 2 :=
  ∑ i ∈ F, lp.single 2 i (x i)

theorem lpTrunc_apply_of_not_mem {F : Finset ℤ} (x : lp (fun _ : ℤ => ℂ) 2) {n : ℤ}
    (hn : n ∉ F) : (lpTrunc F x : ℤ → ℂ) n = 0 := by
  classical
  rw [lpTrunc, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [lp.single_apply, Pi.single_apply, if_neg]
  rintro rfl; exact hn hi

theorem tendsto_lpTrunc (x : lp (fun _ : ℤ => ℂ) 2) :
    Tendsto (fun F => lpTrunc F x) atTop (𝓝 x) := by
  unfold lpTrunc
  exact lp.hasSum_single (E := fun _ : ℤ => ℂ) (by norm_num) x

theorem dense_finTrace : Dense finTrace := by
  intro φ
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm
  have h1 : Tendsto (fun F => (Realify.up (lpTrunc F (Realify.down φ.fst)) : CircleTraceSpace))
      atTop (𝓝 φ.fst) := tendsto_lpTrunc _
  have h2 : Tendsto (fun F => (Realify.up (lpTrunc F (Realify.down φ.snd)) : CircleTraceSpace))
      atTop (𝓝 φ.snd) := tendsto_lpTrunc _
  have h := (e.continuous.tendsto (φ.fst, φ.snd)).comp (h1.prodMk_nhds h2)
  have he : e (φ.fst, φ.snd) = φ := rfl
  rw [he] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun F => ⟨F, fun n hn => ?_⟩)
  exact ⟨lpTrunc_apply_of_not_mem _ hn, lpTrunc_apply_of_not_mem _ hn⟩

/-! ### Symmetry of the mode-block operator -/

theorem inner_map_lpMul_comm {d : ℤ → ℝ} {K : ℝ} (hd : ∀ n, |d n| ≤ K) (x y : CircleTraceSpace) :
    ⟪Realify.map (lpMul d) x, y⟫_ℝ = ⟪Realify.map (lpMul d) y, x⟫_ℝ := by
  have h1 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (lpMul d (Realify.down x))
    (Realify.down y))
  have h2 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (lpMul d (Realify.down y))
    (Realify.down x))
  have e : ∀ n, (⟪(lpMul d (Realify.down x)) n, (Realify.down y : lp (fun _ : ℤ => ℂ) 2) n⟫_ℂ).re =
      (⟪(lpMul d (Realify.down y)) n, (Realify.down x : lp (fun _ : ℤ => ℂ) 2) n⟫_ℂ).re := by
    intro n
    rw [lpMul_apply hd, lpMul_apply hd, RCLike.inner_apply, RCLike.inner_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [e] at h1
  exact h1.unique h2

theorem capDiskOp₂_symm {δ μ S₁ S₂ : ℝ} (C₁ : CapModeSolutions δ μ S₁)
    (C₂ : CapModeSolutions δ μ S₂) {K₁ K₂ : ℝ} (hK₁ : ∀ n, |capDiskEntry C₁.cutDtN n| ≤ K₁)
    (hK₂ : ∀ n, |capDiskEntry C₂.cutDtN n| ≤ K₂) (φ ψ : TwoCircleTraceSpace) :
    ⟪capDiskOp₂ C₁ C₂ φ, ψ⟫_ℝ = ⟪capDiskOp₂ C₁ C₂ ψ, φ⟫_ℝ := by
  rw [capDiskOp₂, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    real_inner_smul_left, real_inner_smul_left, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  congr 1
  have e1 := modeBlockOp_diag_fst (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN) φ
  have e2 := modeBlockOp_diag_snd (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN) φ
  have e3 := modeBlockOp_diag_fst (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN) ψ
  have e4 := modeBlockOp_diag_snd (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN) ψ
  change ⟪(modeBlockOp _ φ).fst, ψ.fst⟫_ℝ + ⟪(modeBlockOp _ φ).snd, ψ.snd⟫_ℝ =
    ⟪(modeBlockOp _ ψ).fst, φ.fst⟫_ℝ + ⟪(modeBlockOp _ ψ).snd, φ.snd⟫_ℝ
  rw [e1, e2, e3, e4, inner_map_lpMul_comm hK₁, inner_map_lpMul_comm hK₂]

/-! ### The criterion for a graph-closure model -/

section GraphCriterion

variable {M' B : Type*} [AddCommGroup M'] [Module ℝ M']
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (qP mP : PosForm M') (γ : M' →ₗ[ℝ] B)

/-- **Identification of the DtN family of a graph-closure model**: a symmetric `N` whose quadratic
form is below `q + μ m` on the local sections, with attainment up to `ε` on a dense set of
traces, is `R(μ)`. -/
theorem graphKerForm_R_eq (hs : Function.Surjective (gγ qP mP γ)) {μ : ℝ} (hμ : 0 < μ)
    {N : B →L[ℝ] B} (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hle : ∀ x, ⟪N (γ x), γ x⟫_ℝ ≤ qP.b x x + μ * mP.b x x) {D : Set B} (hD : Dense D)
    (hatt : ∀ φ ∈ D, ∀ ε > 0, ∃ x, γ x = φ ∧ qP.b x x + μ * mP.b x x ≤ ⟪N φ, φ⟫_ℝ + ε) :
    (graphKerForm qP mP γ hs).R μ = N := by
  rw [KerClosedForm.R_of_pos _ hμ]
  have ha : ∀ w, ((graphKerForm qP mP γ hs).toKerFormData μ hμ).a w w =
      gQ qP mP γ w w + μ * gM qP mP γ w w := fun w => (graphKerForm qP mP γ hs).qt_apply μ w w
  have hγ : ∀ w, ((graphKerForm qP mP γ hs).toKerFormData μ hμ).γ w = gγ qP mP γ w := fun _ => rfl
  refine dtn_eq_of_dense_dirichlet_eps _ hN (fun w => ?_) hD fun φ hφ ε hε => ?_
  · rw [hγ, ha]
    have hcl : IsClosed {w : GV qP mP γ |
        ⟪N (gγ qP mP γ w), gγ qP mP γ w⟫_ℝ ≤ gQ qP mP γ w w + μ * gM qP mP γ w w} := by
      refine isClosed_le ?_ ?_
      · exact (N.continuous.comp (gγ qP mP γ).continuous).inner (gγ qP mP γ).continuous
      · exact ((gQ qP mP γ).continuous.clm_apply continuous_id).add
          (continuous_const.mul ((gM qP mP γ).continuous.clm_apply continuous_id))
    refine (gΦV_denseRange qP mP γ).induction_on w hcl fun x => ?_
    rw [gQ_ΦV, gM_ΦV, gγ_ΦV]
    exact hle x
  · obtain ⟨x, hx, hxe⟩ := hatt φ hφ ε hε
    refine ⟨gΦV qP mP γ x, by rw [hγ, gγ_ΦV, hx], ?_⟩
    rw [ha, gQ_ΦV, gM_ΦV]
    exact hxe

end GraphCriterion

/-! ### The cap-pair DtN identification -/

section Model

variable {L μ r₁ r₂ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₁)
  (h₂ : Real.sqrt 2 * capRadius L < r₂)

/-- The two matched cap mode solutions. -/
abbrev capSol (hμ : 0 < μ) (r : ℝ) : CapModeSolutions (capRadius L) μ (Real.log r) :=
  capModeSolutions (capRadius_pos L) hμ.le (Real.log r)

include h₁ h₂ in
/-- **Attainment for the cap pair** on traces with finitely many modes. -/
theorem capPair_attain (hμ : 0 < μ) {K₁ K₂ : ℝ}
    (hK₁ : ∀ n, |capDiskEntry (capSol (L := L) hμ r₁).cutDtN n| ≤ K₁)
    (hK₂ : ∀ n, |capDiskEntry (capSol (L := L) hμ r₂).cutDtN n| ≤ K₂)
    (φ : TwoCircleTraceSpace) (F : Finset ℤ)
    (hF : ∀ n ∉ F, (Realify.down φ.fst : lp (fun _ : ℤ => ℂ) 2) n = 0 ∧
      (Realify.down φ.snd : lp (fun _ : ℤ => ℂ) 2) n = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : capPre, capγ (pos_of_lt h₁) (pos_of_lt h₂) x = φ ∧
      capQb (matchedWq L) r₁ r₂ x x + μ * capMb (matchedWm L) r₁ r₂ x x ≤
        ⟪capDiskOp₂ (capSol (L := L) hμ r₁) (capSol (L := L) hμ r₂) φ, φ⟫_ℝ + ε := by
  obtain ⟨g₁, hg₁, ht₁, he₁⟩ := chart_upper (L := L) hμ h₁ F
    (fun n => (Realify.down φ.fst : lp (fun _ : ℤ => ℂ) 2) n) (fun n hn => (hF n hn).1)
    (half_pos hε)
  obtain ⟨g₂, hg₂, ht₂, he₂⟩ := chart_upper (L := L) hμ h₂ F
    (fun n => (Realify.down φ.snd : lp (fun _ : ℤ => ℂ) 2) n) (fun n hn => (hF n hn).2)
    (half_pos hε)
  refine ⟨⟨(g₁, g₂), hg₁, hg₂⟩, ?_, ?_⟩
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change Realify.up (capTrace (pos_of_lt h₁) g₁ hg₁) = φ.fst
      exact congrArg Realify.up (lp.ext (funext ht₁))
    · change Realify.up (capTrace (pos_of_lt h₂) g₂ hg₂) = φ.snd
      exact congrArg Realify.up (lp.ext (funext ht₂))
  · have w1 := wPair_add_eq_integral (L := L) (μ := μ) (hg₁.of_le (by exact_mod_cast le_top)) r₁
    have w2 := wPair_add_eq_integral (L := L) (μ := μ) (hg₂.of_le (by exact_mod_cast le_top)) r₂
    have s1 := hasSum_inner_map_lpMul hK₁ φ.fst
    have s2 := hasSum_inner_map_lpMul hK₂ φ.snd
    have f1 : ⟪Realify.map (lpMul (capDiskEntry (capSol (L := L) hμ r₁).cutDtN)) φ.fst,
        φ.fst⟫_ℝ = ∑ n ∈ F, capDiskEntry (capSol (L := L) hμ r₁).cutDtN n *
          ‖(Realify.down φ.fst : lp (fun _ : ℤ => ℂ) 2) n‖ ^ 2 :=
      s1.unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [(hF n hn).1]; simp)
    have f2 : ⟪Realify.map (lpMul (capDiskEntry (capSol (L := L) hμ r₂).cutDtN)) φ.snd,
        φ.snd⟫_ℝ = ∑ n ∈ F, capDiskEntry (capSol (L := L) hμ r₂).cutDtN n *
          ‖(Realify.down φ.snd : lp (fun _ : ℤ => ℂ) 2) n‖ ^ 2 :=
      s2.unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [(hF n hn).2]; simp)
    rw [inner_capDiskOp₂, f1, f2]
    unfold capQb capMb
    simp only
    linarith

include h₁ h₂ in
/-- **The cap-pair DtN is the mode-block operator of the decaying cap mode solutions.** -/
theorem capKerForm_R_eq (hμ : 0 < μ)
    (hs : Function.Surjective (gγ (capQ r₁ r₂ (continuous_matchedWq L) (matchedWq_nonneg L))
      (capM r₁ r₂ (continuous_matchedWm L) (matchedWm_nonneg L)) (capγ (pos_of_lt h₁)
        (pos_of_lt h₂)))) :
    (graphKerForm (capQ r₁ r₂ (continuous_matchedWq L) (matchedWq_nonneg L))
      (capM r₁ r₂ (continuous_matchedWm L) (matchedWm_nonneg L))
      (capγ (pos_of_lt h₁) (pos_of_lt h₂)) hs).R μ =
      capDiskOp₂ (capSol (L := L) hμ r₁) (capSol (L := L) hμ r₂) := by
  obtain ⟨K₁, hK₁⟩ := abs_capDiskEntry_le (capRadius_pos L) hμ (log_sqrt_two_lt h₁)
    (capSol (L := L) hμ r₁)
  obtain ⟨K₂, hK₂⟩ := abs_capDiskEntry_le (capRadius_pos L) hμ (log_sqrt_two_lt h₂)
    (capSol (L := L) hμ r₂)
  refine graphKerForm_R_eq _ _ _ hs hμ (capDiskOp₂_symm _ _ hK₁ hK₂)
    (fun x => capPair_lower hμ h₁ h₂ x) dense_finTrace ?_
  rintro φ ⟨F, hF⟩ ε hε
  exact capPair_attain h₁ h₂ hμ hK₁ hK₂ φ F hF hε

end Model

/-! ### The matched capped base -/

section Matched

open ArithCoh.Archimedean.AtlasPort ArithCoh.Jorgenson.Degeneration
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ) {r₁ r₂ : ℝ}
  (h₁ : Real.sqrt 2 * capRadius L < r₁) (h₁' : r₁ < 1 / 4)
  (h₂ : Real.sqrt 2 * capRadius L < r₂) (h₂' : r₂ < 1 / 4)
  (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The DtN of the cap pair of the matched capped base** (cut radii `r₁`, `r₂`) is the
mode-block operator of the decaying cap mode solutions, for every `μ > 0`. -/
theorem matchedCapPair_R_eq {μ : ℝ} (hμ : 0 < μ) :
    (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt).R μ =
      capDiskOp₂ (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁))
        (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂)) :=
  capKerForm_R_eq h₁ h₂ hμ _

/-- **Equal radii**: the cap pair DtN is `capDiskOp C C` of `CapDtNPair`. -/
theorem matchedCapPair_R_eq_capDiskOp {r₀ : ℝ} (h₀ : Real.sqrt 2 * capRadius L < r₀)
    (h₀' : r₀ < 1 / 4) {μ : ℝ} (hμ : 0 < μ) :
    (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L h₀ h₀' h₀ h₀' Pt).R μ =
      capDiskOp (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₀))
        (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₀)) :=
  matchedCapPair_R_eq B S hcharts A e₁ e₂ he₁ he₂ P L h₀ h₀' h₀ h₀' Pt hμ

/-- `R_cap(μ) − R_pair(μ) = R°_cap(μ)` with the pair DtN identified. -/
theorem matchedCapForm_R_sub_capDiskOp₂ {μ : ℝ} (hμ : 0 < μ) :
    (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt).R μ -
        capDiskOp₂ (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁))
          (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂)) =
      (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt).R μ := by
  rw [← matchedCapPair_R_eq B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt hμ,
    KerClosedSplitting.R_eq_of_closedForm
      (matchedCapSplitting' B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt) hμ,
    add_sub_cancel_right]

end Matched

/-! ### `hX` modulo the smooth exterior transfer -/

section HX

open ArithCoh.Archimedean.AtlasPort ArithCoh.Jorgenson.Degeneration
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX` modulo the smooth exterior transfer** (T6 normalization `U = capFibreIso p q`): for
`μ > 0`, `conjL U (R_cap(μ) − capDiskOp₂ C₁ C₂) = R°_fib(μ)` with the decaying cap mode
solutions `Cᵢ` at the cuts `log rᵢ`. -/
theorem matchedCap_hX
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E (capFibreIso hp hq).symm) {μ : ℝ} (hμ : 0 < μ) :
    conjL (capFibreIso hp hq)
        ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ -
          capDiskOp₂ (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁))
            (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂))) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ := by
  rw [matchedCapForm_R_sub_capDiskOp₂ B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc hμ]
  exact hS.R_outside_capFibreIso hp hq μ

end HX

section HXPair

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Jorgenson.Degeneration
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX` in the normalization of `fibre_cap_norm_R_sub_conjL_le`** (equal cut radii, the
analytic partitions), modulo the smooth exterior transfer. -/
theorem cappedForm_hX
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) →ₗ[ℝ]
      CapSec B S P e₁ e₂ he₁ he₂ hcharts A (spinAnalyticPartition P) L}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) (spinAnalyticPartition P)
      h₁ h₁₂ h₂ L hr₁ hr₂ hr₁ hr₂ E (capFibreIso hp hq).symm) {μ : ℝ} (hμ : 0 < μ) :
    conjL (capFibreIso hp hq)
        ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ -
          capDiskOp (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₀))
            (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₀))) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂).R μ :=
  matchedCap_hX B τ S P e₁ e₂ he₁ he₂ hcharts A _ _ h₁ h₁₂ h₂ L hr₁ hr₂ hr₁ hr₂ hp hq hS hμ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `a`-bound of `PairComparison` with `hX` discharged by a smooth exterior transfer**
(`ℓ ≥ 4`, `T = capCutLength L r₀ ≥ 2`). -/
theorem fibre_cap_norm_R_sub_conjL_le_of_transfer {μ : ℝ} (hμ : 0 < μ)
    (hℓ : 4 ≤ Real.log (ρ₂ / ρ₁)) (hT : 2 ≤ capCutLength L r₀)
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) →ₗ[ℝ]
      CapSec B S P e₁ e₂ he₁ he₂ hcharts A (spinAnalyticPartition P) L}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) (spinAnalyticPartition P)
      h₁ h₁₂ h₂ L hr₁ hr₂ hr₁ hr₂ E (capFibreIso hp hq).symm) :
    ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R μ -
        conjL (capFibreIso hp hq) ((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ)‖ ≤
      capPairA (Real.log (ρ₂ / ρ₁)) (capCutLength L r₀) μ :=
  fibre_cap_norm_R_sub_conjL_le_decay B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ L hr₁ hr₂ hμ hℓ hT
    _ _ hp hq (cappedForm_hX B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ L hr₁ hr₂ hp hq hS hμ)

end HXPair

end ArithCoh.Jorgenson.Gluing.CappedInputs
