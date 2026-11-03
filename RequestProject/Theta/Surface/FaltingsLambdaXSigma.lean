module

public import RequestProject.Theta.Surface.FaltingsTheorem1System
public import RequestProject.Faltings.Support.RRAllGenera

/-!
# `λ(RΓ(X_σ, O(D)))` for divisors of complex points: the insertion data of Theorem 1

On `X_σ` (compact connected), with MDol's analytic spaces `L(D)` (`complexFibreAnalyticLSubmodule`)
and `Ω(D) = H⁰(K − D)` (`complexFibreAnalyticOmegaSubmodule`), we build the `InsertionData` of
`FaltingsTheorem1System`:

* `xSigmaIncL D P : L(D − P) ↪ L(D)` (`complexFibreRRLMono`), `xSigmaLead D P : L(D) → ℂ` (the
  coefficient of `z^{−D(P)}` at `P`, MDol's `complexFibreRRLeading`), **`xSigmaLead_ker`**:
  `range incL = ker lead`;
* `xSigmaOmegaRestrict`, `xSigmaIncΩ D P : Ω(D) ↪ Ω(D − P)`, `xSigmaRes D P : Ω(D − P) → ℂ`
  (the coefficient of `z^{D(P) − 1}` at `P`, i.e. the residue pairing with the fibre element
  `z^{−D(P)}` of `O(D)[P]`), **`xSigmaRes_ker`**: `range incΩ = ker res`;
* **`xSigma_jump`**: exactly one of `lead`, `res` is nonzero (analytic Riemann–Roch for all genera,
  `complexFibreAnalyticRiemannRoch_all`);
* the fibre weight `xSigmaFibreWeight G D P = ‖dz‖_G(P)^{−D(P)} · Π_{y ≠ P} G(y, P)^{D(y)}`, the
  norm at `P` of the fibre element of leading coefficient `1` of `O(D)` with its canonical
  admissible metric `‖1‖(x) = Π_y G(y, x)^{D(y)}`, `‖dz‖_G(P) = lim |z − z(P)| / G(P, ·)` the residue
  metric (all in the chart `complexFibreRRChartAt P`);
* **`xSigmaInsertionData`**, and Theorem 1's uniqueness on `X_σ`: **`xSigma_system_unique`**.

Every chart is MDol's `complexFibreRRChartAt P`; the Green function `G` is a parameter (positive
off the diagonal, with positive residue metric); on `X_σ` it is `G_{μ_Ar}`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter Module
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.Theta.LambdaLine

/-! ### Coefficients of meromorphic germs -/

/-- The coefficient of `(w − z)^m` of a germ `F` with `ord_z F ≥ m`. -/
def germCoeff (m : ℤ) (z : ℂ) (F : ℂ → ℂ) : ℂ :=
  limUnder (𝓝[≠] z) fun w => (w - z) ^ (-m) * F w

theorem germCoeff_tendsto {m : ℤ} {z : ℂ} {F : ℂ → ℂ} (hF : MeromorphicAt F z)
    (ho : (m : WithTop ℤ) ≤ meromorphicOrderAt F z) :
    Tendsto (fun w => (w - z) ^ (-m) * F w) (𝓝[≠] z) (𝓝 (germCoeff m z F)) := by
  have hpm : MeromorphicAt (fun w : ℂ => (w - z) ^ (-m)) z := by fun_prop
  have hord : 0 ≤ meromorphicOrderAt (fun w => (w - z) ^ (-m) * F w) z := by
    change 0 ≤ meromorphicOrderAt ((fun w : ℂ => (w - z) ^ (-m)) * F) z
    rw [meromorphicOrderAt_mul hpm hF, complexFibreRR_order_sub_zpow]
    calc (0 : WithTop ℤ) = ((-m : ℤ) : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, neg_add_cancel]; rfl
      _ ≤ _ := add_le_add_right ho _
  obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hpm.mul hF) hord
  have ha' : Tendsto (fun w => (w - z) ^ (-m) * F w) (𝓝[≠] z) (𝓝 a) := ha
  rw [germCoeff, ha'.limUnder_eq]
  exact ha'

theorem germCoeff_eq_zero_iff {m : ℤ} {z : ℂ} {F : ℂ → ℂ} (hF : MeromorphicAt F z)
    (ho : (m : WithTop ℤ) ≤ meromorphicOrderAt F z) :
    germCoeff m z F = 0 ↔ ((m + 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z := by
  have hpm : MeromorphicAt (fun w : ℂ => (w - z) ^ (-m)) z := by fun_prop
  have hgord : meromorphicOrderAt (fun w => (w - z) ^ (-m) * F w) z =
      ((-m : ℤ) : WithTop ℤ) + meromorphicOrderAt F z := by
    change meromorphicOrderAt ((fun w : ℂ => (w - z) ^ (-m)) * F) z = _
    rw [meromorphicOrderAt_mul hpm hF, complexFibreRR_order_sub_zpow]
  have ht := germCoeff_tendsto hF ho
  have hgm : MeromorphicAt (fun w => (w - z) ^ (-m) * F w) z := hpm.mul hF
  constructor
  · intro h0
    rw [h0] at ht
    have hpos : 0 < meromorphicOrderAt (fun w => (w - z) ^ (-m) * F w) z := by
      have hge : 0 ≤ meromorphicOrderAt (fun w => (w - z) ^ (-m) * F w) z := by
        rw [hgord]
        calc (0 : WithTop ℤ) = ((-m : ℤ) : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add, neg_add_cancel]; rfl
          _ ≤ _ := add_le_add_right ho _
      rcases hge.eq_or_lt with h | h
      · obtain ⟨c, hc0, hc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hgm h.symm
        exact absurd (tendsto_nhds_unique ht hc).symm hc0
      · exact h
    rw [hgord] at hpos
    by_cases htop : meromorphicOrderAt F z = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hn, ← WithTop.coe_add] at hpos
      rw [← hn]
      have : 0 < -m + n := by exact_mod_cast hpos
      exact_mod_cast (by omega : m + 1 ≤ n)
  · intro ho'
    have hpos : 0 < meromorphicOrderAt (fun w => (w - z) ^ (-m) * F w) z := by
      rw [hgord]
      by_cases htop : meromorphicOrderAt F z = ⊤
      · rw [htop]; simp
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hn] at ho' ⊢
        rw [← WithTop.coe_add]
        have : m + 1 ≤ n := by exact_mod_cast ho'
        exact_mod_cast (by omega : (0 : ℤ) < -m + n)
    exact tendsto_nhds_unique ht (tendsto_zero_of_meromorphicOrderAt_pos hpos)

theorem germCoeff_add {m : ℤ} {z : ℂ} {F G : ℂ → ℂ} (hF : MeromorphicAt F z)
    (hG : MeromorphicAt G z) (hFo : (m : WithTop ℤ) ≤ meromorphicOrderAt F z)
    (hGo : (m : WithTop ℤ) ≤ meromorphicOrderAt G z) :
    germCoeff m z (F + G) = germCoeff m z F + germCoeff m z G := by
  have h := (germCoeff_tendsto hF hFo).add (germCoeff_tendsto hG hGo)
  refine (h.congr fun w => ?_).limUnder_eq
  simp only [Pi.add_apply]
  ring

theorem germCoeff_smul {m : ℤ} {z : ℂ} {F : ℂ → ℂ} (c : ℂ) (hF : MeromorphicAt F z)
    (hFo : (m : WithTop ℤ) ≤ meromorphicOrderAt F z) :
    germCoeff m z (fun w => c * F w) = c * germCoeff m z F := by
  have h := (germCoeff_tendsto hF hFo).const_mul c
  refine (h.congr fun w => ?_).limUnder_eq
  ring

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsLambdaXSigmaTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Orders in `Ω(E)` do not depend on the chart -/

theorem xSigmaOmega_order_chart {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) {i j : I} {q : ComplexRationalPoint C σ}
    (hi : q ∈ (φ i).source) (hj : q ∈ (φ j).source) :
    meromorphicOrderAt (f.val j) ((φ j) q) = meromorphicOrderAt (f.val i) ((φ i) q) := by
  have hzT : (φ j) q ∈ ((φ j).symm.trans (φ i)).source := by
    refine ⟨(φ j).map_source hj, ?_⟩
    change (φ j).symm ((φ j) q) ∈ (φ i).source
    rw [(φ j).left_inv hj]
    exact hi
  have htr := complexFibreRR_order_transfer (Fi := f.val i) (Fj := f.val j)
    (A := deriv ((φ j).symm.trans (φ i))) hzT
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i).deriv _ hzT)
    (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O j i hzT)
    (fun w hw => by rw [f.property.2.2.1 j i w hw]; ring)
  have hT : ((φ j).symm.trans (φ i)) ((φ j) q) = (φ i) q := by
    change (φ i) ((φ j).symm ((φ j) q)) = _
    rw [(φ j).left_inv hj]
  rw [htr.1, hT]

/-! ### Restriction and monotonicity for `Ω` -/

/-- An element of `Ω(E')` with order `≥ E` everywhere, as an element of `Ω(E)`. -/
def xSigmaOmegaRestrict (E E' : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E')
    (hf : ∀ (i : I) (z : ℂ), z ∈ (φ i).target →
      ((E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth E := by
  classical
  exact ⟨complexFibreRRNormalize (hSmooth := hSmooth) (E.support ∪ E'.support) E f.val,
    complexFibreRRNormalize_memOmega _ E (fun q hq => Finset.mem_union_left _
      (Finsupp.mem_support_iff.mpr hq)) f.val
      (fun i z hz hS => f.property.1 i z hz (Finsupp.notMem_support_iff.mp
        (fun h => hS (Finset.mem_union_right _ h))))
      (fun i z hz _ => ⟨complexFibreRROmega_meromorphicAt f hz, hf i z hz⟩)
      (fun i j z hz _ => f.property.2.2.1 i j z hz)⟩

open Classical in
theorem xSigmaOmegaRestrict_eq (E E' : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E') (hf) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ E.support ∪ E'.support) :
    (xSigmaOmegaRestrict E E' f hf).val i z = f.val i z := by
  classical
  exact complexFibreRRNormalize_of_not_mem _ E f.val hz (by convert hS)

theorem xSigmaOmegaMono_hord (E E' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, E' q ≤ E q)
    (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) (i : I) (z : ℂ) (hz : z ∈ (φ i).target) :
    ((E' ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z :=
  le_trans (by exact_mod_cast hle _) (complexFibreRROmega_order_ge f hz)

/-- The inclusion `Ω(E) → Ω(E')` for `E' ≤ E`. -/
def xSigmaOmegaMono (E E' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, E' q ≤ E q) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth E →ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth E' := by
  classical
  exact
    { toFun := fun f => xSigmaOmegaRestrict E' E f (xSigmaOmegaMono_hord E E' hle f)
      map_add' := fun f g => by
        apply complexFibreRROmega_ext (E'.support ∪ E.support)
        intro i z hz hS
        rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply,
          xSigmaOmegaRestrict_eq _ _ _ _ hz hS, xSigmaOmegaRestrict_eq _ _ _ _ hz hS,
          xSigmaOmegaRestrict_eq _ _ _ _ hz hS]
        rfl
      map_smul' := fun c f => by
        apply complexFibreRROmega_ext (E'.support ∪ E.support)
        intro i z hz hS
        rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
          xSigmaOmegaRestrict_eq _ _ _ _ hz hS, xSigmaOmegaRestrict_eq _ _ _ _ hz hS]
        rfl }

open Classical in
theorem xSigmaOmegaMono_apply_eq (E E' : ComplexFibreAnalyticDivisor C σ)
    (hle : ∀ q, E' q ≤ E q) (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) {i : I}
    {z : ℂ} (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ E'.support ∪ E.support) :
    (xSigmaOmegaMono (hSmooth := hSmooth) E E' hle f).val i z = f.val i z :=
  xSigmaOmegaRestrict_eq E' E f (xSigmaOmegaMono_hord E E' hle f) hz hS

theorem xSigmaOmegaMono_injective (E E' : ComplexFibreAnalyticDivisor C σ)
    (hle : ∀ q, E' q ≤ E q) :
    Function.Injective (xSigmaOmegaMono (hSmooth := hSmooth) E E' hle) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply complexFibreRROmega_ext (E'.support ∪ E.support)
  intro i z hz hS
  have h := congrFun (congrFun (congrArg Subtype.val hf) i) z
  rw [xSigmaOmegaMono_apply_eq E E' hle f hz hS] at h
  exact h

/-! ### The insertion maps at `(D, P)` -/

theorem subPt_le (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    ∀ q, (subPt D P) q ≤ D q := by
  classical
  intro q
  have h0 : 0 ≤ (Finsupp.single P (1 : ℤ)) q := by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  simp only [subPt, Finsupp.coe_sub, Pi.sub_apply]
  omega

theorem subPt_apply_self (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    (subPt D P) P = D P - 1 := by
  simp [subPt]

theorem subPt_apply_ne (D : ComplexFibreAnalyticDivisor C σ) {P q : ComplexRationalPoint C σ}
    (h : q ≠ P) : (subPt D P) q = D q := by
  simp [subPt, Ne.symm h]

/-- `L(D − P) ↪ L(D)`. -/
def xSigmaIncL (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    complexFibreAnalyticLSubmodule C σ hSmooth (subPt D P) →ₗ[ℂ]
      complexFibreAnalyticLSubmodule C σ hSmooth D :=
  complexFibreRRLMono (subPt D P) D (subPt_le D P)

/-- `Ω(D) ↪ Ω(D − P)`. -/
def xSigmaIncΩ (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth D →ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D P) :=
  xSigmaOmegaMono D (subPt D P) (subPt_le D P)

theorem subPt_add_single (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    D = subPt D P + Finsupp.single P 1 := by
  simp [subPt]

/-- **The leading coefficient at `P`**: `L(D) → ℂ`, the coefficient of `z^{−D(P)}` in the chart
`complexFibreRRChartAt P`. -/
def xSigmaLead (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    complexFibreAnalyticLSubmodule C σ hSmooth D →ₗ[ℂ] ℂ :=
  (complexFibreRRLeading (hSmooth := hSmooth) (subPt D P) P).comp
    (LinearEquiv.ofEq _ _ (congrArg (complexFibreAnalyticLSubmodule C σ hSmooth)
      (subPt_add_single D P))).toLinearMap

/-- **The residue-type coefficient at `P`**: `Ω(D − P) → ℂ`, the coefficient of `z^{D(P) − 1}` in
the chart `complexFibreRRChartAt P` (the residue of the product with the fibre element `z^{−D(P)}`
of `O(D)[P]`). -/
def xSigmaRes (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D P) →ₗ[ℂ] ℂ where
  toFun ω := germCoeff ((subPt D P) P) (complexFibreRRCentreAt (hSmooth := hSmooth) P)
    (ω.val (complexFibreRRChartAt (hSmooth := hSmooth) P))
  map_add' ω η := by
    have hz := (φ (complexFibreRRChartAt (hSmooth := hSmooth) P)).map_source
      (complexFibreRRChartAt_mem (hSmooth := hSmooth) P)
    have ho : ∀ ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D P),
        (((subPt D P) P : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
          (ω.val (complexFibreRRChartAt (hSmooth := hSmooth) P))
          (complexFibreRRCentreAt (hSmooth := hSmooth) P) := by
      intro ω
      have := complexFibreRROmega_order_ge ω hz
      rwa [(φ _).left_inv (complexFibreRRChartAt_mem (hSmooth := hSmooth) P)] at this
    exact germCoeff_add (complexFibreRROmega_meromorphicAt ω hz)
      (complexFibreRROmega_meromorphicAt η hz) (ho ω) (ho η)
  map_smul' c ω := by
    have hz := (φ (complexFibreRRChartAt (hSmooth := hSmooth) P)).map_source
      (complexFibreRRChartAt_mem (hSmooth := hSmooth) P)
    have ho := complexFibreRROmega_order_ge ω hz
    rw [(φ _).left_inv (complexFibreRRChartAt_mem (hSmooth := hSmooth) P)] at ho
    exact germCoeff_smul c (complexFibreRROmega_meromorphicAt ω hz) ho

/-! ### Kernels -/

theorem xSigma_centre_symm (P : ComplexRationalPoint C σ) :
    (φ (complexFibreRRChartAt (hSmooth := hSmooth) P)).symm
      (complexFibreRRCentreAt (hSmooth := hSmooth) P) = P :=
  (φ _).left_inv (complexFibreRRChartAt_mem (hSmooth := hSmooth) P)

theorem xSigma_centre_mem (P : ComplexRationalPoint C σ) :
    complexFibreRRCentreAt (hSmooth := hSmooth) P ∈
      (φ (complexFibreRRChartAt (hSmooth := hSmooth) P)).target :=
  (φ _).map_source (complexFibreRRChartAt_mem (hSmooth := hSmooth) P)

/-- **`L(D − P) = ker (leading coefficient at P)`.** -/
theorem xSigmaLead_ker (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    LinearMap.range (xSigmaIncL (hSmooth := hSmooth) D P) =
      LinearMap.ker (xSigmaLead (hSmooth := hSmooth) D P) := by
  classical
  set c := complexFibreRRChartAt (hSmooth := hSmooth) P
  set z := complexFibreRRCentreAt (hSmooth := hSmooth) P
  have hz : z ∈ (φ c).target := xSigma_centre_mem P
  have hzP : (φ c).symm z = P := xSigma_centre_symm P
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    rw [LinearMap.mem_ker, xSigmaLead, LinearMap.comp_apply, complexFibreRRLeading_ker_iff]
    have heq : (xSigmaIncL (hSmooth := hSmooth) D P g).val c =ᶠ[𝓝[≠] z] g.val c := by
      filter_upwards [complexFibreRR_eventually_ne_not_mem
        (S := D.support ∪ (subPt D P).support) hz] with w hw
      exact complexFibreRRLMono_apply_eq _ _ _ g hw.1 hw.2
    have hge := complexFibreRRL_order_ge g hz
    rw [hzP] at hge
    change ((-(subPt D P) P : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt ((xSigmaIncL (hSmooth := hSmooth) D P g).val c) z
    rw [meromorphicOrderAt_congr heq]
    exact hge
  · intro hf
    rw [LinearMap.mem_ker] at hf
    have hord := complexFibreRRLeading_ker_order (subPt D P) P _ hf
    refine ⟨complexFibreRRLRestrict (subPt D P) D f hord, ?_⟩
    apply complexFibreRRL_ext (D.support ∪ (subPt D P).support)
    intro i w hw hS
    rw [xSigmaIncL, complexFibreRRLMono_apply_eq _ _ _ _ hw hS,
      complexFibreRRLRestrict_eq _ _ _ _ hw (by rwa [Finset.union_comm])]

theorem xSigmaRes_eq (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D P)) :
    xSigmaRes D P ω = germCoeff ((subPt D P) P) (complexFibreRRCentreAt (hSmooth := hSmooth) P)
      (ω.val (complexFibreRRChartAt (hSmooth := hSmooth) P)) := rfl

/-- **`Ω(D) = ker (residue coefficient at P)` inside `Ω(D − P)`.** -/
theorem xSigmaRes_ker (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    LinearMap.range (xSigmaIncΩ (hSmooth := hSmooth) D P) =
      LinearMap.ker (xSigmaRes (hSmooth := hSmooth) D P) := by
  classical
  set c := complexFibreRRChartAt (hSmooth := hSmooth) P
  set z := complexFibreRRCentreAt (hSmooth := hSmooth) P
  have hz : z ∈ (φ c).target := xSigma_centre_mem P
  have hzP : (φ c).symm z = P := xSigma_centre_symm P
  have hge : ∀ ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D P),
      (((subPt D P) P : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (ω.val c) z := by
    intro ω
    have := complexFibreRROmega_order_ge ω hz
    rwa [hzP] at this
  have hm1 : (subPt D P) P + 1 = D P := by rw [subPt_apply_self]; ring
  ext ω
  constructor
  · rintro ⟨η, rfl⟩
    rw [LinearMap.mem_ker, xSigmaRes_eq,
      germCoeff_eq_zero_iff (complexFibreRROmega_meromorphicAt _ hz) (hge _), hm1]
    have heq : (xSigmaIncΩ (hSmooth := hSmooth) D P η).val c =ᶠ[𝓝[≠] z] η.val c := by
      filter_upwards [complexFibreRR_eventually_ne_not_mem
        (S := (subPt D P).support ∪ D.support) hz] with w hw
      exact xSigmaOmegaMono_apply_eq _ _ _ η hw.1 hw.2
    rw [meromorphicOrderAt_congr heq]
    have := complexFibreRROmega_order_ge η hz
    rwa [hzP] at this
  · intro hω
    rw [LinearMap.mem_ker, xSigmaRes_eq,
      germCoeff_eq_zero_iff (complexFibreRROmega_meromorphicAt _ hz) (hge _), hm1] at hω
    have hord : ∀ (i : I) (w : ℂ), w ∈ (φ i).target →
        ((D ((φ i).symm w) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (ω.val i) w := by
      intro i w hw
      by_cases hq : (φ i).symm w = P
      · have hPi : P ∈ (φ i).source := hq ▸ (φ i).map_target hw
        have hwi : (φ i) P = w := by rw [← hq, (φ i).right_inv hw]
        have hch := xSigmaOmega_order_chart ω (complexFibreRRChartAt_mem (hSmooth := hSmooth) P) hPi
        rw [hwi] at hch
        rw [hch, hq]
        exact hω
      · have := complexFibreRROmega_order_ge ω hw
        rwa [subPt_apply_ne D hq] at this
    refine ⟨xSigmaOmegaRestrict D (subPt D P) ω hord, ?_⟩
    apply complexFibreRROmega_ext ((subPt D P).support ∪ D.support)
    intro i w hw hS
    rw [xSigmaIncΩ, xSigmaOmegaMono_apply_eq _ _ _ _ hw hS,
      xSigmaOmegaRestrict_eq _ _ _ _ hw (by rwa [Finset.union_comm])]

/-! ### Exactly one jump (Riemann–Roch) -/

open Classical in
theorem finrank_range_functional {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ℓ : V →ₗ[ℂ] ℂ) :
    finrank ℂ (LinearMap.range ℓ) = if ℓ = 0 then 0 else 1 := by
  split_ifs with h
  · rw [h, LinearMap.range_zero, finrank_bot]
  · have hle : finrank ℂ (LinearMap.range ℓ) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    have hne : finrank ℂ (LinearMap.range ℓ) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact h
    omega

variable [ConnectedSpace (ComplexRationalPoint C σ)]

instance xSigmaL_fd (D : ComplexFibreAnalyticDivisor C σ) :
    FiniteDimensional ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) :=
  complexFibreAnalyticL_finiteDimensional D

instance xSigmaΩ_fd (D : ComplexFibreAnalyticDivisor C σ) :
    FiniteDimensional ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) :=
  (complexFibreAnalyticRiemannRoch_all C σ hSmooth D).2.1

/-- **Exactly one of `h⁰` and `h¹` jumps** at each insertion (Riemann–Roch). -/
theorem xSigma_jump (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    (xSigmaLead (hSmooth := hSmooth) D P ≠ 0 ∧ xSigmaRes (hSmooth := hSmooth) D P = 0) ∨
      (xSigmaLead (hSmooth := hSmooth) D P = 0 ∧ xSigmaRes (hSmooth := hSmooth) D P ≠ 0) := by
  have hRR := (complexFibreAnalyticRiemannRoch_all C σ hSmooth D).2.2
  have hRR' := (complexFibreAnalyticRiemannRoch_all C σ hSmooth (subPt D P)).2.2
  have hdeg : complexFibreAnalyticDivisorDeg (subPt D P) = complexFibreAnalyticDivisorDeg D - 1 := by
    rw [subPt, complexFibreAnalyticDivisorDeg_sub, complexFibreAnalyticDivisorDeg_single]
  have hL := LinearMap.finrank_range_add_finrank_ker (xSigmaLead (hSmooth := hSmooth) D P)
  rw [← xSigmaLead_ker, show finrank ℂ (LinearMap.range (xSigmaIncL (hSmooth := hSmooth) D P)) = _
    from LinearMap.finrank_range_of_inj (complexFibreRRLMono_injective _ _ _),
    finrank_range_functional] at hL
  have hΩ := LinearMap.finrank_range_add_finrank_ker (xSigmaRes (hSmooth := hSmooth) D P)
  rw [← xSigmaRes_ker, show finrank ℂ (LinearMap.range (xSigmaIncΩ (hSmooth := hSmooth) D P)) = _
    from LinearMap.finrank_range_of_inj (xSigmaOmegaMono_injective _ _ _),
    finrank_range_functional] at hΩ
  rw [hdeg] at hRR'
  by_cases h1 : xSigmaLead (hSmooth := hSmooth) D P = 0 <;>
    by_cases h2 : xSigmaRes (hSmooth := hSmooth) D P = 0 <;> simp only [h1, h2, if_true,
      if_false] at hL hΩ
  · exfalso; omega
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exfalso; omega

/-! ### The fibre metric and the insertion data -/

/-- The residue metric `‖dz‖_G(P) = lim_{w → z(P)} |w − z(P)| / G(P, z⁻¹ w)` of the chart
coordinate of `complexFibreRRChartAt P`. -/
def xSigmaResNorm (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (P : ComplexRationalPoint C σ) : ℝ :=
  limUnder (𝓝[≠] complexFibreRRCentreAt (hSmooth := hSmooth) P) fun w =>
    ‖w - complexFibreRRCentreAt (hSmooth := hSmooth) P‖ /
      G P ((φ (complexFibreRRChartAt (hSmooth := hSmooth) P)).symm w)

/-- **The fibre metric of `O(D)[P]`**: the norm of the fibre element with leading coefficient `1`
(`z^{−D(P)}`) for the canonical admissible metric `‖1‖(x) = Π_y G(y, x)^{D(y)}` of `O(D)`:
`‖dz‖_G(P)^{−D(P)} · Π_{y ≠ P} G(y, P)^{D(y)}`. -/
def xSigmaFibreWeight (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) : ℝ := by
  classical
  exact xSigmaResNorm (hSmooth := hSmooth) G P ^ (-D P) * ∏ y ∈ D.support.erase P, G y P ^ (D y)

theorem xSigmaFibreWeight_pos {G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ}
    (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)
    (D : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ) :
    0 < xSigmaFibreWeight (hSmooth := hSmooth) G D P := by
  classical
  unfold xSigmaFibreWeight
  refine mul_pos (zpow_pos (hR P) _) (Finset.prod_pos fun y hy => zpow_pos (hG y P ?_) _)
  exact fun h => (Finset.mem_erase.1 hy).1 h.symm

variable (C σ hSmooth) in
/-- **The insertion data of Theorem 1 on `X_σ`** for the Green function `G`. -/
def xSigmaInsertionData (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p) :
    InsertionData (ComplexRationalPoint C σ) (I → ℂ → ℂ) (I → ℂ → ℂ) where
  L := complexFibreAnalyticLSubmodule C σ hSmooth
  Ω := complexFibreAnalyticOmegaSubmodule C σ hSmooth
  finL := fun D => inferInstance
  finΩ := fun D => inferInstance
  incL := xSigmaIncL
  incΩ := xSigmaIncΩ
  lead := xSigmaLead
  res := xSigmaRes
  incL_inj := fun D P => complexFibreRRLMono_injective _ _ _
  incΩ_inj := fun D P => xSigmaOmegaMono_injective _ _ _
  lead_ker := xSigmaLead_ker
  res_ker := xSigmaRes_ker
  jump := xSigma_jump
  κ := xSigmaFibreWeight (hSmooth := hSmooth) G
  κ_pos := xSigmaFibreWeight_pos hG hR

/-- **Theorem 1, uniqueness, on `X_σ`**: two systems of metrics on the
`λ(RΓ(X_σ, O(D)))` (`D` a divisor of complex points) for which every insertion isomorphism
`λ(D) ≅ λ(D − P) ⊗ O(D)[P]` is an isometry differ by one common positive scalar. -/
theorem xSigma_system_unique (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)
    {ν ν' : ComplexFibreAnalyticDivisor C σ → ℝ}
    (hν : (xSigmaInsertionData C σ hSmooth G hG hR).IsSystem ν)
    (hν' : (xSigmaInsertionData C σ hSmooth G hG hR).IsSystem ν') :
    ∃ c : ℝ, 0 < c ∧ ∀ D, ν' D = c * ν D :=
  hν.unique hν'

end ArithCoh.Theta.LambdaLine
