import FaltingsLambdaXSigmaGreen

/-! # D03 on `X_σ` (Faltings p.401–402): the λ-norm in degree `g − 1` is `exp(−δ/8) · ‖θ‖⁻¹`

**Convention.** Our `λ(RΓ(X_σ, O(D)))` is `Λ^{top} L(D) ⊗ Λ^{top} Ω(D)`; it is Faltings'
`λ(H⁰) ⊗ λ(H¹)^{⊗−1}` through Serre duality `H¹(O(D)) ≅ Ω(D)^∨`, the inverse of a determinant line of
`Ω(D)^∨` being the determinant line of `Ω(D)` (isometrically). A system `ν` gives the norm
`‖∧v ⊗ ∧w‖ = ν(D)·|det v|·|det w|`; when `L(D) = Ω(D) = 0` the line is `ℂ` and `ν(D) = ‖1‖`.
The normalization is Faltings' p.401: `‖1 ⊗ ω₁ ∧ … ∧ ω_g‖ = 1` on `λ(RΓ(O))` for an orthonormal
`(ω_j)` (the Serre-dual form of his `‖ω₁∧…∧ω_g‖ = 1` on `λ(RΓ(Ω¹))`).

* `green_ratio_tendsto`, `green_ratio_chart_change`: the residue metric in two frame charts
  differs by `|τ'|`;
* `chainDiv_eq_Ico`, `chainDiv_apply`, `fibreWeight_chain`: the divisors and fibre weights along
  `ΣP − Q ⊃ … ⊃ −Q`;
* **`xSigma_chain_norm`**: for every system with the normalization above and every configuration
  with `det ω_j(P_k) ≠ 0`, `P_j` distinct, `Q ∉ {P_j}`:
  `ν(ΣP − Q) · R(P, Q) = 1`, `R = ‖det ω_j(P_k)‖ Π_j G(P_j,Q) / Π_{j<k} G(P_j,P_k)`;
* **`xSigma_D03`** (at `μ_Ar`, with D04's `δ`): `ν(ΣP − Q) = exp(−δ/8) · ‖θ‖(ΣP − Q)⁻¹`, Faltings'
  printed form "a multiple of the inverse of the norm of the section 1 of O(Θ)", and the inverted
  form `ν(ΣP − Q)⁻¹ = exp(δ/8) ‖θ‖(ΣP − Q)` (the norm of the dual line). -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData
open scoped Topology ContDiff

namespace ArithCoh.Faltings.Noether

local instance faltingsLambdaD03Topology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsLambdaD03Compact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsLambdaD03T2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-! ### Divisors along the chain (abstract) -/

section Chain

variable {X : Type*} [DecidableEq X]

theorem chainDiv_eq_sub (D : X →₀ ℤ) (Qs : ℕ → X) (k : ℕ) :
    chainDiv D Qs k = D - ∑ m ∈ Finset.range k, Finsupp.single (Qs m) 1 := by
  induction k with
  | zero => simp [chainDiv]
  | succ k ih =>
    rw [chainDiv, ih, Finset.sum_range_succ, subPt]
    abel

theorem chainDiv_eq_Ico (Qs : ℕ → X) (Q : X) {g k : ℕ} (hk : k ≤ g) :
    chainDiv (∑ m ∈ Finset.range g, Finsupp.single (Qs m) 1 - Finsupp.single Q 1) Qs k =
      ∑ m ∈ Finset.Ico k g, Finsupp.single (Qs m) 1 - Finsupp.single Q 1 := by
  rw [chainDiv_eq_sub, Finset.sum_Ico_eq_sub _ hk]
  abel

theorem chainDiv_apply (Qs : ℕ → X) (Q : X) {g k : ℕ} (hk : k ≤ g) (y : X) :
    chainDiv (∑ m ∈ Finset.range g, Finsupp.single (Qs m) 1 - Finsupp.single Q 1) Qs k y =
      (∑ m ∈ Finset.Ico k g, if Qs m = y then (1 : ℤ) else 0) - if Q = y then 1 else 0 := by
  rw [chainDiv_eq_Ico Qs Q hk, Finsupp.sub_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]

/-- Injectivity data of the chain points. -/
structure ChainPoints (Qs : ℕ → X) (Q : X) (g : ℕ) : Prop where
  inj : ∀ m < g, ∀ m' < g, Qs m = Qs m' → m = m'
  ne : ∀ m < g, Qs m ≠ Q

theorem indicator_sum_Ico {Qs : ℕ → X} {Q : X} {g : ℕ} (hc : ChainPoints Qs Q g) {k : ℕ}
    {m₀ : ℕ} (hm₀ : m₀ ∈ Finset.Ico k g) :
    (∑ m ∈ Finset.Ico k g, if Qs m = Qs m₀ then (1 : ℤ) else 0) = 1 := by
  rw [Finset.sum_eq_single m₀]
  · simp
  · intro m hm hne
    rw [if_neg]
    intro h
    exact hne (hc.inj m (Finset.mem_Ico.1 hm).2 m₀ (Finset.mem_Ico.1 hm₀).2 h)
  · intro h; exact absurd hm₀ h

theorem indicator_sum_Ico_of_not {Qs : ℕ → X} {k g : ℕ} {y : X}
    (h : ∀ m ∈ Finset.Ico k g, Qs m ≠ y) :
    (∑ m ∈ Finset.Ico k g, if Qs m = y then (1 : ℤ) else 0) = 0 :=
  Finset.sum_eq_zero fun m hm => if_neg (h m hm)

theorem chainDiv_apply_cases {Qs : ℕ → X} {Q : X} {g : ℕ} (hc : ChainPoints Qs Q g) {k : ℕ}
    (hk : k ≤ g) (y : X) :
    let E := chainDiv (∑ m ∈ Finset.range g, Finsupp.single (Qs m) 1 - Finsupp.single Q 1) Qs k
    E y ≤ 1 ∧ (E y = 1 → ∃ m ∈ Finset.Ico k g, Qs m = y) ∧ (y = Q → E y = -1) ∧
      (∀ m ∈ Finset.Ico k g, Qs m = y → E y = 1) ∧
      ((∀ m ∈ Finset.Ico k g, Qs m ≠ y) → y ≠ Q → E y = 0) := by
  intro E
  have hE : E y = _ := chainDiv_apply Qs Q hk y
  by_cases hy : ∃ m ∈ Finset.Ico k g, Qs m = y
  · obtain ⟨m₀, hm₀, rfl⟩ := hy
    have hQ : Q ≠ Qs m₀ := fun h => hc.ne m₀ (Finset.mem_Ico.1 hm₀).2 h.symm
    rw [indicator_sum_Ico hc hm₀, if_neg hQ, sub_zero] at hE
    exact ⟨hE.le, fun _ => ⟨m₀, hm₀, rfl⟩, fun h => absurd h.symm hQ, fun _ _ _ => hE,
      fun h => absurd rfl (h m₀ hm₀)⟩
  · push_neg at hy
    rw [indicator_sum_Ico_of_not hy] at hE
    refine ⟨?_, fun h => ?_, fun h => ?_, fun m hm h => absurd h (hy m hm), fun _ hQ => ?_⟩
    · rw [hE]; split_ifs <;> norm_num
    · rw [hE] at h; split_ifs at h <;> norm_num at h
    · rw [hE, if_pos h.symm]; norm_num
    · rw [hE, if_neg (Ne.symm hQ)]; norm_num

end Chain

/-! ### Products of zpowers over a fixed finite set -/

section Weight

variable {X : Type*} [DecidableEq X] (G : X → X → ℝ) (T : Finset X) (R : X)

/-- `Π_{y ∈ T ∖ {R}} G(y, R)^{E(y)}`. -/
def wProd (E : X →₀ ℤ) : ℝ := ∏ y ∈ T.erase R, G y R ^ (E y)

variable {G T R}

theorem wProd_add (hG : ∀ y, y ≠ R → G y R ≠ 0) (E E' : X →₀ ℤ) :
    wProd G T R (E + E') = wProd G T R E * wProd G T R E' := by
  unfold wProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [Finsupp.add_apply, zpow_add₀ (hG y (Finset.mem_erase.1 hy).1)]

theorem wProd_sub (hG : ∀ y, y ≠ R → G y R ≠ 0) (E E' : X →₀ ℤ) :
    wProd G T R (E - E') = wProd G T R E / wProd G T R E' := by
  unfold wProd
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [Finsupp.sub_apply, zpow_sub₀ (hG y (Finset.mem_erase.1 hy).1)]

theorem wProd_zero : wProd G T R 0 = 1 := by
  simp [wProd]

theorem wProd_sum (hG : ∀ y, y ≠ R → G y R ≠ 0) (s : Finset ℕ) (f : ℕ → X →₀ ℤ) :
    wProd G T R (∑ m ∈ s, f m) = ∏ m ∈ s, wProd G T R (f m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wProd_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, wProd_add hG, ih, Finset.prod_insert ha]

theorem wProd_single (y₀ : X) :
    wProd G T R (Finsupp.single y₀ 1) = if y₀ ∈ T.erase R then G y₀ R else 1 := by
  unfold wProd
  have : ∀ y ∈ T.erase R, G y R ^ ((Finsupp.single y₀ (1 : ℤ)) y) =
      if y₀ = y then G y R else 1 := by
    intro y _
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl this, Finset.prod_ite_eq]

end Weight

/-! ### The residue metric in two frame charts -/

section Generic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

theorem green_ratio_tendsto (p : ComplexRationalPoint C σ) (i : ComplexFibreLineFrameChartIndex C σ O)
    (hp : p ∈ (φ i).source) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun w => ‖w - φ i p‖ / GA p ((φ i).symm w)) (𝓝[≠] (φ i p)) (𝓝 r) := by
  obtain ⟨s, hs, hev⟩ := xSigmaGreen_pole_frame C σ hSmooth P A hConnected p i hp
  refine ⟨Real.exp (-s (φ i p)), Real.exp_pos _, ?_⟩
  have hc : Tendsto (fun w => Real.exp (-s w)) (𝓝[≠] (φ i p)) (𝓝 (Real.exp (-s (φ i p)))) :=
    ((Real.continuous_exp.continuousAt.comp hs.continuousAt.neg).tendsto).mono_left
      nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((φ i).open_target.mem_nhds ((φ i).map_source hp))] with w hw hww hwt
  have hne : (φ i).symm w ≠ p := by
    intro h
    apply hww
    rw [← h, (φ i).right_inv hwt]
    rfl
  have hGpos := xSigmaGreen_pos' C σ hSmooth P A hConnected p _ hne
  have hn : 0 < ‖w - φ i p‖ := norm_pos_iff.2 (sub_ne_zero.2 hww)
  have hG' : GA p ((φ i).symm w) = ‖w - φ i p‖ * Real.exp (s w) := by
    rw [← Real.exp_log hGpos, hw, Real.exp_add, Real.exp_log hn]
  rw [hG', Real.exp_neg]
  field_simp

/-- **Chart change of the residue metric**: `r_j = |τ'| r_i`, `τ = φ_i⁻¹ ≫ φ_j`. -/
theorem green_ratio_chart_change (p : ComplexRationalPoint C σ)
    (i j : ComplexFibreLineFrameChartIndex C σ O) (hi : p ∈ (φ i).source)
    (hj : p ∈ (φ j).source) {ri rj : ℝ}
    (hri : Tendsto (fun w => ‖w - φ i p‖ / GA p ((φ i).symm w)) (𝓝[≠] (φ i p)) (𝓝 ri))
    (hrj : Tendsto (fun w => ‖w - φ j p‖ / GA p ((φ j).symm w)) (𝓝[≠] (φ j p)) (𝓝 rj)) :
    rj = ‖deriv ((φ i).symm.trans (φ j)) (φ i p)‖ * ri := by
  set T := (φ i).symm.trans (φ j)
  set z := φ i p
  have hz : z ∈ T.source := ⟨(φ i).map_source hi, by
    change (φ i).symm (φ i p) ∈ (φ j).source; rw [(φ i).left_inv hi]; exact hj⟩
  have hTz : T z = φ j p := by
    change (φ j) ((φ i).symm (φ i p)) = _; rw [(φ i).left_inv hi]
  have hd : HasDerivAt T (deriv T z) z :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O i j) z
      hz).differentiableAt.hasDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).norm
  have hTt : Tendsto T (𝓝[≠] z) (𝓝[≠] (φ j p)) := by
    rw [← hTz]
    refine tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (T.open_source.mem_nhds hz)]
      with w hw hws
    exact fun h => hw (T.injOn hws hz h)
  have hcomp := hrj.comp hTt
  have hprod := hslope.mul hri
  have heq : (fun w => ‖w - φ j p‖ / GA p ((φ j).symm w)) ∘ T =ᶠ[𝓝[≠] z]
      fun w => ‖slope T z w‖ * (‖w - z‖ / GA p ((φ i).symm w)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (T.open_source.mem_nhds hz)]
      with w hw hws
    have hw' : w - z ≠ 0 := sub_ne_zero.2 hw
    have hsymm : (φ j).symm (T w) = (φ i).symm w := (φ j).left_inv hws.2
    simp only [Function.comp_apply, hsymm, slope_def_field, norm_div, ← hTz]
    field_simp
  exact tendsto_nhds_unique (hcomp.congr' heq) hprod

end Generic

section Main

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "SP" => complexFibrePartitionHolAtlas C σ hSmooth P
local notation "Ω₀" => complexFibreAnalyticOmegaSubmodule C σ hSmooth 0

theorem one_le_order_of_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h0 : f z = 0) :
    ((1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  rw [hf.meromorphicOrderAt_eq]
  have h := hf.analyticOrderAt_ne_zero.2 h0
  cases hn : analyticOrderAt f z with
  | top => simp
  | coe n =>
    rw [hn] at h
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h)
    simp only [ENat.map_coe]
    exact_mod_cast this

/-- The theta forms of the partition atlas, as `Ω(0)`. -/
def holToΩ0 : holForms (SP) ≃ₗ[ℂ] Ω₀ :=
  (complexFibreFormsEquivPartitionHolForms C σ hSmooth P).symm.trans
    (LinearEquiv.ofEq _ _ (complexFibreAnalyticOmegaSubmodule_zero C σ hSmooth).symm)

theorem holToΩ0_val (η : holForms (SP)) (k : P.frames) (z : ℂ) :
    (holToΩ0 C σ hSmooth P η).val k.val z = η.1 k z :=
  congrArg (fun t : holForms (SP) => t.1 k z)
    ((complexFibreFormsEquivPartitionHolForms C σ hSmooth P).apply_symm_apply η)

theorem evalForm_eq_val (η : holForms (SP)) (p : ComplexRationalPoint C σ) :
    evalForm (S := SP) p η = (holToΩ0 C σ hSmooth P η).val (atlasChartIdx (SP) p).val
      (φ (atlasChartIdx (SP) p).val p) :=
  (holToΩ0_val C σ hSmooth P η _ _).symm

/-- Values of an element of `Ω(0)` in two charts at `p`. -/
theorem omega0_value_chart (w0 : Ω₀) (p : ComplexRationalPoint C σ)
    (i j : ComplexFibreLineFrameChartIndex C σ O) (hi : p ∈ (φ i).source)
    (hj : p ∈ (φ j).source) :
    w0.val i (φ i p) = w0.val j (φ j p) * deriv ((φ i).symm.trans (φ j)) (φ i p) := by
  have hz : φ i p ∈ ((φ i).symm.trans (φ j)).source := ⟨(φ i).map_source hi, by
    change (φ i).symm (φ i p) ∈ (φ j).source; rw [(φ i).left_inv hi]; exact hj⟩
  have h := w0.property.2.2.1 i j (φ i p) hz
  have hT : ((φ i).symm.trans (φ j)) (φ i p) = φ j p := by
    change (φ j) ((φ i).symm (φ i p)) = _; rw [(φ i).left_inv hi]
  rw [h, hT]

/-- The residue coefficient at a point where the divisor drops to `0`, of an element agreeing
near `P` with a holomorphic form `η`, is the value of `η`. -/
theorem xSigmaRes_eq_value {D : ComplexFibreAnalyticDivisor C σ} {p : ComplexRationalPoint C σ}
    (h0 : (subPt D p) p = 0) (w0 : complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D p))
    (η : Ω₀)
    (heq : w0.val (complexFibreRRChartAt (hSmooth := hSmooth) p) =ᶠ[𝓝[≠] complexFibreRRCentreAt
      (hSmooth := hSmooth) p] η.val (complexFibreRRChartAt (hSmooth := hSmooth) p)) :
    xSigmaRes D p w0 = η.val (complexFibreRRChartAt (hSmooth := hSmooth) p)
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) := by
  rw [xSigmaRes_eq, h0, germCoeff_congr heq]
  have han : AnalyticAt ℂ (η.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) :=
    η.property.1 _ _ (xSigma_centre_mem (hSmooth := hSmooth) p) rfl
  refine ((han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr ?_).limUnder_eq
  intro w; simp

theorem volAbs_comp_perm {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (v : Fin n → V) (e : Equiv.Perm (Fin n)) : volAbs (v ∘ e) = volAbs v := by
  by_cases hm : n = finrank ℂ V
  · obtain ⟨c', A', hA⟩ := volAbs_eq_alt hm
    rw [hA, hA, A'.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  · rw [volAbs_of_ne _ hm, volAbs_of_ne _ hm]

theorem resNorm_eq_of_tendsto (p : ComplexRationalPoint C σ) {r : ℝ}
    (h : Tendsto (fun w => ‖w - φ (atlasChartIdx (SP) p).val p‖ /
      GA p ((φ (atlasChartIdx (SP) p).val).symm w)) (𝓝[≠] (φ (atlasChartIdx (SP) p).val p)) (𝓝 r)) :
    resNorm (S := SP) (GA) p = r :=
  h.limUnder_eq

theorem xSigmaResNorm_eq_of_tendsto (p : ComplexRationalPoint C σ) {r : ℝ}
    (h : Tendsto (fun w => ‖w - φ (complexFibreRRChartAt (hSmooth := hSmooth) p) p‖ /
      GA p ((φ (complexFibreRRChartAt (hSmooth := hSmooth) p)).symm w))
      (𝓝[≠] (φ (complexFibreRRChartAt (hSmooth := hSmooth) p) p)) (𝓝 r)) :
    xSigmaResNorm (hSmooth := hSmooth) (GA) p = r :=
  h.limUnder_eq

/-- `r_part(p) = |τ'_p| · r_MDol(p)`. -/
theorem resNorm_eq_deriv_mul (p : ComplexRationalPoint C σ) :
    resNorm (S := SP) (GA) p =
      ‖deriv ((φ (complexFibreRRChartAt (hSmooth := hSmooth) p)).symm.trans
        (φ (atlasChartIdx (SP) p).val)) (φ (complexFibreRRChartAt (hSmooth := hSmooth) p) p)‖ *
        xSigmaResNorm (hSmooth := hSmooth) (GA) p := by
  have hi := complexFibreRRChartAt_mem (hSmooth := hSmooth) p
  have hj : p ∈ (φ (atlasChartIdx (SP) p).val).source := mem_atlasChartIdx (SP) p
  obtain ⟨ri, -, hri⟩ := green_ratio_tendsto C σ hSmooth P A hConnected p _ hi
  obtain ⟨rj, -, hrj⟩ := green_ratio_tendsto C σ hSmooth P A hConnected p _ hj
  rw [resNorm_eq_of_tendsto C σ hSmooth P A hConnected p hrj,
    xSigmaResNorm_eq_of_tendsto C σ hSmooth P A hConnected p hri]
  exact green_ratio_chart_change C σ hSmooth P A hConnected p _ _ hi hj hri hrj

end Main

section ChainNorm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  [ConnectedSpace (ComplexRationalPoint C σ)]

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "SP" => complexFibrePartitionHolAtlas C σ hSmooth P
local notation "Ω₀" => complexFibreAnalyticOmegaSubmodule C σ hSmooth 0
local notation "dG" => xSigmaGreenInsertionData C σ hSmooth P A hConnected
local notation "gS" => genus (complexFibrePartitionHolAtlas C σ hSmooth P)

theorem finrank_Ω_step {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
    [Module ℂ AΩ] (d : InsertionData X AL AΩ) (D : X →₀ ℤ) (R : X) (h : d.res D R ≠ 0) :
    finrank ℂ (d.Ω (subPt D R)) = finrank ℂ (d.Ω D) + 1 := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker (d.res D R)
  rw [← d.res_ker, LinearMap.finrank_range_of_inj (d.incΩ_inj D R), finrank_range_functional,
    if_neg h] at hrn
  omega

set_option maxHeartbeats 1000000 in
/-- **The Theorem-1 norm along the chain `−Q ⊂ P₀ − Q ⊂ … ⊂ ΣP − Q`.** For a system normalized by
`‖1 ⊗ b₁ ∧ … ∧ b_g‖ = 1` on `λ(RΓ(O))` and a configuration with `det b_a(P_l) ≠ 0`, distinct `P_l`
and `Q ∉ {P_l}`: `ν(ΣP − Q) · R(P, Q) = 1`. -/
theorem xSigma_chain_norm {ν : ComplexFibreAnalyticDivisor C σ → ℝ} (hν : (dG).IsSystem ν)
    (b : Module.Basis (Fin (genus (SP))) ℂ (holForms (SP)))
    (hnorm : ν 0 * volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1) *
      volAbs (holToΩ0 C σ hSmooth P ∘ b) = 1)
    (Pt : Fin (genus (SP)) → ComplexRationalPoint C σ) (hinj : Function.Injective Pt)
    (hdet : (evalMatrix b Pt).det ≠ 0) (Q : ComplexRationalPoint C σ) (hQ : ∀ j, Q ≠ Pt j) :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) *
      (detNormG b (GA) Pt * (∏ j, GA (Pt j) Q) / pairProd (GA) Pt) = 1 := by
  classical
  set Qs : ℕ → ComplexRationalPoint C σ := fun m => if h : m < gS then Pt ⟨m, h⟩ else Q
  have hQs : ∀ l : Fin gS, Qs l = Pt l := fun l => by simp [Qs, l.isLt]
  have hcp : ChainPoints Qs Q gS := by
    refine ⟨fun m hm m' hm' h => ?_, fun m hm h => hQ ⟨m, hm⟩ ?_⟩
    · simp only [Qs, dif_pos hm, dif_pos hm'] at h
      exact congrArg Fin.val (hinj h)
    · simp only [Qs, dif_pos hm] at h; exact h.symm
  set D' := ∑ m ∈ Finset.range gS, Finsupp.single (Qs m) (1 : ℤ) - Finsupp.single Q 1
  have hD : ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1 = D' := by
    simp only [D']
    rw [← Fin.sum_univ_eq_sum_range (fun m => Finsupp.single (Qs m) (1 : ℤ))]
    simp only [hQs]
  have hEg : chainDiv D' Qs gS = subPt 0 Q := by
    rw [chainDiv_eq_Ico Qs Q le_rfl, Finset.Ico_self, Finset.sum_empty]
  -- the dual basis
  set M := evalMatrix b Pt
  set ηH : Fin gS → holForms (SP) := fun m => ∑ a, M⁻¹ m a • b a
  have hηH : ∀ m l, evalForm (S := SP) (Pt l) (ηH m) = if m = l then 1 else 0 := by
    intro m l
    have h1 : (M⁻¹ * M) m l = if m = l then 1 else 0 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
    rw [← h1, Matrix.mul_apply]
    simp only [ηH, map_sum, map_smul, smul_eq_mul]
    rfl
  set ηΩ : Fin gS → Ω₀ := fun m => holToΩ0 C σ hSmooth P (ηH m)
  have hηval : ∀ m l, (ηΩ m).val (atlasChartIdx (SP) (Pt l)).val
      (φ (atlasChartIdx (SP) (Pt l)).val (Pt l)) = if m = l then 1 else 0 := fun m l => by
    rw [← hηH m l, evalForm_eq_val]
  -- vanishing of `η_m` at the other points, in any chart
  have hvan : ∀ (m l : Fin gS), m ≠ l → ∀ (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
      z ∈ (φ i).target → (φ i).symm z = Pt l → (ηΩ m).val i z = 0 := by
    intro m l hml i z hz hzl
    have hzi : z = φ i (Pt l) := by rw [← hzl, (φ i).right_inv hz]
    have hsrc : Pt l ∈ (φ i).source := hzl ▸ (φ i).map_target hz
    rw [hzi, omega0_value_chart C σ hSmooth (ηΩ m) (Pt l) i _ hsrc (mem_atlasChartIdx (SP) _),
      hηval, if_neg hml, zero_mul]
  have hord : ∀ (m : ℕ) (hm : m < gS) (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
      z ∈ (φ i).target → ((chainDiv D' Qs (m + 1) ((φ i).symm z) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt ((ηΩ ⟨m, hm⟩).val i) z := by
    intro m hm i z hz
    have han : AnalyticAt ℂ ((ηΩ ⟨m, hm⟩).val i) z := (ηΩ ⟨m, hm⟩).property.1 i z hz rfl
    obtain ⟨h1, h2, -, -, -⟩ := chainDiv_apply_cases hcp (k := m + 1) (by omega) ((φ i).symm z)
    have h1' : chainDiv D' Qs (m + 1) ((φ i).symm z) ≤ 1 := h1
    by_cases hE : chainDiv D' Qs (m + 1) ((φ i).symm z) = 1
    · obtain ⟨l, hl, hly⟩ := h2 hE
      rw [hE]
      have hlg : l < gS := (Finset.mem_Ico.1 hl).2
      refine one_le_order_of_zero han (hvan ⟨m, hm⟩ ⟨l, hlg⟩ ?_ i z hz ?_)
      · intro h; have := congrArg Fin.val h; simp at this; have := (Finset.mem_Ico.1 hl).1; omega
      · rw [← hly]; simp [Qs, hlg]
    · have : chainDiv D' Qs (m + 1) ((φ i).symm z) ≤ 0 := by omega
      exact le_trans (by exact_mod_cast this) han.meromorphicOrderAt_nonneg
  let ωC : ∀ m : ℕ, (dG).Ω (chainDiv D' Qs (m + 1)) := fun m =>
    if hm : m < gS then xSigmaOmegaRestrict (chainDiv D' Qs (m + 1)) 0 (ηΩ ⟨m, hm⟩) (hord m hm)
    else 0
  -- the bad set
  set T0 : Finset (ComplexRationalPoint C σ) := (Finset.range gS).image Qs ∪ {Q}
  have hsupp : ∀ k ≤ gS, (chainDiv D' Qs k).support ⊆ T0 := by
    intro k hk y hy
    by_contra hT
    apply Finsupp.mem_support_iff.1 hy
    simp only [T0, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton,
      not_or, not_exists, not_and] at hT
    exact (chainDiv_apply_cases hcp hk y).2.2.2.2
      (fun m hm h => hT.1 m (Finset.mem_Ico.1 hm).2 h) hT.2
  have hsupp0 : (0 : ComplexFibreAnalyticDivisor C σ).support = ∅ := Finsupp.support_zero
  have hωC : ∀ (m : ℕ) (hm : m < gS) (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
      z ∈ (φ i).target → (φ i).symm z ∉ T0 → (ωC m).val i z = (ηΩ ⟨m, hm⟩).val i z := by
    intro m hm i z hz hT
    simp only [ωC, dif_pos hm]
    refine xSigmaOmegaRestrict_eq _ _ _ _ hz ?_
    rw [hsupp0, Finset.union_empty]
    exact fun h => hT (hsupp (m + 1) hm h)
  -- the chain family
  have hidx : ∀ (a a' : ℕ) (ha : a < gS) (ha' : a' < gS), a = a' →
      ∀ (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
      (ηΩ ⟨a, ha⟩).val i z = (ηΩ ⟨a', ha'⟩).val i z := by
    intro a a' ha ha' h i z; subst h; rfl
  have hfam : ∀ k (hk : k ≤ gS) (jj : Fin k) (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
      z ∈ (φ i).target → (φ i).symm z ∉ T0 →
      (chainFamily (dG) D' Qs ωC k jj).val i z = (ηΩ ⟨k - 1 - jj, by have := jj.isLt; omega⟩).val i z := by
    intro k
    induction k with
    | zero => intro _ jj; exact jj.elim0
    | succ k ih =>
      intro hk jj i z hz hT
      refine Fin.cases ?_ (fun jj' => ?_) jj
      · rw [show chainFamily (dG) D' Qs ωC (k + 1) = Fin.cons (ωC k)
            ((dG).incΩ (chainDiv D' Qs k) (Qs k) ∘ chainFamily (dG) D' Qs ωC k) from rfl,
          Fin.cons_zero, hωC k (by omega) i z hz hT]
        exact hidx _ _ _ _ (by simp) i z
      · rw [show chainFamily (dG) D' Qs ωC (k + 1) = Fin.cons (ωC k)
            ((dG).incΩ (chainDiv D' Qs k) (Qs k) ∘ chainFamily (dG) D' Qs ωC k) from rfl,
          Fin.cons_succ, Function.comp_apply]
        change (xSigmaIncΩ (chainDiv D' Qs k) (Qs k) (chainFamily (dG) D' Qs ωC k jj')).val i z = _
        rw [xSigma_incΩ_val _ hz (fun h => hT (hsupp k (by omega) h))
          (fun h => hT (hsupp (k + 1) hk h)), ih (by omega) jj' i z hz hT]
        exact hidx _ _ _ _ (by simp only [Fin.val_succ]; omega) i z
  -- `F_g = incΩ_{0,Q} ∘ η ∘ rev` (transported)
  have hFg : chainFamily (dG) D' Qs ωC gS =
      ((dG).eqΩ hEg.symm) ∘ ((dG).incΩ 0 Q ∘ (ηΩ ∘ Fin.rev)) := by
    funext jj
    apply complexFibreRROmega_ext T0
    intro i z hz hT
    rw [hfam gS le_rfl jj i z hz hT]
    change _ = (xSigmaIncΩ (hSmooth := hSmooth) (0 : ComplexFibreAnalyticDivisor C σ) Q
      (ηΩ (Fin.rev jj))).val i z
    have hT' : (φ i).symm z ∉ (subPt (0 : ComplexFibreAnalyticDivisor C σ) Q).support := by
      intro h
      apply hT
      apply hsupp gS le_rfl
      rw [hEg]; exact h
    rw [xSigma_incΩ_val _ hz (by rw [hsupp0]; exact Finset.notMem_empty _) hT']
    exact hidx _ (Fin.rev jj).val _ (Fin.rev jj).isLt (by rw [Fin.val_rev]; omega) i z
  have hvol : volAbs (chainFamily (dG) D' Qs ωC gS) = volAbs ((dG).incΩ 0 Q ∘ ηΩ) := by
    rw [hFg, (dG).volAbs_eqΩ]
    exact volAbs_comp_perm ((dG).incΩ 0 Q ∘ ηΩ) Fin.revPerm
  -- the bottom step `(0, Q)`
  have hconst : xSigmaLead (hSmooth := hSmooth) 0 Q (complexFibreAnalyticConst C σ hSmooth 1) = 1 := by
    rw [xSigmaLead_eq_germ]
    apply germCoeff_eq_of_eventually_const
    filter_upwards [nhdsWithin_le_nhds ((φ _).open_target.mem_nhds
      (xSigma_centre_mem (hSmooth := hSmooth) Q))] with w hw
    change (w - _) ^ (-(-(0 : ComplexFibreAnalyticDivisor C σ) Q)) *
      (if w ∈ (φ _).target then (1 : ℂ) else 0) = 1
    rw [if_pos hw]; simp
  have hl0 : (dG).lead 0 Q ≠ 0 := by
    intro h
    have h1 : (dG).lead 0 Q (complexFibreAnalyticConst C σ hSmooth 1) = 0 := by rw [h]; rfl
    change xSigmaLead (hSmooth := hSmooth) 0 Q _ = 0 at h1
    rw [hconst] at h1
    exact one_ne_zero h1
  have hLQ : finrank ℂ ((dG).L (subPt 0 Q)) = 0 := by
    have h := (dG).finrank_L_step 0 Q
    rw [if_neg hl0] at h
    have h1 : finrank ℂ ((dG).L 0) = 1 := complexFibreAnalyticL_zero_finrank C σ hSmooth
    omega
  have hκ0 : (dG).κ 0 Q = 1 := by
    change xSigmaFibreWeight (hSmooth := hSmooth) (GA) 0 Q = 1
    unfold xSigmaFibreWeight; simp
  have hbot := (hν.iso 0 Q).1 hl0 0 gS Fin.elim0 (complexFibreAnalyticConst C σ hSmooth 1) ηΩ
  have hc1 : (Fin.cons (complexFibreAnalyticConst C σ hSmooth 1) ((dG).incL 0 Q ∘ Fin.elim0) :
      Fin 1 → (dG).L 0) = fun _ => complexFibreAnalyticConst C σ hSmooth 1 := by
    funext k; rw [Fin.fin_one_eq_zero k]; rfl
  have hlead1 : (dG).lead 0 Q (complexFibreAnalyticConst C σ hSmooth 1) = 1 := hconst
  rw [hc1, volAbs_zero hLQ, hκ0, hlead1, norm_one, mul_one, mul_one, mul_one] at hbot
  -- the volume of `η`
  have hgfin : gS = finrank ℂ Ω₀ := (holToΩ0 C σ hSmooth P).finrank_eq
  have hvη : volAbs ηΩ = volAbs (holToΩ0 C σ hSmooth P ∘ b) * ‖M.det‖⁻¹ := by
    have hB : ⇑(b.map (holToΩ0 C σ hSmooth P)) = holToΩ0 C σ hSmooth P ∘ b := by
      funext a; simp
    rw [volAbs_basis' hgfin (b.map (holToΩ0 C σ hSmooth P)) ηΩ, hB]
    congr 1
    rw [Basis.det_map]
    have h1 : (holToΩ0 C σ hSmooth P).symm ∘ ηΩ = ηH := by funext m; simp [ηΩ]
    rw [h1, Basis.det_apply]
    have htm : b.toMatrix ηH = Matrix.transpose (M⁻¹) := by
      ext a m
      rw [Basis.toMatrix_apply]
      simp only [ηH, Basis.repr_sum_self, Matrix.transpose_apply]
    rw [htm, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
  have hX : ν (subPt 0 Q) * volAbs ((dG).incΩ 0 Q ∘ ηΩ) = ‖M.det‖⁻¹ := by
    rw [← hbot, hvη, ← mul_assoc, hnorm, one_mul]
  -- residue values along the chain
  have hEm1 : ∀ m < gS, chainDiv D' Qs m (Qs m) = 1 := fun m hm =>
    (chainDiv_apply_cases hcp (k := m) hm.le (Qs m)).2.2.2.1 m
      (Finset.mem_Ico.2 ⟨le_rfl, hm⟩) rfl
  have hQsm : ∀ m (hm : m < gS), Qs m = Pt ⟨m, hm⟩ := fun m hm => by simp [Qs, hm]
  set τ : ℕ → ℂ := fun m => deriv ((φ (complexFibreRRChartAt (hSmooth := hSmooth) (Qs m))).symm.trans
    (φ (atlasChartIdx (SP) (Qs m)).val)) (φ (complexFibreRRChartAt (hSmooth := hSmooth) (Qs m)) (Qs m))
  have hτ : ∀ m, τ m ≠ 0 := by
    intro m
    have hi := complexFibreRRChartAt_mem (hSmooth := hSmooth) (Qs m)
    have hj : Qs m ∈ (φ (atlasChartIdx (SP) (Qs m)).val).source := mem_atlasChartIdx (SP) _
    refine complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O _ _ ⟨(φ _).map_source hi, ?_⟩
    show (φ (complexFibreRRChartAt (hSmooth := hSmooth) (Qs m))).symm
      ((φ (complexFibreRRChartAt (hSmooth := hSmooth) (Qs m))) (Qs m)) ∈
        (φ (atlasChartIdx (SP) (Qs m)).val).source
    rw [(φ _).left_inv hi]; exact hj
  have hresv : ∀ m (hm : m < gS), (dG).res (chainDiv D' Qs m) (Qs m) (ωC m) = τ m := by
    intro m hm
    change xSigmaRes (chainDiv D' Qs m) (Qs m) (ωC m) = _
    rw [xSigmaRes_eq_value C σ hSmooth (by rw [subPt_apply_self, hEm1 m hm]; ring) (ωC m)
      (ηΩ ⟨m, hm⟩) ?_]
    · rw [omega0_value_chart C σ hSmooth _ (Qs m) _ _
        (complexFibreRRChartAt_mem (hSmooth := hSmooth) _) (mem_atlasChartIdx (SP) _)]
      have h1 := hηval ⟨m, hm⟩ ⟨m, hm⟩
      rw [if_pos rfl, ← hQsm m hm] at h1
      rw [h1, one_mul]
    · filter_upwards [complexFibreRR_eventually_ne_not_mem (S := T0)
        (xSigma_centre_mem (hSmooth := hSmooth) (Qs m))] with w hw
      exact hωC m hm _ w hw.1 hw.2
  have hresne : ∀ m (hm : m < gS), (dG).res (chainDiv D' Qs m) (Qs m) ≠ 0 := by
    intro m hm h
    apply hτ m
    rw [← hresv m hm, h]; rfl
  -- dimensions
  have hLall : ∀ n m, m + n = gS → finrank ℂ ((dG).L (chainDiv D' Qs m)) = 0 := by
    intro n
    induction n with
    | zero => intro m hm; simp only [add_zero] at hm; subst hm; rw [hEg]; exact hLQ
    | succ n ih =>
      intro m hm
      have hl : (dG).lead (chainDiv D' Qs m) (Qs m) = 0 := by
        rcases (dG).jump (chainDiv D' Qs m) (Qs m) with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (hresne m (by omega))
        · exact h
      rw [← ih (m + 1) (by omega)]
      exact (LinearEquiv.ofBijective _ ((dG).incL_bijective_of_omegaJump hl)).finrank_eq.symm
  have hΩQ : finrank ℂ ((dG).Ω (subPt 0 Q)) = gS := by
    have hr : (dG).res 0 Q = 0 := (dG).res_eq_zero_of_lead hl0
    rw [← (LinearEquiv.ofBijective _ ((dG).incΩ_bijective_of_lJump hr)).finrank_eq]
    exact hgfin.symm
  have hΩall : ∀ k ≤ gS, finrank ℂ ((dG).Ω (chainDiv D' Qs k)) = finrank ℂ ((dG).Ω D') + k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [show chainDiv D' Qs (k + 1) = subPt (chainDiv D' Qs k) (Qs k) from rfl,
        finrank_Ω_step _ _ _ (hresne k (by omega)), ih (by omega)]
      ring
  have hΩD : finrank ℂ ((dG).Ω D') = 0 := by
    have := hΩall gS le_rfl
    rw [hEg, hΩQ] at this
    omega
  -- fibre weights
  have hne : ∀ R y, y ≠ R → GA y R ≠ 0 := fun R y hy =>
    (xSigmaGreen_pos' C σ hSmooth P A hConnected y R (Ne.symm hy)).ne'
  have hκv : ∀ m (hm : m < gS), (dG).κ (chainDiv D' Qs m) (Qs m) =
      xSigmaResNorm (hSmooth := hSmooth) (GA) (Qs m) ^ (-1 : ℤ) *
        ((∏ l ∈ Finset.Ico (m + 1) gS, GA (Qs l) (Qs m)) * (GA Q (Qs m))⁻¹) := by
    intro m hm
    change xSigmaFibreWeight (hSmooth := hSmooth) (GA) _ _ = _
    rw [xSigmaFibreWeight_eq_of_subset (GA) (hsupp m hm.le) (Qs m), hEm1 m hm]
    congr 1
    change wProd (GA) T0 (Qs m) (chainDiv D' Qs m) = _
    rw [chainDiv_eq_Ico Qs Q hm.le, wProd_sub (hne _), wProd_sum (hne _), wProd_single,
      Finset.prod_eq_prod_Ico_succ_bot hm, wProd_single]
    have h1 : Qs m ∉ T0.erase (Qs m) := Finset.notMem_erase _ _
    have h2 : Q ∈ T0.erase (Qs m) :=
      Finset.mem_erase.2 ⟨fun h => hcp.ne m hm h.symm, by simp [T0]⟩
    rw [if_neg h1, if_pos h2, one_mul, div_eq_mul_inv]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [wProd_single]
    refine if_pos (Finset.mem_erase.2 ⟨fun h => ?_, ?_⟩)
    · have := hcp.inj l (Finset.mem_Ico.1 hl).2 m hm h
      have := (Finset.mem_Ico.1 hl).1
      omega
    · simp only [T0, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inl ⟨l, (Finset.mem_Ico.1 hl).2, rfl⟩
  -- the chain
  have hch := hν.chain D' Qs ωC hΩD gS (fun m hm => hLall (gS - m) m (by omega))
    (fun m hm => hresne m hm)
  have hp1 : ∏ m ∈ Finset.range gS, (dG).κ (chainDiv D' Qs m) (Qs m) =
      ∏ m ∈ Finset.range gS, (xSigmaResNorm (hSmooth := hSmooth) (GA) (Qs m) ^ (-1 : ℤ) *
        ((∏ l ∈ Finset.Ico (m + 1) gS, GA (Qs l) (Qs m)) * (GA Q (Qs m))⁻¹)) :=
    Finset.prod_congr rfl fun m hm => hκv m (Finset.mem_range.1 hm)
  have hp2 : ∏ m ∈ Finset.range gS, ‖(dG).res (chainDiv D' Qs m) (Qs m) (ωC m)‖ =
      ∏ m ∈ Finset.range gS, ‖τ m‖ :=
    Finset.prod_congr rfl fun m hm => congrArg norm (hresv m (Finset.mem_range.1 hm))
  rw [hvol, show ν (chainDiv D' Qs gS) = ν (subPt 0 Q) by rw [hEg], hX, hp1, hp2] at hch
  -- the final algebra
  rw [Finset.prod_range, Finset.prod_range] at hch
  have hA : ∀ j : Fin gS, ∏ l ∈ Finset.Ico (j.val + 1) gS, GA (Qs l) (Qs j) =
      ∏ l ∈ Finset.Ioi j, GA (Pt j) (Pt l) := by
    intro j
    have hI : Finset.Ico (j.val + 1) gS = (Finset.Ioi j).map Fin.valEmbedding := by
      rw [Fin.map_valEmbedding_Ioi]; ext x; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    rw [hI, Finset.prod_map]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [Fin.valEmbedding_apply, hQs]
    exact xSigmaGreen_symm C σ hSmooth P A hConnected _ _
  simp only [hA, zpow_neg_one] at hch
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_inv_distrib] at hch
  have hrp : ∀ l : Fin gS, resNorm (S := SP) (GA) (Pt l) =
      ‖τ l‖ * xSigmaResNorm (hSmooth := hSmooth) (GA) (Pt l) := by
    intro l
    have h := resNorm_eq_deriv_mul C σ hSmooth P A hConnected (Pt l)
    rw [← hQs l] at h ⊢
    exact h
  have hGQ : ∀ l : Fin gS, GA Q (Pt l) = GA (Pt l) Q := fun l =>
    xSigmaGreen_symm C σ hSmooth P A hConnected _ _
  have hdn : detNormG b (GA) Pt = ‖M.det‖ * ((∏ l : Fin gS, ‖τ l‖) *
      ∏ l, xSigmaResNorm (hSmooth := hSmooth) (GA) (Pt l)) := by
    unfold detNormG
    rw [show (Matrix.of fun a l => evalForm (S := SP) (Pt l) (b a)) = M from rfl,
      Finset.prod_congr rfl (fun l _ => hrp l), Finset.prod_mul_distrib]
  have hpp : pairProd (GA) Pt = ∏ j, ∏ l ∈ Finset.Ioi j, GA (Pt j) (Pt l) := rfl
  rw [hD, hdn, hpp]
  have hd0 : 0 < ‖M.det‖ := norm_pos_iff.2 hdet
  have hrc : 0 < ∏ l, xSigmaResNorm (hSmooth := hSmooth) (GA) (Pt l) :=
    Finset.prod_pos fun l _ => xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected _
  have ht : 0 < ∏ l : Fin gS, ‖τ l‖ := Finset.prod_pos fun l _ => norm_pos_iff.2 (hτ l)
  have hpp0 : 0 < ∏ j, ∏ l ∈ Finset.Ioi j, GA (Pt j) (Pt l) :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun l hl =>
      xSigmaGreen_pos' C σ hSmooth P A hConnected _ _ fun h =>
        (ne_of_gt (Finset.mem_Ioi.1 hl)) (hinj h)
  have hgq : 0 < ∏ j, GA (Pt j) Q := Finset.prod_pos fun j _ =>
    xSigmaGreen_pos' C σ hSmooth P A hConnected _ _ (hQ j)
  have hν' : ν D' = ‖M.det‖⁻¹ * ((∏ l, xSigmaResNorm (hSmooth := hSmooth) (GA) (Pt l))⁻¹ *
      (∏ j, ∏ l ∈ Finset.Ioi j, GA (Pt j) (Pt l)) * (∏ j, GA (Pt j) Q)⁻¹) /
        ∏ l : Fin gS, ‖τ l‖ := by
    rw [eq_div_iff ht.ne']
    simp only [hQs] at hch
    rw [Finset.prod_congr rfl (fun l _ => hGQ l)] at hch
    linear_combination (-1 : ℝ) * hch
  rw [hν']
  field_simp

end ChainNorm

theorem volAbs_pos_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} (hm : m = finrank ℂ V) (B : Module.Basis (Fin m) ℂ V) : 0 < volAbs ⇑B := by
  subst hm; exact volAbs_basis_pos B

/-! ### D03 at `μ_Ar`, with D04's `δ` -/

section MuAr

open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected

/-- Faltings' normalization (p.401) of a system: `‖1 ⊗ ω₁ ∧ … ∧ ω_g‖ = 1` on `λ(RΓ(X_σ, O))`,
`(ω_j)` the orthonormal basis `xSigmaFormBasis`. -/
def FaltingsNormalized (ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ) : Prop :=
  ν 0 * volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C₀ σ hSmooth 1) *
    volAbs (holToΩ0 C₀ σ hSmooth P ∘ xSigmaFormBasis C σ hSmooth P) = 1

/-- **A normalized Theorem-1 system exists** (and is unique, `xSigmaArakelov_system_unique`). -/
theorem xSigma_exists_normalized_system :
    ∃ ν, (dAr).IsSystem ν ∧ FaltingsNormalized C σ hSmooth P ν := by
  have hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth 0) = 1 :=
    complexFibreAnalyticL_zero_finrank C₀ σ hSmooth
  have h0 : complexFibreAnalyticConst C₀ σ hSmooth 0 = 0 := by
    classical
    apply Subtype.ext; funext i z
    change (if z ∈ _ then (0 : ℂ) else 0) = 0
    split_ifs <;> rfl
  have hone : complexFibreAnalyticConst C₀ σ hSmooth 1 ≠ 0 := by
    intro h
    rw [← h0] at h
    exact one_ne_zero (complexFibreAnalyticConst_injective C₀ σ hSmooth h)
  have hli : LinearIndependent ℂ (fun _ : Fin 1 => complexFibreAnalyticConst C₀ σ hSmooth 1) :=
    linearIndependent_unique_iff.2 hone
  have hcard : Fintype.card (Fin 1) = finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth 0) := by
    rw [hL]; rfl
  set B1 := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB1 : ⇑B1 = fun _ : Fin 1 => complexFibreAnalyticConst C₀ σ hSmooth 1 :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hv1 : 0 < volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C₀ σ hSmooth 1) := by
    rw [← hB1]; exact volAbs_pos_of_basis hL.symm B1
  have hgfin : genus (S₀) = finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth 0) :=
    (holToΩ0 C₀ σ hSmooth P).finrank_eq
  have hB : ⇑((xSigmaFormBasis C σ hSmooth P).map (holToΩ0 C₀ σ hSmooth P)) =
      holToΩ0 C₀ σ hSmooth P ∘ xSigmaFormBasis C σ hSmooth P := by funext a; simp
  have hv2 : 0 < volAbs (holToΩ0 C₀ σ hSmooth P ∘ xSigmaFormBasis C σ hSmooth P) := by
    rw [← hB]; exact volAbs_pos_of_basis hgfin _
  obtain ⟨ν, hν, hν0⟩ := xSigmaArakelov_exists_system C σ hSmooth P hGI hg hConnected
    (c := (volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C₀ σ hSmooth 1) *
      volAbs (holToΩ0 C₀ σ hSmooth P ∘ xSigmaFormBasis C σ hSmooth P))⁻¹) (by positivity)
  refine ⟨ν, hν, ?_⟩
  unfold FaltingsNormalized
  rw [hν0]
  field_simp

variable [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

/-- **D03 (Faltings p.401–402)**: for `L = O(P₁ + … + P_g − Q)` of degree `g − 1` in general
position, the Theorem-1 norm of `1 ∈ λ(RΓ(X_σ, L)) = ℂ` (normalized system, `G = G_{μ_Ar}`) is
`exp(−δ/8) · ‖θ‖(P₁ + … + P_g − Q)⁻¹`, with `δ` the D04 invariant: "a multiple of the inverse of
the norm of the global section 1 of `O(Θ)`", the multiple being `exp(−δ(X)/8)`. -/
theorem xSigma_D03 {p₀ : ComplexRationalPoint C₀ σ}
    (h : haveI := hConnected; (xSigmaMarkingD C₀ σ hSmooth P hConnected).RiemannClassical p₀)
    (hV : haveI := hConnected; NondegChainMarking.RiemannVanishingMult h)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (Q : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q) :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) =
      Real.exp (-(faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected h hV).delta / 8) *
        (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h Pt Q)⁻¹ := by
  obtain ⟨hθ, hdn, hinj, hQ⟩ := hgen
  have hdet : (evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt).det ≠ 0 := by
    intro h0
    have : detNormXSigma C σ hSmooth P hGI hg hConnected Pt = 0 := by
      unfold detNormXSigma detNormG
      rw [show (Matrix.of fun a l => evalForm (S := S₀) (Pt l)
        (xSigmaFormBasis C σ hSmooth P a)) = evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt
        from rfl, h0, norm_zero, zero_mul]
    linarith
  have hc := xSigma_chain_norm C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg) hConnected hν
    (xSigmaFormBasis C σ hSmooth P) hnorm Pt hinj hdet Q hQ
  have hf := (faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected h hV).formula Pt Q
    ⟨hθ, hdn, hinj, hQ⟩
  have hR : faltingsDeltaRatio C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg) hConnected
      (genus (S₀)) (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q =
      detNormG (xSigmaFormBasis C σ hSmooth P)
        (complexFibreMultiplicativeGreen C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
          hConnected) Pt * (∏ j, complexFibreMultiplicativeGreen C₀ σ hSmooth P
            (arakelovMuAr C σ hSmooth hGI hg) hConnected (Pt j) Q) /
        pairProd (complexFibreMultiplicativeGreen C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
          hConnected) Pt := rfl
  rw [← hR] at hc
  rw [hf, mul_inv, ← mul_assoc, ← Real.exp_neg, ← Real.exp_add]
  have : -(faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected h hV).delta / 8 +
      -(-(faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected h hV).delta / 8) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]
  exact eq_inv_of_mul_eq_one_left hc

/-- **D03, inverted form** (the norm of the dual line `λ(RΓ(L))^{−1}`):
`ν(P₁ + … + P_g − Q)⁻¹ = exp(δ/8) · ‖θ‖(P₁ + … + P_g − Q)`. -/
theorem xSigma_D03_inv {p₀ : ComplexRationalPoint C₀ σ}
    (h : haveI := hConnected; (xSigmaMarkingD C₀ σ hSmooth P hConnected).RiemannClassical p₀)
    (hV : haveI := hConnected; NondegChainMarking.RiemannVanishingMult h)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (Q : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q) :
    (ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1))⁻¹ =
      Real.exp ((faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected h hV).delta / 8) *
        xSigmaThetaNormPic C₀ σ hSmooth P hConnected h Pt Q := by
  rw [xSigma_D03 C σ hSmooth P hGI hg hConnected h hV hν hnorm Pt Q hgen, mul_inv, inv_inv,
    ← Real.exp_neg]
  congr 2
  ring

/-- **T1-i in degree `g − 1`** (Faltings p.396, the case `χ = 0`): for two general divisors
`D = ΣP − Q`, `D' = ΣP' − Q'` of degree `g − 1` with the same class in `Pic_{g−1}` (the same image under
`picToJac`, i.e. `O(D) ≅ O(D')` by Abel's theorem), the Theorem-1 norms on
`λ(RΓ(O(D))) = ℂ = λ(RΓ(O(D')))` agree. (On these lines the induced isomorphism is the identity of `ℂ`
and `χ = 0`, so the scalar normalizing `O(D) ≅ O(D')` to an isometry plays no rôle.) -/
theorem xSigma_T1i_degree {p₀ : ComplexRationalPoint C₀ σ}
    (h : haveI := hConnected; (xSigmaMarkingD C₀ σ hSmooth P hConnected).RiemannClassical p₀)
    (hV : haveI := hConnected; NondegChainMarking.RiemannVanishingMult h)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν)
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hcls : haveI := hConnected; NondegChainMarking.picToJac h Pt Q =
      NondegChainMarking.picToJac h Pt' Q') :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) =
      ν (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) := by
  rw [xSigma_D03 C σ hSmooth P hGI hg hConnected h hV hν hnorm Pt Q hgen,
    xSigma_D03 C σ hSmooth P hGI hg hConnected h hV hν hnorm Pt' Q' hgen']
  have : xSigmaThetaNormPic C₀ σ hSmooth P hConnected h Pt Q =
      xSigmaThetaNormPic C₀ σ hSmooth P hConnected h Pt' Q' := by
    haveI := hConnected
    unfold xSigmaThetaNormPic NondegChainMarking.thetaNormPic
    rw [hcls]
  rw [this]

/-- **D03, the X-invariant multiple**: `ν(ΣP − Q) · ‖θ‖(ΣP − Q) = exp(−δ/8)` at every general
configuration. -/
theorem xSigma_D03_invariant {p₀ : ComplexRationalPoint C₀ σ}
    (h : haveI := hConnected; (xSigmaMarkingD C₀ σ hSmooth P hConnected).RiemannClassical p₀)
    (hV : haveI := hConnected; NondegChainMarking.RiemannVanishingMult h)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (Q : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q) :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) *
        xSigmaThetaNormPic C₀ σ hSmooth P hConnected h Pt Q =
      Real.exp (-(faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected h hV).delta / 8) := by
  rw [xSigma_D03 C σ hSmooth P hGI hg hConnected h hV hν hnorm Pt Q hgen, mul_assoc,
    inv_mul_cancel₀ hgen.1.ne', mul_one]

end MuAr

end ArithCoh.Faltings.Noether
