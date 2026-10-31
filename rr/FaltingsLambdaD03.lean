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

theorem finrank_Ω_step {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
    [Module ℂ AΩ] (d : InsertionData X AL AΩ) (D : X →₀ ℤ) (R : X) (h : d.res D R ≠ 0) :
    finrank ℂ (d.Ω (subPt D R)) = finrank ℂ (d.Ω D) + 1 := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker (d.res D R)
  rw [← d.res_ker, LinearMap.finrank_range_of_inj (d.incΩ_inj D R), finrank_range_functional,
    if_neg h] at hrn
  omega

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
  set g := genus (SP)
  set d := dG
  set Qs : ℕ → ComplexRationalPoint C σ := fun m => if h : m < g then Pt ⟨m, h⟩ else Q
  have hQs : ∀ l : Fin g, Qs l = Pt l := fun l => by simp [Qs, l.isLt]
  have hcp : ChainPoints Qs Q g := by
    refine ⟨fun m hm m' hm' h => ?_, fun m hm h => hQ ⟨m, hm⟩ ?_⟩
    · simp only [Qs, dif_pos hm, dif_pos hm'] at h
      exact congrArg Fin.val (hinj h)
    · simp only [Qs, dif_pos hm] at h; exact h.symm
  set D' := ∑ m ∈ Finset.range g, Finsupp.single (Qs m) 1 - Finsupp.single Q 1
  have hD : ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1 = D' := by
    simp only [D']
    rw [← Fin.sum_univ_eq_sum_range (fun m => Finsupp.single (Qs m) (1 : ℤ))]
    simp only [hQs]
  have hEg : chainDiv D' Qs g = subPt 0 Q := by
    rw [chainDiv_eq_Ico Qs Q le_rfl, Finset.Ico_self, Finset.sum_empty]; simp [subPt]
  -- the dual basis
  set M := evalMatrix b Pt
  set ηH : Fin g → holForms (SP) := fun m => ∑ a, M⁻¹ m a • b a
  have hηH : ∀ m l, evalForm (S := SP) (Pt l) (ηH m) = if m = l then 1 else 0 := by
    intro m l
    have h1 : (M⁻¹ * M) m l = if m = l then 1 else 0 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
    rw [← h1, Matrix.mul_apply]
    simp only [ηH, map_sum, map_smul, smul_eq_mul]
    rfl
  set ηΩ : Fin g → Ω₀ := fun m => holToΩ0 C σ hSmooth P (ηH m)
  have hηval : ∀ m l, (ηΩ m).val (atlasChartIdx (SP) (Pt l)).val
      (φ (atlasChartIdx (SP) (Pt l)).val (Pt l)) = if m = l then 1 else 0 := fun m l => by
    rw [← hηH m l, evalForm_eq_val]
  sorry

end ChainNorm

end ArithCoh.Faltings.Noether
