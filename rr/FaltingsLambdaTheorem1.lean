import FaltingsLambdaD03
import FaltingsNoetherTheorem6Riemann

/-! # Theorem 1 on `X_σ` (Faltings p.395–402) without the classical Riemann inputs; T1-i in general

**D03 and T1-i in degree `g − 1`, unconditionally.** `rr/FaltingsLambdaD03.lean` proves D03
(`ν(ΣP − Q) = exp(−δ/8) · ‖θ‖(ΣP − Q)⁻¹`) and T1-i in degree `g − 1` assuming `RiemannClassical`
and `RiemannVanishingMult`. Both are proved in `RequestProject/Theta/Support/RiemannAssembly.lean`
(`NondegChainMarking.riemannClassical`, `NondegChainMarking.riemannVanishingMult`); with
`xSigmaMarkingD_riemannClassical` and `faltingsDeltaSpecXSigma_riemann`
(rr/FaltingsNoetherTheorem6Riemann.lean) we restate:

* **`xSigma_D03_riemann`**, `xSigma_D03_inv_riemann`, `xSigma_D03_invariant_riemann`,
  **`xSigma_T1i_degree_riemann`**: hypotheses only `hGI`, `0 < g`, connectedness, a base point.

**T1-i for all divisors** (Faltings p.396: "isometries `O(D) ≅ O(D')` induce isometries of `λ`";
proof "by (iii) we reduce to degree `g − 1` in general position").

* `ShiftIso d N` (abstract, any insertion data): an isometry `O(D) ≅ O(D − N)` for all `D` at once,
  i.e. multiplication by a meromorphic `f` with `div f = N` on `L(D) → L(D − N)` and by `f⁻¹` on
  `Ω(D) → Ω(D − N)`, commuting with the insertion sequences, multiplying `lead` by the leading
  coefficient `a P` of `f` and `res` by `(a P)⁻¹`, and isometric on the fibres
  (`|a P| · κ(D − N, P) = κ(D, P)`).
* `ShiftIso.IsIsometryAt`: the induced `λ(D) ≅ λ(D')` is an isometry; `ShiftIso.ratio` its scalar;
  **`ShiftIso.ratio_step`** ((iii) at `(D, P)` and `(D', P)` transport the scalar),
  **`ShiftIso.ratio_eq`** (the scalar is the same for all `D`), **`ShiftIso.isIsometryAt_of`** (an
  isometry at one divisor gives isometries at all divisors), `isIsometryAt_of_finrank_zero`.
* `xSigma_general_finrank`: `L(ΣP − Q) = Ω(ΣP − Q) = 0` for `P_j` distinct, `det ω_a(P_l) ≠ 0`,
  `Q ∉ {P_j}` (the chain of `xSigma_chain_norm`).
* **`xSigma_T1i`**: on `X_σ` at `G_{μ_Ar}`, for every Theorem-1 system `ν` and every isometric
  shift `e : ShiftIso dAr N` such that `N = (ΣP − Q) − (ΣP' − Q')` for two general divisors of degree
  `g − 1` with equal `picToJac` classes (`D ~ D'` read on `Pic_{g−1} ≅ Jac`), `e` induces isometries
  `λ(RΓ(O(D))) ≅ λ(RΓ(O(D − N)))` for **every** `D`.

Not done here: constructing `ShiftIso` from a meromorphic `f` on `X_σ` (multiplication maps on
MDol's normalized `L(D)`, `Ω(D)`, and `log |f| = Σ ord_y f · log G(y, ·) + const`), and Abel's theorem
(`div f = N` ⇒ equal `picToJac`), which would make the class hypothesis automatic.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData
open scoped Topology

namespace ArithCoh.Theta.LambdaLine

section VolFactor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- `|det e|` of a linear isomorphism, in the fixed bases `finBasis`. -/
def volFactor (e : V ≃ₗ[ℂ] W) : ℝ := volAbs (e ∘ ⇑(finBasis ℂ V))

theorem volAbs_equiv_comp (e : V ≃ₗ[ℂ] W) {n : ℕ} (v : Fin n → V) :
    volAbs (e ∘ v) = volFactor e * volAbs v := by
  obtain ⟨c, -, h⟩ := volAbs_map e
  have h1 := h _ (⇑(finBasis ℂ V))
  rw [volAbs_finBasis, mul_one] at h1
  rw [h, volFactor, h1]

theorem volFactor_pos (e : V ≃ₗ[ℂ] W) : 0 < volFactor e := by
  obtain ⟨c, hc, h⟩ := volAbs_map e
  have h1 := h _ (⇑(finBasis ℂ V))
  rw [volAbs_finBasis, mul_one] at h1
  rw [volFactor, h1]; exact hc

end VolFactor

theorem sub_subPt {X : Type*} {D D' N : X →₀ ℤ} (P : X) (h : D - D' = N) :
    subPt D P - subPt D' P = N := by
  rw [← h]; simp only [subPt]; abel

/-- **An isometry `O(D) ≅ O(D − N)` for all `D` at once**, in the language of insertion data: the
isomorphisms `L(D) ≅ L(D')`, `Ω(D) ≅ Ω(D')` (`D − D' = N`) induced by multiplication by a
meromorphic `f` with `div f = N` on `L` and by `f⁻¹` on `Ω`, commuting with the inclusions of the
insertion sequences; at `P` the leading coefficient of `f` is `a P` (so `lead` is multiplied by
`a P` and `res` by `(a P)⁻¹`), and `f` is an isometry `O(D) ≅ O(D')` (`|a P| · κ(D', P) = κ(D, P)`:
the fibre isomorphism `O(D)[P] ≅ O(D')[P]` is isometric). -/
structure ShiftIso {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
    [Module ℂ AΩ] (d : InsertionData X AL AΩ) (N : X →₀ ℤ) where
  mL : ∀ D D' : X →₀ ℤ, D - D' = N → d.L D ≃ₗ[ℂ] d.L D'
  mΩ : ∀ D D' : X →₀ ℤ, D - D' = N → d.Ω D ≃ₗ[ℂ] d.Ω D'
  a : X → ℂ
  incL_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (x : d.L (subPt D P)),
    d.incL D' P (mL _ _ (sub_subPt P h) x) = mL D D' h (d.incL D P x)
  incΩ_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (x : d.Ω D),
    d.incΩ D' P (mΩ D D' h x) = mΩ _ _ (sub_subPt P h) (d.incΩ D P x)
  lead_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (x : d.L D),
    d.lead D' P (mL D D' h x) = a P * d.lead D P x
  res_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (ω : d.Ω (subPt D P)),
    a P * d.res D' P (mΩ _ _ (sub_subPt P h) ω) = d.res D P ω
  κ_comm : ∀ (D D' : X →₀ ℤ) (P : X), D - D' = N → ‖a P‖ * d.κ D' P = d.κ D P

namespace ShiftIso

variable {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData X AL AΩ} {N : X →₀ ℤ} (e : ShiftIso d N)

/-- The isomorphism `λ(D) ≅ λ(D')` induced by `e` is an isometry for the metrics `ν D`, `ν D'`:
`‖∧ mL v ⊗ ∧ mΩ w‖_{D'} = ‖∧ v ⊗ ∧ w‖_D`. -/
def IsIsometryAt (ν : (X →₀ ℤ) → ℝ) (D D' : X →₀ ℤ) (h : D - D' = N) : Prop :=
  ∀ (n m : ℕ) (v : Fin n → d.L D) (w : Fin m → d.Ω D),
    ν D' * volAbs (e.mL D D' h ∘ v) * volAbs (e.mΩ D D' h ∘ w) = ν D * volAbs v * volAbs w

/-- The scalar by which the induced map `λ(D) ≅ λ(D')` multiplies norms. -/
def ratio (ν : (X →₀ ℤ) → ℝ) (D D' : X →₀ ℤ) (h : D - D' = N) : ℝ :=
  ν D' * volFactor (e.mL D D' h) * volFactor (e.mΩ D D' h) / ν D

theorem isIsometryAt_iff {ν : (X →₀ ℤ) → ℝ} (hν : ∀ D, 0 < ν D) (D D' : X →₀ ℤ)
    (h : D - D' = N) : e.IsIsometryAt ν D D' h ↔ e.ratio ν D D' h = 1 := by
  unfold IsIsometryAt ratio
  rw [div_eq_one_iff_eq (hν D).ne']
  constructor
  · intro H
    have h1 := H _ _ (⇑(finBasis ℂ (d.L D))) (⇑(finBasis ℂ (d.Ω D)))
    rw [volAbs_finBasis, volAbs_finBasis, mul_one, mul_one] at h1
    exact h1
  · intro H n m v w
    rw [volAbs_equiv_comp, volAbs_equiv_comp, ← H]
    ring

theorem ratio_congr (ν : (X →₀ ℤ) → ℝ) (D : X →₀ ℤ) {D₁ D₂ : X →₀ ℤ} (h₁ : D - D₁ = N)
    (h₂ : D - D₂ = N) : e.ratio ν D D₁ h₁ = e.ratio ν D D₂ h₂ := by
  obtain rfl : D₁ = D₂ := by rw [← sub_sub_cancel D D₁, h₁, ← h₂, sub_sub_cancel]
  rfl

theorem a_ne (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) : e.a P ≠ 0 := by
  intro h0
  have := e.κ_comm D D' P h
  rw [h0, norm_zero, zero_mul] at this
  exact (d.κ_pos D P).ne this

/-- **(iii) transports the defect of `e`**: the scalar of `λ(D) ≅ λ(D')` equals that of
`λ(D − P) ≅ λ(D' − P)`, for every point `P`. -/
theorem ratio_step {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (D D' : X →₀ ℤ) (P : X)
    (h : D - D' = N) :
    e.ratio ν D D' h = e.ratio ν (subPt D P) (subPt D' P) (sub_subPt P h) := by
  classical
  have ha := e.a_ne D D' P h
  have hκ := e.κ_comm D D' P h
  set h' := sub_subPt P h
  set fbL := ⇑(finBasis ℂ (d.L (subPt D P)))
  set fbΩ := ⇑(finBasis ℂ (d.Ω D))
  have hfbL : volAbs fbL = 1 := volAbs_finBasis
  have hfbΩ : volAbs fbΩ = 1 := volAbs_finBasis
  have hpos := hν.pos
  unfold ratio
  rw [div_eq_div_iff (hpos D).ne' (hpos _).ne']
  rcases d.jump D P with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · -- `L`-jump at `D`, hence at `D'`
    obtain ⟨f₀, hf₀⟩ := exists_eq_one hl
    have hl' : d.lead D' P ≠ 0 := by
      intro h0
      have := e.lead_comm D D' P h f₀
      rw [h0, hf₀, mul_one] at this
      exact ha (by simpa using this.symm)
    have h1 := (hν.iso D P).1 hl _ _ fbL f₀ fbΩ
    have h2 := (hν.iso D' P).1 hl' _ _ (e.mL _ _ h' ∘ fbL) (e.mL D D' h f₀)
      (e.mΩ D D' h ∘ fbΩ)
    have hc1 : (Fin.cons (e.mL D D' h f₀) (d.incL D' P ∘ (e.mL _ _ h' ∘ fbL)) :
        Fin (_ + 1) → d.L D') = e.mL D D' h ∘ Fin.cons f₀ (d.incL D P ∘ fbL) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · rfl
      · simp only [Fin.cons_succ, Function.comp_apply]
        exact e.incL_comm D D' P h _
    have hc2 : d.incΩ D' P ∘ (e.mΩ D D' h ∘ fbΩ) = e.mΩ _ _ h' ∘ (d.incΩ D P ∘ fbΩ) := by
      funext k
      exact e.incΩ_comm D D' P h _
    rw [hc1, hc2, volAbs_equiv_comp, volAbs_equiv_comp, volAbs_equiv_comp, volAbs_equiv_comp,
      e.lead_comm, hf₀, mul_one, hfbL] at h2
    rw [hfbL, hfbΩ, hf₀] at h1
    set A := volAbs (Fin.cons f₀ (d.incL D P ∘ fbL) : Fin (_ + 1) → d.L D)
    set B := volAbs (d.incΩ D P ∘ fbΩ)
    have hB : 0 < B := by
      have := volAbs_equiv_comp (LinearEquiv.ofBijective _ (d.incΩ_bijective_of_lJump hr)) fbΩ
      rw [hfbΩ, mul_one] at this
      change volAbs (d.incΩ D P ∘ fbΩ) = _ at this
      rw [show B = volAbs (d.incΩ D P ∘ fbΩ) from rfl, this]
      exact volFactor_pos _
    have hA : A ≠ 0 := by
      intro hA0
      rw [hA0, norm_one] at h1
      have : 0 < ν (subPt D P) * 1 * B * d.κ D P * 1 :=
        by have := d.κ_pos D P; have := hpos (subPt D P); positivity
      linarith
    rw [norm_one] at h1
    have h2' : ν D' * (volFactor (e.mL D D' h) * A) * (volFactor (e.mΩ D D' h) * 1) =
        ν (subPt D' P) * (volFactor (e.mL _ _ h') * 1) * (volFactor (e.mΩ _ _ h') * B) * d.κ D P := by
      rw [hfbΩ] at h2
      rw [← hκ]; linear_combination h2
    apply mul_right_cancel₀ hA
    linear_combination (ν (subPt D P)) * h2' - (ν (subPt D' P) * volFactor (e.mL _ _ h') * volFactor (e.mΩ _ _ h')) * h1
  · -- `Ω`-jump at `D`, hence at `D'`
    obtain ⟨ω₀, hω₀⟩ := exists_eq_one hr
    have hr' : d.res D' P ≠ 0 := by
      intro h0
      have := e.res_comm D D' P h ω₀
      rw [h0, hω₀] at this
      simp at this
    have hres : ‖e.a P‖ * ‖d.res D' P (e.mΩ _ _ h' ω₀)‖ = 1 := by
      rw [← norm_mul, e.res_comm D D' P h, hω₀, norm_one]
    have h1 := (hν.iso D P).2 hr _ _ fbL fbΩ ω₀
    have h2 := (hν.iso D' P).2 hr' _ _ (e.mL _ _ h' ∘ fbL) (e.mΩ D D' h ∘ fbΩ)
      (e.mΩ _ _ h' ω₀)
    have hc1 : (Fin.cons (e.mΩ _ _ h' ω₀) (d.incΩ D' P ∘ (e.mΩ D D' h ∘ fbΩ)) :
        Fin (_ + 1) → d.Ω (subPt D' P)) = e.mΩ _ _ h' ∘ Fin.cons ω₀ (d.incΩ D P ∘ fbΩ) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · rfl
      · simp only [Fin.cons_succ, Function.comp_apply]
        exact e.incΩ_comm D D' P h _
    have hc2 : d.incL D' P ∘ (e.mL _ _ h' ∘ fbL) = e.mL D D' h ∘ (d.incL D P ∘ fbL) := by
      funext k
      exact e.incL_comm D D' P h _
    rw [hc1, hc2, volAbs_equiv_comp, volAbs_equiv_comp, volAbs_equiv_comp, volAbs_equiv_comp,
      hfbL, hfbΩ] at h2
    rw [hfbL, hfbΩ, hω₀, norm_one] at h1
    set A := volAbs (d.incL D P ∘ fbL)
    set B := volAbs (Fin.cons ω₀ (d.incΩ D P ∘ fbΩ) : Fin (_ + 1) → d.Ω (subPt D P))
    have hA : 0 < A := by
      have := volAbs_equiv_comp
        (LinearEquiv.ofBijective _ (d.incL_bijective_of_omegaJump hl)) fbL
      rw [hfbL, mul_one] at this
      change volAbs (d.incL D P ∘ fbL) = _ at this
      rw [show A = volAbs (d.incL D P ∘ fbL) from rfl, this]
      exact volFactor_pos _
    have h2' : ν (subPt D' P) * (volFactor (e.mL _ _ h') * 1) * (volFactor (e.mΩ _ _ h') * B) * d.κ D P =
        ν D' * (volFactor (e.mL D D' h) * A) * (volFactor (e.mΩ D D' h) * 1) := by
      rw [← hκ]
      calc _ = ‖e.a P‖ * (ν (subPt D' P) * (volFactor (e.mL _ _ h') * 1) * (volFactor (e.mΩ _ _ h') * B) * d.κ D' P) := by ring
        _ = _ := by
          rw [h2]
          linear_combination (ν D' * (volFactor (e.mL D D' h) * A) * (volFactor (e.mΩ D D' h) * 1)) * hres
    apply mul_right_cancel₀ hA.ne'
    linear_combination (-(ν (subPt D P))) * h2' + (ν (subPt D' P) * volFactor (e.mL _ _ h') * volFactor (e.mΩ _ _ h')) * h1

/-- **T1-i reduces to one divisor** (Faltings p.396: "by (iii) we may reduce to …"): the defect
of `e` is the same for all pairs `(D, D − N)`. -/
theorem ratio_eq {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (D D' : X →₀ ℤ) (h : D - D' = N)
    (D₀ D₀' : X →₀ ℤ) (h₀ : D₀ - D₀' = N) : e.ratio ν D D' h = e.ratio ν D₀ D₀' h₀ := by
  have hr : ∀ E P, e.ratio ν E (E - N) (sub_sub_cancel E N) =
      e.ratio ν (subPt E P) (subPt E P - N) (sub_sub_cancel _ N) := by
    intro E P
    rw [e.ratio_step hν E (E - N) P (sub_sub_cancel E N)]
    exact e.ratio_congr ν _ _ _
  rw [e.ratio_congr ν D h (sub_sub_cancel D N), e.ratio_congr ν D₀ h₀ (sub_sub_cancel D₀ N),
    InsertionData.const_of_subPt hr D, InsertionData.const_of_subPt hr D₀]

/-- **T1-i from one divisor**: if `e` induces an isometry `λ(D₀) ≅ λ(D₀ − N)` for one `D₀`, it
induces isometries `λ(D) ≅ λ(D − N)` for every `D`. -/
theorem isIsometryAt_of {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) {D₀ D₀' : X →₀ ℤ}
    {h₀ : D₀ - D₀' = N} (H : e.IsIsometryAt ν D₀ D₀' h₀) (D D' : X →₀ ℤ) (h : D - D' = N) :
    e.IsIsometryAt ν D D' h := by
  rw [e.isIsometryAt_iff hν.pos] at H ⊢
  rw [e.ratio_eq hν D D' h D₀ D₀' h₀, H]

/-- At a divisor with `L(D) = Ω(D) = 0` (so `λ(D) = ℂ = λ(D')` and the induced map is the identity
of `ℂ`), `e` is an isometry iff `ν D' = ν D`. -/
theorem isIsometryAt_of_finrank_zero {ν : (X →₀ ℤ) → ℝ} (D D' : X →₀ ℤ) (h : D - D' = N)
    (hL : finrank ℂ (d.L D) = 0) (hΩ : finrank ℂ (d.Ω D) = 0) (hνD : ν D' = ν D) :
    e.IsIsometryAt ν D D' h := by
  intro n m v w
  have hL' : finrank ℂ (d.L D') = 0 := by rw [← (e.mL D D' h).finrank_eq, hL]
  have hΩ' : finrank ℂ (d.Ω D') = 0 := by rw [← (e.mΩ D D' h).finrank_eq, hΩ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [volAbs_zero hL, volAbs_zero hΩ, volAbs_zero hL', volAbs_zero hΩ', hνD]
    · rw [volAbs_of_ne w (by omega), volAbs_of_ne (e.mΩ D D' h ∘ w) (by omega)]; simp
  · rw [volAbs_of_ne v (by omega), volAbs_of_ne (e.mL D D' h ∘ v) (by omega)]; simp

end ShiftIso

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Faltings.Noether

local instance faltingsLambdaTheorem1Topology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsLambdaTheorem1Compact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsLambdaTheorem1T2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-! ### `L(ΣP − Q) = Ω(ΣP − Q) = 0` in general position -/

section GeneralFinrank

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

set_option maxHeartbeats 1000000 in
/-- **`h⁰(ΣP − Q) = h¹(ΣP − Q) = 0`** for `P_j` distinct, `det b_a(P_l) ≠ 0` and `Q ∉ {P_j}`: the
chain `ΣP − Q ⊃ … ⊃ −Q` of `xSigma_chain_norm` consists of `Ω`-jumps, `L(−Q) = 0` and
`Ω(−Q) ≅ Ω(0)` has dimension `g`. -/
theorem xSigma_general_finrank (b : Module.Basis (Fin (genus (SP))) ℂ (holForms (SP)))
    (Pt : Fin (genus (SP)) → ComplexRationalPoint C σ) (hinj : Function.Injective Pt)
    (hdet : (evalMatrix b Pt).det ≠ 0) (Q : ComplexRationalPoint C σ) (hQ : ∀ j, Q ≠ Pt j) :
    finrank ℂ ((dG).L (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1)) = 0 ∧
      finrank ℂ ((dG).Ω (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1)) = 0 := by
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
  have hgfin : gS = finrank ℂ Ω₀ := (holToΩ0 C σ hSmooth P).finrank_eq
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
  rw [hD]
  exact ⟨hLall gS 0 (by omega), hΩD⟩

end GeneralFinrank

/-! ### D03 and T1-i at `μ_Ar`, without the classical inputs -/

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
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "hRC" p₀ => xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)
local notation "δAr" p₀ => FaltingsDeltaSpec.delta
  (faltingsDeltaSpecXSigma_riemann C σ hSmooth P hGI hg hConnected p₀)

/-- **D03 (Faltings p.401–402), unconditionally**: for a normalized Theorem-1 system at `G_{μ_Ar}`
and `D = P₁ + … + P_g − Q` in general position, `ν(D) = exp(−δ/8) · ‖θ‖(D)⁻¹`. Hypotheses: `hGI`,
`0 < g`, connectedness and a base point `p₀` of the Abel–Jacobi map. -/
theorem xSigma_D03_riemann (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (Q : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q) :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) =
      Real.exp (-(δAr p₀) / 8) * ((θN p₀) Pt Q)⁻¹ :=
  xSigma_D03 C σ hSmooth P hGI hg hConnected (hRC p₀) (NondegChainMarking.riemannVanishingMult _)
    hν hnorm Pt Q hgen

/-- **D03, inverted form, unconditionally**: `ν(ΣP − Q)⁻¹ = exp(δ/8) · ‖θ‖(ΣP − Q)`. -/
theorem xSigma_D03_inv_riemann (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (Q : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q) :
    (ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1))⁻¹ =
      Real.exp ((δAr p₀) / 8) * (θN p₀) Pt Q :=
  xSigma_D03_inv C σ hSmooth P hGI hg hConnected (hRC p₀)
    (NondegChainMarking.riemannVanishingMult _) hν hnorm Pt Q hgen

/-- **D03, the invariant multiple, unconditionally**: `ν(ΣP − Q) · ‖θ‖(ΣP − Q) = exp(−δ/8)`. -/
theorem xSigma_D03_invariant_riemann (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (Q : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q) :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) * (θN p₀) Pt Q =
      Real.exp (-(δAr p₀) / 8) :=
  xSigma_D03_invariant C σ hSmooth P hGI hg hConnected (hRC p₀)
    (NondegChainMarking.riemannVanishingMult _) hν hnorm Pt Q hgen

/-- **T1-i in degree `g − 1`, unconditionally**: two general divisors `ΣP − Q`, `ΣP' − Q'` with the
same `picToJac` class have equal Theorem-1 norms (normalized system at `G_{μ_Ar}`). -/
theorem xSigma_T1i_degree_riemann (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν)
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hcls : haveI := hConnected; NondegChainMarking.picToJac (hRC p₀) Pt Q =
      NondegChainMarking.picToJac (hRC p₀) Pt' Q') :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) =
      ν (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) :=
  xSigma_T1i_degree C σ hSmooth P hGI hg hConnected (hRC p₀)
    (NondegChainMarking.riemannVanishingMult _) hν hnorm Pt Pt' Q Q' hgen hgen' hcls

/-- The same for an arbitrary (not necessarily normalized) Theorem-1 system. -/
theorem xSigma_T1i_degree_system (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hcls : haveI := hConnected; NondegChainMarking.picToJac (hRC p₀) Pt Q =
      NondegChainMarking.picToJac (hRC p₀) Pt' Q') :
    ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) =
      ν (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) := by
  obtain ⟨ν₀, hν₀, hn₀⟩ := xSigma_exists_normalized_system C σ hSmooth P hGI hg hConnected
  obtain ⟨c, -, hc⟩ := hν₀.unique hν
  rw [hc, hc, xSigma_T1i_degree_riemann C σ hSmooth P hGI hg hConnected p₀ hν₀ hn₀ Pt Pt' Q Q'
    hgen hgen' hcls]

omit [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)] in
/-- `det ω_a(P_l) ≠ 0` from `detNorm > 0`. -/
theorem xSigma_det_ne_of_detNorm_pos (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
    (hdn : 0 < detNormXSigma C σ hSmooth P hGI hg hConnected Pt) :
    (evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt).det ≠ 0 := by
  intro h0
  have : detNormXSigma C σ hSmooth P hGI hg hConnected Pt = 0 := by
    unfold detNormXSigma detNormG
    rw [show (Matrix.of fun a l => evalForm (S := S₀) (Pt l)
      (xSigmaFormBasis C σ hSmooth P a)) = evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt
      from rfl, h0, norm_zero, zero_mul]
  linarith

/-- **T1-i on `X_σ` for all divisors** (Faltings p.396, Theorem 1 (i)): let `ν` be a Theorem-1
system at `G_{μ_Ar}` and `e : O(D) ≅ O(D − N)` an isometric shift (for all `D` at once,
`ShiftIso`), where `N = (ΣP − Q) − (ΣP' − Q')` for two divisors of degree `g − 1` in general
position with the same class in `Pic_{g−1} ≅ Jac` (`picToJac`). Then for **every** divisor `D` the
induced isomorphism `λ(RΓ(O(D))) ≅ λ(RΓ(O(D − N)))` is an isometry.

Proof: by (iii) (`ShiftIso.ratio_step`) the defect of `e` is the same at every `D`; at
`D₀ = ΣP − Q` we have `L = Ω = 0` (`xSigma_general_finrank`), so `λ = ℂ` on both sides, the induced
map is the identity and the claim is `ν(ΣP' − Q') = ν(ΣP − Q)`, i.e. T1-i in degree `g − 1`
(D03 and `‖θ‖` depending only on the class). -/
theorem xSigma_T1i (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    {N : ComplexFibreAnalyticDivisor C₀ σ} (e : ShiftIso (dAr) N)
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hN : (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) -
      (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) = N)
    (hcls : haveI := hConnected; NondegChainMarking.picToJac (hRC p₀) Pt Q =
      NondegChainMarking.picToJac (hRC p₀) Pt' Q')
    (D D' : ComplexFibreAnalyticDivisor C₀ σ) (h : D - D' = N) :
    e.IsIsometryAt ν D D' h := by
  have hdn := hgen.2.1
  have hinj := hgen.2.2.1
  have hQ := hgen.2.2.2
  obtain ⟨hL, hΩ⟩ := xSigma_general_finrank C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
    hConnected (xSigmaFormBasis C σ hSmooth P) Pt hinj
    (xSigma_det_ne_of_detNorm_pos C σ hSmooth P hGI hg hConnected Pt hdn) Q hQ
  have hν0 := xSigma_T1i_degree_system C σ hSmooth P hGI hg hConnected p₀ hν Pt Pt' Q Q'
    hgen hgen' hcls
  exact e.isIsometryAt_of hν
    (e.isIsometryAt_of_finrank_zero _ _ hN hL hΩ hν0.symm) D D' h

end MuAr

end ArithCoh.Faltings.Noether
