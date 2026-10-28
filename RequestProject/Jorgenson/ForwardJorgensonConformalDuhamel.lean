module

public import RequestProject.Jorgenson.ForwardJorgensonWeightedSpectralTrace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Conformal variation of the actual resolvent (Duhamel / Hellmann–Feynman input)

For a smooth bounded weight `Φ` on `X_σ` and the conformal family `A_u = e^{uΦ} A`:

* Abstract part (`ConformalResolvent`): for a closed graph `J : G → E`, `D : G → F` with
  `⟨w,v⟩_G = ⟨Jw,Jv⟩ + ⟨Dw,Dv⟩` and a coercive symmetric mass operator `M`, the generalized
  resolvent `resolvent J M = J (aOp M)⁻¹ J† M` (`aOp M = 1 + J†(M-1)J`), its weak equation,
  operator-norm derivative `R' = Y M' (1 - R)` (`hasDerivAt_resolvent`, `resolvent_isLittleO`),
  symmetry of `Y = green J M`, and the Hellmann–Feynman identity
  `⟨e, M R' e⟩ = μ(1-μ)⟨e, M' e⟩` at eigenvectors `R e = μ e` (`hellmannFeynman`).
* Concrete part, on the fixed actual completion `E_A`:
  `M_u = M_{e^{uΦ}}` is operator-norm differentiable with derivative `M_Φ M_u`
  (`l2Mul_exp_isBigO`, `derivWeight_l2Mul`), coercive (`l2Mul_exp_lower`);
  `W.conformalResolvent u = R̃_u` with `R̃_0` the actual weak resolvent (`conformalResolvent_zero`),
  `‖R̃_{u+h} - R̃_u - h R̃'_u‖ = o(h)` (`conformalResolvent_isLittleO`).
* Identification: the identity on smooth sections extends to a bounded bijection
  `ι_u : E_A → E_{A_u}` (`conformalTransport`, inverse `conformalTransportInv`) with
  `⟨ι x, ι y⟩_{A_u} = ⟨x, M_u y⟩_A`, mapping the graph of `A` onto the graph of `A_u`, and
  `R_{A_u} ∘ ι_u = ι_u ∘ R̃_u` for the actual weak resolvent of `A_u`
  (`weakResolvent_conformalTransport`).
* Hellmann–Feynman on the actual eigenbasis `e_i` of `A_u`:
  `⟨e_i, ι R̃'_u ι⁻¹ e_i⟩_{A_u} = μ_i(1-μ_i) ⟨e_i, M_Φ e_i⟩_{A_u}`, `μ_i = (1+λ_i)⁻¹`
  (`conformal_hellmannFeynman_basis`), and the scalar chain rule
  `μ' = μ(1-μ)c ⟹ (e^{-tλ})' = tλe^{-tλ}c` (`hasDerivAt_exp_neg_t_resolventEigenvalue`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean.ConformalResolvent

variable {E G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : G →L[ℂ] E)

/-- The operator of the form `⟨M J w, J v⟩ + ⟨D w, D v⟩` on the graph space. -/
def aOp (M : E →L[ℂ] E) : G →L[ℂ] G :=
  ContinuousLinearMap.id ℂ G + (J.adjoint).comp ((M - ContinuousLinearMap.id ℂ E).comp J)

/-- The generalized weak resolvent `J (aOp M)⁻¹ J† M`. -/
def resolvent (M : E →L[ℂ] E) : E →L[ℂ] E :=
  J.comp ((Ring.inverse (aOp J M)).comp ((J.adjoint).comp M))

/-- The symmetric "Green" part `Y = J (aOp M)⁻¹ J†`, with `resolvent = Y M`. -/
def green (M : E →L[ℂ] E) : E →L[ℂ] E :=
  J.comp ((Ring.inverse (aOp J M)).comp J.adjoint)

theorem resolvent_eq_green_comp (M : E →L[ℂ] E) : resolvent J M = (green J M).comp M := rfl

theorem resolvent_eq_green_comp_apply (M : E →L[ℂ] E) (x : E) :
    resolvent J M x = green J M (M x) := rfl

variable {J} (D : G →L[ℂ] F)

omit [CompleteSpace F] in
theorem inner_aOp (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) (w v : G) :
    ⟪aOp J M w, v⟫_ℂ = ⟪M (J w), J v⟫_ℂ + ⟪D w, D v⟫_ℂ := by
  simp only [aOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.sub_apply, inner_sub_left, hG w v]
  ring

omit [CompleteSpace F] in
theorem aOp_symm (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) (hM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (w v : G) :
    ⟪aOp J M w, v⟫_ℂ = ⟪w, aOp J M v⟫_ℂ := by
  rw [← inner_conj_symm w, inner_aOp D hG, inner_aOp D hG, map_add, inner_conj_symm,
    inner_conj_symm, hM]

omit [CompleteSpace F] in
theorem isUnit_aOp (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪M x, x⟫_ℂ).re) : IsUnit (aOp J M) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (aOp J M) (c := ⟨c, hc.le⟩)
    (by exact_mod_cast hc) fun x => ?_
  have hx : ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖D x‖ ^ 2 := by
    have h := congrArg Complex.re (hG x x)
    simp only [inner_self_eq_norm_sq_to_K, Complex.add_re] at h
    exact_mod_cast h
  have h1 := hlow (J x)
  calc ‖x‖ ^ 2 * (⟨c, hc.le⟩ : NNReal) = c * ‖J x‖ ^ 2 + c * ‖D x‖ ^ 2 := by
        simp only [hx]; ring
    _ ≤ (⟪M (J x), J x⟫_ℂ).re + ‖D x‖ ^ 2 := by
        gcongr
        nlinarith [sq_nonneg ‖D x‖]
    _ = (⟪aOp J M x, x⟫_ℂ).re := by
        rw [inner_aOp D hG, Complex.add_re, inner_self_eq_norm_sq_to_K]
        norm_cast
    _ ≤ ‖⟪aOp J M x, x⟫_ℂ‖ := Complex.re_le_norm _

omit [CompleteSpace F] in
/-- The weak equation solved by the generalized resolvent. -/
theorem resolvent_weak (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) (hunit : IsUnit (aOp J M)) (f : E) (v : G) :
    ⟪M (resolvent J M f), J v⟫_ℂ + ⟪D (Ring.inverse (aOp J M) (J.adjoint (M f))), D v⟫_ℂ =
      ⟪M f, J v⟫_ℂ := by
  have h := inner_aOp D hG M (Ring.inverse (aOp J M) (J.adjoint (M f))) v
  have hinv : aOp J M (Ring.inverse (aOp J M) (J.adjoint (M f))) = J.adjoint (M f) := by
    have := Ring.mul_inverse_cancel (aOp J M) hunit
    exact congrArg (fun T : G →L[ℂ] G => T (J.adjoint (M f))) this
  rw [hinv, ContinuousLinearMap.adjoint_inner_left] at h
  have hr : resolvent J M f = J (Ring.inverse (aOp J M) (J.adjoint (M f))) := rfl
  rw [hr]
  exact h.symm

variable (J)

theorem aOp_id : aOp J (ContinuousLinearMap.id ℂ E) = 1 := by
  simp [aOp]
  rfl

theorem resolvent_id : resolvent J (ContinuousLinearMap.id ℂ E) = J.comp J.adjoint := by
  simp only [resolvent, aOp_id, Ring.inverse_one]
  rfl

/-- `S ↦ J† S J`. -/
def kMap : (E →L[ℂ] E) →L[ℂ] (G →L[ℂ] G) :=
  (ContinuousLinearMap.compL ℂ G E G J.adjoint).comp ((ContinuousLinearMap.compL ℂ G E E).flip J)

/-- `T ↦ J T J†`. -/
def lMap : (G →L[ℂ] G) →L[ℂ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ E G E J).comp ((ContinuousLinearMap.compL ℂ E G G).flip J.adjoint)

theorem kMap_apply (S : E →L[ℂ] E) : kMap J S = J.adjoint.comp (S.comp J) := rfl
theorem lMap_apply (T : G →L[ℂ] G) : lMap J T = J.comp (T.comp J.adjoint) := rfl

theorem aOp_eq (M : E →L[ℂ] E) : aOp J M = 1 + kMap J (M - 1) := rfl

theorem resolvent_eq_mul (M : E →L[ℂ] E) :
    resolvent J M = lMap J (Ring.inverse (aOp J M)) * M := rfl

theorem green_eq (M : E →L[ℂ] E) : green J M = lMap J (Ring.inverse (aOp J M)) := rfl

/-- **Operator-norm derivative of the generalized resolvent** along a differentiable family
of mass operators: `R' = Y M' (1 - R)` with `Y = J (aOp M)⁻¹ J†`. -/
theorem hasDerivAt_resolvent {Mf : ℝ → E →L[ℂ] E} {M' : E →L[ℂ] E} {u : ℝ}
    (hM : HasDerivAt Mf M' u) (hunit : IsUnit (aOp J (Mf u))) :
    HasDerivAt (fun v => resolvent J (Mf v))
      ((green J (Mf u)).comp (M'.comp (1 - resolvent J (Mf u)))) u := by
  have hA : HasDerivAt (fun v => aOp J (Mf v)) (kMap J M') u := by
    have h := (((kMap J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hM.sub_const 1)).const_add
      (1 : G →L[ℂ] G)
    simpa [aOp_eq] using h
  set U := hunit.unit with hU
  have hUc : (U : G →L[ℂ] G) = aOp J (Mf u) := hunit.unit_spec
  have hUinv : ((U⁻¹ : (G →L[ℂ] G)ˣ) : G →L[ℂ] G) = Ring.inverse (aOp J (Mf u)) := by
    rw [← Ring.inverse_unit, hUc]
  have hinvF := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hUc] at hinvF
  have hX := hinvF.comp_hasDerivAt u hA
  have hY := ((lMap J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u hX
  have hR := hY.mul hM
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] at hR
  convert hR using 1
  rw [hUinv]
  apply ContinuousLinearMap.ext
  intro x
  simp only [green, resolvent, lMap_apply, kMap_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    map_sub, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_apply, map_neg]
  abel

variable {J}

omit [CompleteSpace F] in
theorem green_symm (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) (hM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (hunit : IsUnit (aOp J M))
    (a b : E) : ⟪green J M a, b⟫_ℂ = ⟪a, green J M b⟫_ℂ := by
  set X := Ring.inverse (aOp J M)
  have hAX (p : G) : aOp J M (X p) = p :=
    congrArg (fun T : G →L[ℂ] G => T p) (Ring.mul_inverse_cancel (aOp J M) hunit)
  have hXs (p q : G) : ⟪X p, q⟫_ℂ = ⟪p, X q⟫_ℂ := by
    conv_lhs => rw [← hAX q]
    rw [← aOp_symm D hG M hM, hAX]
  change ⟪J (X (J.adjoint a)), b⟫_ℂ = ⟪a, J (X (J.adjoint b))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hXs, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace F] in
/-- **Hellmann–Feynman identity.** If `R e = μ e` (`μ` real), then
`⟨e, M R' e⟩ = μ (1 - μ) ⟨e, M' e⟩`, where `R' = Y M' (1 - R)` is the resolvent derivative. -/
theorem hellmannFeynman (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M M' : E →L[ℂ] E) (hM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (hunit : IsUnit (aOp J M))
    (e : E) (μ : ℝ) (he : resolvent J M e = (μ : ℂ) • e) :
    ⟪e, M (((green J M).comp (M'.comp (1 - resolvent J M))) e)⟫_ℂ =
      (μ * (1 - μ) : ℝ) * ⟪e, M' e⟫_ℂ := by
  have h1 : (1 - resolvent J M) e = ((1 - μ : ℝ) : ℂ) • e := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, he]
    rw [show ((1 - μ : ℝ) : ℂ) • e = e - (μ : ℂ) • e by push_cast; rw [sub_smul, one_smul]]
  simp only [ContinuousLinearMap.comp_apply, h1, map_smul, inner_smul_right]
  rw [← hM, ← green_symm D hG M hM hunit, ← resolvent_eq_green_comp_apply, he, inner_smul_left]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

section Smul
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem hasDerivAt_of_isBigO_sq {f : ℝ → V} {f' : V} {u : ℝ}
    (hO : (fun h : ℝ => f (u + h) - f u - (h : ℂ) • f') =O[𝓝 0] (fun h : ℝ => h ^ 2)) :
    HasDerivAt f f' u := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h := hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  simpa only [Complex.coe_smul] using h

theorem isLittleO_of_hasDerivAt {f : ℝ → V} {f' : V} {u : ℝ} (hf : HasDerivAt f f' u) :
    (fun h : ℝ => f (u + h) - f u - (h : ℂ) • f') =o[𝓝 0] (fun h : ℝ => h) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf
  simpa only [Complex.coe_smul] using hf

end Smul

variable (J) in
/-- Little-o form of `hasDerivAt_resolvent` (complex scalars only in the interface). -/
theorem resolvent_isLittleO {Mf : ℝ → E →L[ℂ] E} {M' : E →L[ℂ] E} {u : ℝ}
    (hO : (fun h : ℝ => Mf (u + h) - Mf u - (h : ℂ) • M') =O[𝓝 0] (fun h : ℝ => h ^ 2))
    (hunit : IsUnit (aOp J (Mf u))) :
    (fun h : ℝ => resolvent J (Mf (u + h)) - resolvent J (Mf u) -
      (h : ℂ) • (green J (Mf u)).comp (M'.comp (1 - resolvent J (Mf u)))) =o[𝓝 0]
        (fun h : ℝ => h) :=
  isLittleO_of_hasDerivAt (hasDerivAt_resolvent J (hasDerivAt_of_isBigO_sq hO) hunit)

end ArithCoh.Archimedean.ConformalResolvent

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance conformalDuhamelPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-! ### Weights used along the conformal family -/

/-- The constant weight `1`. -/
def complexFibreOneWeight : ComplexFibreSmoothWeight C σ hSmooth L where
  fn _ := 1
  smooth _ := contDiffOn_const
  bound := 1
  bound_nonneg := zero_le_one
  abs_le _ := by simp

theorem ComplexFibreSmoothWeight.exp_le (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (p : ComplexRationalPoint C σ) : Real.exp (u * W.fn p) ≤ Real.exp (|u| * W.bound) := by
  have h : |Real.exp (u * W.fn p)| ≤ Real.exp (|u| * W.bound) := (W.expWeight u).abs_le p
  rwa [abs_of_pos (Real.exp_pos _)] at h

/-- The weight `Φ e^{uΦ}` (the `u`-derivative of `e^{uΦ}`). -/
def ComplexFibreSmoothWeight.derivWeight (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    ComplexFibreSmoothWeight C σ hSmooth L where
  fn p := W.fn p * Real.exp (u * W.fn p)
  smooth i := by
    have h1 := W.smooth i
    have h2 := (W.expWeight u).smooth i
    exact h1.mul h2
  bound := W.bound * Real.exp (|u| * W.bound)
  bound_nonneg := mul_nonneg W.bound_nonneg (Real.exp_pos _).le
  abs_le p := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (W.abs_le p) (W.exp_le u p) (Real.exp_pos _).le W.bound_nonneg

theorem ComplexFibreSmoothWeight.taylor_bound (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u h : ℝ) (hh : |h| * W.bound ≤ 1) (p : ComplexRationalPoint C σ) :
    |Real.exp ((u + h) * W.fn p) - Real.exp (u * W.fn p) - h * (W.fn p * Real.exp (u * W.fn p))| ≤
      Real.exp (|u| * W.bound) * W.bound ^ 2 * h ^ 2 := by
  have hx : |h * W.fn p| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (W.abs_le p) (abs_nonneg h)).trans hh
  have ht := Real.abs_exp_sub_one_sub_id_le hx
  have heq : Real.exp ((u + h) * W.fn p) - Real.exp (u * W.fn p) -
      h * (W.fn p * Real.exp (u * W.fn p)) =
      Real.exp (u * W.fn p) * (Real.exp (h * W.fn p) - 1 - h * W.fn p) := by
    rw [add_mul, Real.exp_add]; ring
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (u * W.fn p) ≤ Real.exp (|u| * W.bound) := W.exp_le u p
  have hsq : (h * W.fn p) ^ 2 ≤ W.bound ^ 2 * h ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (W.abs_le p) 2) (sq_nonneg h)
  calc Real.exp (u * W.fn p) * |Real.exp (h * W.fn p) - 1 - h * W.fn p|
      ≤ Real.exp (|u| * W.bound) * (W.bound ^ 2 * h ^ 2) :=
        mul_le_mul he (ht.trans hsq) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- The second-order Taylor remainder of `e^{uΦ}`, as a weight (for small `h`). -/
def ComplexFibreSmoothWeight.remainderWeight (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u h : ℝ) (hh : |h| * W.bound ≤ 1) : ComplexFibreSmoothWeight C σ hSmooth L where
  fn p := Real.exp ((u + h) * W.fn p) - Real.exp (u * W.fn p) -
    h * (W.fn p * Real.exp (u * W.fn p))
  smooth i := by
    have h1 := (W.expWeight (u + h)).smooth i
    have h2 := (W.expWeight u).smooth i
    have h3 := (W.derivWeight u).smooth i
    exact (h1.sub h2).sub (contDiffOn_const.mul h3)
  bound := Real.exp (|u| * W.bound) * W.bound ^ 2 * h ^ 2
  bound_nonneg := by positivity
  abs_le p := W.taylor_bound u h hh p

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "eqv" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H

/-- `M_W` depends linearly on the weight function. -/
theorem ComplexFibreSmoothWeight.l2Mul_combination
    (W W₁ W₂ W₃ : ComplexFibreSmoothWeight C σ hSmooth L) (a b c : ℝ)
    (hfn : ∀ p, W.fn p = a * W₁.fn p + b * W₂.fn p + c * W₃.fn p) :
    W.l2Mul P A H = (a : ℂ) • W₁.l2Mul P A H + (b : ℂ) • W₂.l2Mul P A H +
      (c : ℂ) • W₃.l2Mul P A H := by
  apply ContinuousLinearMap.ext
  intro f
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => W.l2Mul P A H f = ((a : ℂ) • W₁.l2Mul P A H + (b : ℂ) • W₂.l2Mul P A H +
      (c : ℂ) • W₃.l2Mul P A H) f) f
  · exact isClosed_eq (W.l2Mul P A H).continuous (ContinuousLinearMap.continuous _)
  · intro s
    have hsec : W.sectionMul (eqv s) = (a : ℂ) • W₁.sectionMul (eqv s) +
        (b : ℂ) • W₂.sectionMul (eqv s) + (c : ℂ) • W₃.sectionMul (eqv s) := by
      apply Subtype.ext
      funext i z
      change (W.fn _ : ℂ) * _ = (a : ℂ) * ((W₁.fn _ : ℂ) * _) + (b : ℂ) * ((W₂.fn _ : ℂ) * _) +
        (c : ℂ) * ((W₃.fn _ : ℂ) * _)
      rw [hfn]
      push_cast
      ring
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ComplexFibreSmoothWeight.l2Mul_coe, hsec, map_add, map_smul]

theorem complexFibreOneWeight_l2Mul :
    (complexFibreOneWeight (C := C) (σ := σ) (hSmooth := hSmooth) (L := L)).l2Mul P A H =
      ContinuousLinearMap.id ℂ E := by
  apply ContinuousLinearMap.ext
  intro f
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => complexFibreOneWeight.l2Mul P A H f = ContinuousLinearMap.id ℂ E f) f
  · exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  · intro s
    rw [ComplexFibreSmoothWeight.l2Mul_coe]
    have hsec : complexFibreOneWeight.sectionMul (eqv s) = eqv s := by
      apply Subtype.ext
      funext i z
      change ((1 : ℝ) : ℂ) * _ = _
      simp
    rw [hsec, LinearEquiv.symm_apply_apply]
    rfl

/-- `M_u := M_{e^{uΦ}}` on the fixed completion `E_A`. -/
local notation "Mu" u => ComplexFibreSmoothWeight.l2Mul P A H (ComplexFibreSmoothWeight.expWeight _ u)

set_option synthInstance.maxHeartbeats 400000 in
theorem ComplexFibreSmoothWeight.expWeight_zero_l2Mul (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    (W.expWeight 0).l2Mul P A H = ContinuousLinearMap.id ℂ E := by
  rw [← complexFibreOneWeight_l2Mul P A H]
  have h := (W.expWeight 0).l2Mul_combination P A H complexFibreOneWeight complexFibreOneWeight
    complexFibreOneWeight 1 0 0 (fun p => by
      simp [ComplexFibreSmoothWeight.expWeight, complexFibreOneWeight])
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Operator-norm differentiability** of `u ↦ M_{e^{uΦ}}` with derivative `M_{Φ e^{uΦ}}`,
in little-o form (complex scalars). -/
theorem ComplexFibreSmoothWeight.l2Mul_exp_isBigO (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) :
    (fun h : ℝ => (W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
      (h : ℂ) • (W.derivWeight u).l2Mul P A H) =O[𝓝 0] (fun h : ℝ => h ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp (|u| * W.bound) * W.bound ^ 2) ?_
  have hev : ∀ᶠ h : ℝ in 𝓝 0, |h| * W.bound ≤ 1 := by
    have hc : Continuous (fun h : ℝ => |h| * W.bound) := continuous_abs.mul continuous_const
    have := hc.tendsto 0
    simp only [abs_zero, zero_mul] at this
    exact this.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hev] with h hh
  have hcomb := (W.remainderWeight u h hh).l2Mul_combination P A H (W.expWeight (u + h))
    (W.expWeight u) (W.derivWeight u) 1 (-1) (-h) (fun p => by
      simp only [ComplexFibreSmoothWeight.remainderWeight, ComplexFibreSmoothWeight.expWeight,
        ComplexFibreSmoothWeight.derivWeight]
      ring)
  have hnorm := (W.remainderWeight u h hh).l2Mul_norm_le P A H
  have heq : (W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
      (h : ℂ) • (W.derivWeight u).l2Mul P A H = (W.remainderWeight u h hh).l2Mul P A H := by
    rw [hcomb, Complex.ofReal_one, one_smul, Complex.ofReal_neg, Complex.ofReal_neg, neg_smul,
      neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, Complex.ofReal_one, one_smul]
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact hnorm

/-- `M_W` is multiplicative in the weight. -/
theorem ComplexFibreSmoothWeight.l2Mul_mul (W W₁ W₂ : ComplexFibreSmoothWeight C σ hSmooth L)
    (hfn : ∀ p, W.fn p = W₁.fn p * W₂.fn p) :
    W.l2Mul P A H = (W₁.l2Mul P A H).comp (W₂.l2Mul P A H) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => W.l2Mul P A H f = ((W₁.l2Mul P A H).comp (W₂.l2Mul P A H)) f) f
  · exact isClosed_eq (W.l2Mul P A H).continuous (ContinuousLinearMap.continuous _)
  · intro s
    rw [ContinuousLinearMap.comp_apply, W₂.l2Mul_coe, W₁.l2Mul_coe, W.l2Mul_coe,
      LinearEquiv.apply_symm_apply]
    congr 2
    apply Subtype.ext
    funext i z
    change (W.fn _ : ℂ) * _ = (W₁.fn _ : ℂ) * ((W₂.fn _ : ℂ) * _)
    rw [hfn]
    push_cast
    ring

/-- `M_{Φ e^{uΦ}} = M_Φ ∘ M_{e^{uΦ}}`. -/
theorem ComplexFibreSmoothWeight.derivWeight_l2Mul (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : (W.derivWeight u).l2Mul P A H = (W.l2Mul P A H).comp ((W.expWeight u).l2Mul P A H) :=
  (W.derivWeight u).l2Mul_mul P A H W (W.expWeight u) fun _ => rfl

theorem ComplexFibreSmoothWeight.exp_ge (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (p : ComplexRationalPoint C σ) : Real.exp (-(|u| * W.bound)) ≤ Real.exp (u * W.fn p) := by
  rw [Real.exp_le_exp, neg_le]
  calc -(u * W.fn p) ≤ |u * W.fn p| := neg_le_abs _
    _ = |u| * |W.fn p| := abs_mul _ _
    _ ≤ |u| * W.bound := mul_le_mul_of_nonneg_left (W.abs_le p) (abs_nonneg _)

/-- Coercivity of the conformal mass operator: `⟨M_u x, x⟩ ≥ e^{-|u| sup|Φ|} ‖x‖²`. -/
theorem ComplexFibreSmoothWeight.l2Mul_exp_lower (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (x : E) :
    Real.exp (-(|u| * W.bound)) * ‖x‖ ^ 2 ≤ (⟪(W.expWeight u).l2Mul P A H x, x⟫_ℂ).re := by
  set c := Real.exp (-(|u| * W.bound))
  set M := (W.expWeight u).l2Mul P A H
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun x => c * ‖x‖ ^ 2 ≤ (⟪M x, x⟫_ℂ).re) x
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp (M.continuous.inner continuous_id))
  · intro s
    rw [(W.expWeight u).inner_l2Mul_symm P A H, (W.expWeight u).inner_l2Mul_coe P A H,
      complexFibreLineL2Embedding_norm_sq, complexFibreIntegratedScalarEnergy, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set ed := complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H (eqv s) i
    have hed : Integrable ed := complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H _ i
    have hfun : (fun z => ((W.expWeight u).chart i.val z : ℂ) *
        complexFibreSupportedLinePairingDensity C σ hSmooth L P A H (eqv s) (eqv s) i z) =
        fun z => (((W.expWeight u).chart i.val z * ed z : ℝ) : ℂ) := by
      funext z
      rw [complexFibreSupportedLinePairingDensity_self]
      push_cast
      rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul]
    have hint : Integrable (fun z => (W.expWeight u).chart i.val z * ed z) :=
      hed.bdd_mul ((W.expWeight u).chart_measurable i.val).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact (W.expWeight u).abs_chart_le i.val z)
    refine integral_mono (hed.const_mul c) hint fun z => ?_
    have hed0 : 0 ≤ ed z := complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H _ i z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [(W.expWeight u).chart_of_mem i.val hz]
      exact mul_le_mul_of_nonneg_right (W.exp_ge u _) hed0
    · have : ed z = 0 := by
        simp [ed, complexFibreSupportedScalarEnergyDensity, complexFibrePartitionChartWeight, hz]
      simp [this]

/-! ### The conformal resolvent family on the fixed completion `E_A` -/

local notation "Gr" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "Jg" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "Dg" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H

theorem complexFibreGraph_inner (w v : Gr) : ⟪w, v⟫_ℂ = ⟪Jg w, Jg v⟫_ℂ + ⟪Dg w, Dg v⟫_ℂ :=
  complexFibreIntegratedWeakGraph_inner C σ hSmooth L P A H w v

/-- The resolvent of the conformal metric `e^{uΦ}A`, realized on the fixed Hilbert space `E_A`:
`R̃_u = J (aOp M_u)⁻¹ J† M_u`, where `aOp M_u` is the graph operator of the form
`⟨M_u J w, J v⟩ + ⟨D w, D v⟩` (u-independent Dirichlet part). -/
def ComplexFibreSmoothWeight.conformalResolvent (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : E →L[ℂ] E :=
  ConformalResolvent.resolvent Jg ((W.expWeight u).l2Mul P A H)

/-- Its derivative `R̃'_u = Y_u M'_u (1 - R̃_u)`, `Y_u = J (aOp M_u)⁻¹ J†`, `M'_u = M_Φ M_u`. -/
def ComplexFibreSmoothWeight.conformalResolventDeriv (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : E →L[ℂ] E :=
  (ConformalResolvent.green Jg ((W.expWeight u).l2Mul P A H)).comp
    (((W.derivWeight u).l2Mul P A H).comp (1 - W.conformalResolvent P A H u))

theorem ComplexFibreSmoothWeight.isUnit_conformal_aOp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : IsUnit (ConformalResolvent.aOp Jg ((W.expWeight u).l2Mul P A H)) :=
  ConformalResolvent.isUnit_aOp Dg (complexFibreGraph_inner P A H) _ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (abs_nonneg u) W.bound_nonneg)))
    (W.l2Mul_exp_lower P A H u)

/-- At `u = 0` the family is the actual weak resolvent `(1 + ∂̄*∂̄)⁻¹` of `A`. -/
theorem ComplexFibreSmoothWeight.conformalResolvent_zero (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    W.conformalResolvent P A H 0 = complexFibreIntegratedWeakResolvent C σ hSmooth L P A H := by
  unfold ComplexFibreSmoothWeight.conformalResolvent
  rw [W.expWeight_zero_l2Mul, ConformalResolvent.resolvent_id]
  rfl

/-- The weak equation characterizing `R̃_u`. -/
theorem ComplexFibreSmoothWeight.conformalResolvent_weak (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (f : E) (v : Gr) :
    ⟪(W.expWeight u).l2Mul P A H (W.conformalResolvent P A H u f), Jg v⟫_ℂ +
      ⟪Dg (Ring.inverse (ConformalResolvent.aOp Jg ((W.expWeight u).l2Mul P A H))
        ((Jg).adjoint ((W.expWeight u).l2Mul P A H f))), Dg v⟫_ℂ =
      ⟪(W.expWeight u).l2Mul P A H f, Jg v⟫_ℂ :=
  ConformalResolvent.resolvent_weak Dg (complexFibreGraph_inner P A H) _
    (W.isUnit_conformal_aOp P A H u) f v

/-- **Operator-norm differentiability of the conformal resolvent family**:
`‖R̃_{u+h} - R̃_u - h R̃'_u‖ = o(h)`. -/
theorem ComplexFibreSmoothWeight.conformalResolvent_isLittleO
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    (fun h : ℝ => W.conformalResolvent P A H (u + h) - W.conformalResolvent P A H u -
      (h : ℂ) • W.conformalResolventDeriv P A H u) =o[𝓝 0] (fun h : ℝ => h) := by
  have h1 := W.l2Mul_exp_isBigO P A H u
  have h2 := W.isUnit_conformal_aOp P A H u
  have h3 := ConformalResolvent.resolvent_isLittleO Jg
    (Mf := fun v => (W.expWeight v).l2Mul P A H) h1 h2
  exact h3

/-- **Hellmann–Feynman at an eigenvector.** If `R̃_u e = μ e` with `μ` real, then
`⟨e, M_u R̃'_u e⟩ = μ (1 - μ) ⟨e, M_Φ M_u e⟩`. In the `u`-metric (`⟨x,y⟩_u = ⟨x, M_u y⟩`) this
reads `⟨e, R̃'_u e⟩_u = μ(1-μ) ⟨e, M_Φ e⟩_u`; with `λ = μ⁻¹ - 1` it is the first-order formula
`λ' = -λ ⟨e, M_Φ e⟩_u / ⟨e, e⟩_u`. -/
theorem ComplexFibreSmoothWeight.conformal_hellmannFeynman
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (e : E) (μ : ℝ)
    (he : W.conformalResolvent P A H u e = (μ : ℂ) • e) :
    ⟪e, (W.expWeight u).l2Mul P A H (W.conformalResolventDeriv P A H u e)⟫_ℂ =
      (μ * (1 - μ) : ℝ) * ⟪e, W.l2Mul P A H ((W.expWeight u).l2Mul P A H e)⟫_ℂ := by
  have h := ConformalResolvent.hellmannFeynman Dg (complexFibreGraph_inner P A H)
    ((W.expWeight u).l2Mul P A H) ((W.derivWeight u).l2Mul P A H)
    ((W.expWeight u).inner_l2Mul_symm P A H) (W.isUnit_conformal_aOp P A H u) e μ he
  rw [W.derivWeight_l2Mul P A H] at h
  simpa only [ContinuousLinearMap.comp_apply, ComplexFibreSmoothWeight.conformalResolventDeriv,
    ComplexFibreSmoothWeight.conformalResolvent, W.derivWeight_l2Mul P A H] using h

/-! ### Identification with the actual resolvent of the conformal metric `e^{uΦ}A` -/

theorem ComplexFibreSmoothWeight.conformal_energyDensity (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedScalarEnergyDensity C σ hSmooth L P (W.conformalArea A u) H f i z =
      Real.exp (u * W.chart i.val z) *
        complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z := by
  simp only [complexFibreSupportedScalarEnergyDensity, complexFibreLineScalarEnergyDensity,
    ComplexFibreSmoothWeight.conformalArea]
  ring

theorem ComplexFibreSmoothWeight.exp_chart_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    Real.exp (u * W.chart i z) ≤ Real.exp (|u| * W.bound) := by
  rw [Real.exp_le_exp]
  calc u * W.chart i z ≤ |u * W.chart i z| := le_abs_self _
    _ = |u| * |W.chart i z| := abs_mul _ _
    _ ≤ |u| * W.bound := mul_le_mul_of_nonneg_left (W.abs_chart_le i z) (abs_nonneg _)

theorem ComplexFibreSmoothWeight.conformal_energy_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P (W.conformalArea A u) H f ≤
      Real.exp (|u| * W.bound) * complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_mono
    (complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P _ H f i)
    ((complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H f i).const_mul _)
    fun z => ?_
  rw [W.conformal_energyDensity P A H]
  exact mul_le_mul_of_nonneg_right (W.exp_chart_le u i.val z)
    (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H f i z)

theorem ComplexFibreSmoothWeight.energy_le_conformal (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f ≤
      Real.exp (|u| * W.bound) *
        complexFibreIntegratedScalarEnergy C σ hSmooth L P (W.conformalArea A u) H f := by
  unfold complexFibreIntegratedScalarEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_mono
    (complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H f i)
    ((complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P _ H f i).const_mul _)
    fun z => ?_
  rw [W.conformal_energyDensity P A H]
  have hed := complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H f i z
  have h1 : 1 ≤ Real.exp (|u| * W.bound) * Real.exp (u * W.chart i.val z) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have := W.abs_chart_le i.val z
    have h2 : -(u * W.chart i.val z) ≤ |u| * W.bound :=
      (neg_le_abs _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left this (abs_nonneg _)))
    linarith
  calc complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z
      ≤ (Real.exp (|u| * W.bound) * Real.exp (u * W.chart i.val z)) *
          complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z :=
        le_mul_of_one_le_left hed h1
    _ = _ := by ring

theorem norm_le_of_sq_le_exp {α β : Type*} [Norm α] [Norm β] {x : α} {y : β} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖x‖ ^ 2 ≤ Real.exp c * ‖y‖ ^ 2) (hx : 0 ≤ ‖x‖) (hy : 0 ≤ ‖y‖) :
    ‖x‖ ≤ Real.exp c * ‖y‖ := by
  have he : 1 ≤ Real.exp c := Real.one_le_exp_iff.mpr hc
  have h2 : ‖x‖ ^ 2 ≤ (Real.exp c * ‖y‖) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  exact (sq_le_sq₀ hx (mul_nonneg (Real.exp_pos _).le hy)).mp h2

local notation "E'" => ComplexFibreLineL2 C σ hSmooth L P (ComplexFibreSmoothWeight.conformalArea A _ _) H

/-- The identity on smooth sections, extended to `E_A → E_{A_u}`. -/
def ComplexFibreSmoothWeight.conformalTransport (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : E →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H :=
  ((complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H).toLinearMap ∘ₗ
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm.toLinearMap ∘ₗ
      (eqv).toLinearMap)).extendOfNorm (emb).toLinearMap

/-- The identity on smooth sections, extended to `E_{A_u} → E_A`. -/
def ComplexFibreSmoothWeight.conformalTransportInv (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H →L[ℂ] E :=
  ((emb).toLinearMap ∘ₗ ((eqv).symm.toLinearMap ∘ₗ
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).toLinearMap)).extendOfNorm
    (complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H).toLinearMap

theorem ComplexFibreSmoothWeight.conformalTransport_coe (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (s : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    W.conformalTransport P A H u (emb s) =
      complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm (eqv s)) := by
  apply LinearMap.extendOfNorm_eq (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
  refine ⟨Real.exp (|u| * W.bound), fun s => ?_⟩
  change ‖complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm (eqv s))‖ ≤ _
  apply norm_le_of_sq_le_exp (mul_nonneg (abs_nonneg u) W.bound_nonneg) _ (norm_nonneg _)
    (norm_nonneg _)
  rw [complexFibreLineL2Embedding_norm_sq]
  change _ ≤ _ * ‖emb s‖ ^ 2
  rw [complexFibreLineL2Embedding_norm_sq]
  exact W.conformal_energy_le P A H u _

theorem ComplexFibreSmoothWeight.conformalTransportInv_coe
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (s : ComplexFibreLineEnergySection C σ hSmooth L P (W.conformalArea A u) H) :
    W.conformalTransportInv P A H u
        (complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H s) =
      emb ((eqv).symm
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H s)) := by
  apply LinearMap.extendOfNorm_eq
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P (W.conformalArea A u) H)
  refine ⟨Real.exp (|u| * W.bound), fun s => ?_⟩
  change ‖emb ((eqv).symm
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H s))‖ ≤ _
  apply norm_le_of_sq_le_exp (mul_nonneg (abs_nonneg u) W.bound_nonneg) _ (norm_nonneg _)
    (norm_nonneg _)
  rw [complexFibreLineL2Embedding_norm_sq]
  change _ ≤ _ * ‖complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H s‖ ^ 2
  rw [complexFibreLineL2Embedding_norm_sq]
  exact W.energy_le_conformal P A H u _

theorem ComplexFibreSmoothWeight.conformalTransportInv_transport
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (x : E) :
    W.conformalTransportInv P A H u (W.conformalTransport P A H u x) = x := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun x => W.conformalTransportInv P A H u (W.conformalTransport P A H u x) = x) x
  · exact isClosed_eq ((W.conformalTransportInv P A H u).continuous.comp
      (W.conformalTransport P A H u).continuous) continuous_id
  · intro s
    rw [W.conformalTransport_coe, W.conformalTransportInv_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

theorem ComplexFibreSmoothWeight.conformalTransport_transportInv
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (x : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H) :
    W.conformalTransport P A H u (W.conformalTransportInv P A H u x) = x := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P (W.conformalArea A u) H).induction_on
    (p := fun x => W.conformalTransport P A H u (W.conformalTransportInv P A H u x) = x) x
  · exact isClosed_eq ((W.conformalTransport P A H u).continuous.comp
      (W.conformalTransportInv P A H u).continuous) continuous_id
  · intro s
    rw [W.conformalTransportInv_coe, W.conformalTransport_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- The transport carries the `u`-metric to the mass form: `⟨ι x, ι y⟩_{A_u} = ⟨x, M_u y⟩_A`. -/
theorem ComplexFibreSmoothWeight.inner_conformalTransport
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (x y : E) :
    ⟪W.conformalTransport P A H u x, W.conformalTransport P A H u y⟫_ℂ =
      ⟪x, (W.expWeight u).l2Mul P A H y⟫_ℂ := by
  have hd := complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H
  have hι := (W.conformalTransport P A H u).continuous
  have hM := ((W.expWeight u).l2Mul P A H).continuous
  refine hd.induction_on (p := fun x => ∀ y, ⟪W.conformalTransport P A H u x,
    W.conformalTransport P A H u y⟫_ℂ = ⟪x, (W.expWeight u).l2Mul P A H y⟫_ℂ) x ?_ ?_ y
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_eq (hι.inner continuous_const)
      (continuous_id.inner continuous_const)
  · intro s y
    refine hd.induction_on (p := fun y => ⟪W.conformalTransport P A H u (emb s),
      W.conformalTransport P A H u y⟫_ℂ = ⟪emb s, (W.expWeight u).l2Mul P A H y⟫_ℂ) y ?_ ?_
    · exact isClosed_eq (continuous_const.inner hι) (continuous_const.inner hM)
    · intro t
      rw [W.conformalTransport_coe, W.conformalTransport_coe, complexFibreLineL2Embedding_inner,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact W.conformal_pairing_eq_inner_l2Mul P A H u s t

/-- The transport on the ambient graph product `(x, y) ↦ (ι x, y)`. -/
def ComplexFibreSmoothWeight.graphAmbientTransport (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H →L[ℂ]
      ComplexFibreIntegratedGraphAmbient C σ hSmooth L P (W.conformalArea A u) H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
    (((W.conformalTransport P A H u).prodMap
      (ContinuousLinearMap.id ℂ (ComplexFibreFormL2 C σ hSmooth L P H))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)

/-- The inverse ambient transport `(x, y) ↦ (ι⁻¹ x, y)`. -/
def ComplexFibreSmoothWeight.graphAmbientTransportInv (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ComplexFibreIntegratedGraphAmbient C σ hSmooth L P (W.conformalArea A u) H →L[ℂ]
      ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
    (((W.conformalTransportInv P A H u).prodMap
      (ContinuousLinearMap.id ℂ (ComplexFibreFormL2 C σ hSmooth L P H))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)


theorem ComplexFibreSmoothWeight.graphAmbientTransport_coords
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (s : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    W.graphAmbientTransport P A H u
      (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H s) =
      complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P (W.conformalArea A u) H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm (eqv s)) := by
  change WithLp.toLp 2 (W.conformalTransport P A H u (emb s), _) = WithLp.toLp 2 (_, _)
  rw [W.conformalTransport_coe]
  rfl

theorem ComplexFibreSmoothWeight.graphAmbientTransport_mem
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (g : Gr) :
    W.graphAmbientTransport P A H u g.val ∈
      complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H := by
  have hc : IsClosed ((W.graphAmbientTransport P A H u) ⁻¹'
      (complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H : Set _)) :=
    (complexFibreIntegratedGlobalGraph_isClosed C σ hSmooth L P (W.conformalArea A u) H).preimage
      (W.graphAmbientTransport P A H u).continuous
  have hg : g.val ∈ closure (Set.range
      (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H)) := by
    have h := g.property
    unfold complexFibreIntegratedGlobalGraph at h
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at h
    exact h
  have hsub : Set.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H) ⊆
      (W.graphAmbientTransport P A H u) ⁻¹'
        (complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H : Set _) := by
    rintro q ⟨s, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, W.graphAmbientTransport_coords]
    exact (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P
      (W.conformalArea A u) H)).le_topologicalClosure (LinearMap.mem_range_self _ _)
  have h := closure_minimal hsub hc hg
  rw [Set.mem_preimage, SetLike.mem_coe] at h
  exact h

theorem ComplexFibreSmoothWeight.graphAmbientTransportInv_coords
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (s : ComplexFibreLineEnergySection C σ hSmooth L P (W.conformalArea A u) H) :
    W.graphAmbientTransportInv P A H u
      (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P (W.conformalArea A u) H s) =
      complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H
        ((eqv).symm (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H s)) := by
  change WithLp.toLp 2 (W.conformalTransportInv P A H u
    (complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H s), _) =
      WithLp.toLp 2 (_, _)
  rw [W.conformalTransportInv_coe]
  rfl

theorem ComplexFibreSmoothWeight.graphAmbientTransportInv_mem
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H) :
    W.graphAmbientTransportInv P A H u g.val ∈ Gr := by
  have hc : IsClosed ((W.graphAmbientTransportInv P A H u) ⁻¹' (Gr : Set _)) :=
    (complexFibreIntegratedGlobalGraph_isClosed C σ hSmooth L P A H).preimage
      (W.graphAmbientTransportInv P A H u).continuous
  have hg : g.val ∈ closure (Set.range
      (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P (W.conformalArea A u) H)) := by
    have h := g.property
    unfold complexFibreIntegratedGlobalGraph at h
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at h
    exact h
  have hsub : Set.range
      (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P (W.conformalArea A u) H) ⊆
      (W.graphAmbientTransportInv P A H u) ⁻¹' (Gr : Set _) := by
    rintro q ⟨s, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, W.graphAmbientTransportInv_coords]
    exact (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P
      A H)).le_topologicalClosure (LinearMap.mem_range_self _ _)
  have h := closure_minimal hsub hc hg
  rw [Set.mem_preimage, SetLike.mem_coe] at h
  exact h

/-- The graph transport `Γ_u : G_A → G_{A_u}`. -/
def ComplexFibreSmoothWeight.graphTransport (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    Gr →L[ℂ] complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H :=
  ((W.graphAmbientTransport P A H u).comp (Gr).subtypeL).codRestrict _
    (W.graphAmbientTransport_mem P A H u)

def ComplexFibreSmoothWeight.graphTransportInv (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H →L[ℂ] Gr :=
  ((W.graphAmbientTransportInv P A H u).comp
    (complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H).subtypeL).codRestrict _
    (W.graphAmbientTransportInv_mem P A H u)

theorem ComplexFibreSmoothWeight.graphTransport_val (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (w : Gr) :
    (W.graphTransport P A H u w).val = W.graphAmbientTransport P A H u w.val := rfl

theorem ComplexFibreSmoothWeight.graphAmbientTransport_ofLp
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (x : ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H) :
    WithLp.ofLp (W.graphAmbientTransport P A H u x) =
      (W.conformalTransport P A H u (WithLp.ofLp x).1, (WithLp.ofLp x).2) := rfl

theorem complexFibreIntegratedGlobalGraphInput_eq_fst
    (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (x : complexFibreIntegratedGlobalGraph C σ hSmooth L P A' H) :
    complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A' H x = (WithLp.ofLp x.val).1 := rfl

theorem complexFibreIntegratedGlobalGraphDerivative_eq_snd
    (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (x : complexFibreIntegratedGlobalGraph C σ hSmooth L P A' H) :
    complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A' H x = (WithLp.ofLp x.val).2 := rfl

theorem ComplexFibreSmoothWeight.graphTransport_input (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (w : Gr) :
    complexFibreIntegratedGlobalGraphInput C σ hSmooth L P (W.conformalArea A u) H
      (W.graphTransport P A H u w) = W.conformalTransport P A H u (Jg w) := by
  rw [complexFibreIntegratedGlobalGraphInput_eq_fst, W.graphTransport_val,
    W.graphAmbientTransport_ofLp, complexFibreIntegratedGlobalGraphInput_eq_fst]

theorem ComplexFibreSmoothWeight.graphTransport_derivative
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (w : Gr) :
    complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P (W.conformalArea A u) H
      (W.graphTransport P A H u w) = Dg w := by
  rw [complexFibreIntegratedGlobalGraphDerivative_eq_snd, W.graphTransport_val,
    W.graphAmbientTransport_ofLp, complexFibreIntegratedGlobalGraphDerivative_eq_snd]

theorem ComplexFibreSmoothWeight.graphTransport_transportInv
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (v : complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H) :
    W.graphTransport P A H u (W.graphTransportInv P A H u v) = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  rw [W.graphTransport_val, W.graphAmbientTransport_ofLp]
  have hinv : WithLp.ofLp (W.graphTransportInv P A H u v).val =
      (W.conformalTransportInv P A H u (WithLp.ofLp v.val).1, (WithLp.ofLp v.val).2) := rfl
  rw [hinv, W.conformalTransport_transportInv]

/-- **Identification.** The actual weak resolvent `(1 + ∂̄*∂̄)⁻¹` of the conformal metric
`e^{uΦ}A` is conjugate, through the transport `ι_u : E_A → E_{A_u}`, to `R̃_u`:
`R_{A_u} ∘ ι_u = ι_u ∘ R̃_u`. -/
theorem ComplexFibreSmoothWeight.weakResolvent_conformalTransport
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (f : E) :
    complexFibreIntegratedWeakResolvent C σ hSmooth L P (W.conformalArea A u) H
        (W.conformalTransport P A H u f) =
      W.conformalTransport P A H u (W.conformalResolvent P A H u f) := by
  obtain ⟨w, hw⟩ : ∃ w : Gr, w = Ring.inverse (ConformalResolvent.aOp Jg
      ((W.expWeight u).l2Mul P A H)) ((Jg).adjoint ((W.expWeight u).l2Mul P A H f)) := ⟨_, rfl⟩
  have hRw : W.conformalResolvent P A H u f = Jg w := by
    rw [hw]; rfl
  have hsol : W.graphTransport P A H u w =
      complexFibreIntegratedWeakSolution C σ hSmooth L P (W.conformalArea A u) H
        (W.conformalTransport P A H u f) := by
    apply complexFibreIntegratedWeakSolution_unique
    intro v'
    rw [← W.graphTransport_transportInv P A H u v', W.graphTransport_input,
      W.graphTransport_input, W.graphTransport_derivative, W.graphTransport_derivative,
      W.inner_conformalTransport, W.inner_conformalTransport]
    have h := W.conformalResolvent_weak P A H u f (W.graphTransportInv P A H u v')
    rw [hRw, ← hw, (W.expWeight u).inner_l2Mul_symm, (W.expWeight u).inner_l2Mul_symm] at h
    exact h
  rw [complexFibreIntegratedWeakResolvent, ContinuousLinearMap.comp_apply, ← hsol,
    W.graphTransport_input, hRw]

/-- `R̃_u = ι_u⁻¹ ∘ R_{A_u} ∘ ι_u`: the family on `E_A` is the actual conformal resolvent. -/
theorem ComplexFibreSmoothWeight.conformalResolvent_eq_conj
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (f : E) :
    W.conformalResolvent P A H u f = W.conformalTransportInv P A H u
      (complexFibreIntegratedWeakResolvent C σ hSmooth L P (W.conformalArea A u) H
        (W.conformalTransport P A H u f)) := by
  rw [W.weakResolvent_conformalTransport, W.conformalTransportInv_transport]

/-- The transport intertwines the weight multiplications of `A` and `A_u`. -/
theorem ComplexFibreSmoothWeight.conformalTransport_l2Mul
    (W V : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (x : E) :
    W.conformalTransport P A H u (V.l2Mul P A H x) =
      V.l2Mul P (W.conformalArea A u) H (W.conformalTransport P A H u x) := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun x => W.conformalTransport P A H u (V.l2Mul P A H x) =
      V.l2Mul P (W.conformalArea A u) H (W.conformalTransport P A H u x)) x
  · exact isClosed_eq ((W.conformalTransport P A H u).continuous.comp (V.l2Mul P A H).continuous)
      ((V.l2Mul P (W.conformalArea A u) H).continuous.comp (W.conformalTransport P A H u).continuous)
  · intro s
    rw [V.l2Mul_coe, W.conformalTransport_coe, W.conformalTransport_coe, V.l2Mul_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- `M_Φ` and `M_{e^{uΦ}}` commute. -/
theorem ComplexFibreSmoothWeight.l2Mul_exp_comm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (x : E) :
    W.l2Mul P A H ((W.expWeight u).l2Mul P A H x) =
      (W.expWeight u).l2Mul P A H (W.l2Mul P A H x) := by
  have h1 := (W.derivWeight u).l2Mul_mul P A H W (W.expWeight u) fun _ => rfl
  have h2 := (W.derivWeight u).l2Mul_mul P A H (W.expWeight u) W fun _ => mul_comm _ _
  have := congrArg (fun T : E →L[ℂ] E => T x) (h1.symm.trans h2)
  simpa only [ContinuousLinearMap.comp_apply] using this

/-- **Hellmann–Feynman for the actual eigenbasis of the conformal Laplacian.**
Let `e_i` be the actual resolvent Hilbert basis of `A_u = e^{uΦ}A`, with resolvent eigenvalue
`μ_i = (1 + λ_i)⁻¹`. Transporting the operator-norm derivative `R̃'_u` of the resolvent family
to `E_{A_u}`, its diagonal matrix elements are
`⟨e_i, ι R̃'_u ι⁻¹ e_i⟩_{A_u} = μ_i (1 - μ_i) ⟨e_i, M_Φ e_i⟩_{A_u}`. -/
theorem ComplexFibreSmoothWeight.conformal_hellmannFeynman_basis
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    ⟪complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i,
        W.conformalTransport P A H u (W.conformalResolventDeriv P A H u
          (W.conformalTransportInv P A H u
            (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i)))⟫_ℂ =
      ((i.1.re * (1 - i.1.re) : ℝ) : ℂ) *
        ⟪complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i,
          W.l2Mul P (W.conformalArea A u) H
            (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i)⟫_ℂ := by
  set b := complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i
  have hev := complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P
    (W.conformalArea A u) H i
  have hreal : (starRingEnd ℂ) i.1 = i.1 :=
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P (W.conformalArea A u) H).isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector hev)
  have hμ : i.1 = ((i.1.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
  have hRb : complexFibreIntegratedWeakResolvent C σ hSmooth L P (W.conformalArea A u) H b =
      ((i.1.re : ℝ) : ℂ) • b := by
    rw [← hμ]
    exact hev.apply_eq_smul
  set e := W.conformalTransportInv P A H u b
  have hιe : W.conformalTransport P A H u e = b := W.conformalTransport_transportInv P A H u b
  have hRe : W.conformalResolvent P A H u e = ((i.1.re : ℝ) : ℂ) • e := by
    rw [W.conformalResolvent_eq_conj, hιe, hRb, map_smul]
  have hHF := W.conformal_hellmannFeynman P A H u e i.1.re hRe
  rw [← W.inner_conformalTransport, hιe] at hHF
  rw [hHF, W.l2Mul_exp_comm, ← W.inner_conformalTransport, hιe,
    W.conformalTransport_l2Mul, hιe]

/-- The scalar chain rule turning the resolvent first-order coefficient into the heat one:
if `μ' = μ(1-μ)c` and `λ = μ⁻¹ - 1`, then `d/du e^{-tλ} = t λ e^{-tλ} c`. -/
theorem hasDerivAt_exp_neg_t_resolventEigenvalue {μ : ℝ → ℝ} {u c t : ℝ} (hμ0 : μ u ≠ 0)
    (hμ : HasDerivAt μ (μ u * (1 - μ u) * c) u) :
    HasDerivAt (fun v => Real.exp (-t * ((μ v)⁻¹ - 1)))
      (t * ((μ u)⁻¹ - 1) * Real.exp (-t * ((μ u)⁻¹ - 1)) * c) u := by
  have h := (((hμ.inv hμ0).sub_const 1).const_mul (-t)).exp
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp

end ArithCoh.Archimedean
