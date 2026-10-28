module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyL2

/-!
# Zero-mode traces are logarithmic derivatives of `H⁰` Gram determinants

Polyakov's zero-mode term `∫₀¹ Z(u) du` (`ComplexFibreSmoothWeight.zeroModeTrace`, the diagonal
sum of `M_f` over an orthonormal basis of `ker Δ_{A_u}`) is identified, in **any** dimension of
`H⁰`, with the variation of the L² metric on `H⁰`:

* `trace_eq_sum_inner_orthonormal`, `trace_eq_gram_inv_mul`: the trace of an endomorphism of a
  finite-dimensional inner product space is `∑ ⟨e_i, X e_i⟩` in an orthonormal basis and
  `tr(Gram(y)⁻¹ ⟨y_i, X y_j⟩)` in any basis `y`.
* `zeroModeTrace_eq_trace_gram`: `Z(u) = Re tr(G(u)⁻¹ G'(u))` with `G(u) = ⟨z_i, M_u z_j⟩`,
  `G'(u) = ⟨z_i, M_{f e^{uf}} z_j⟩` for any basis `z` of the (fixed) zero-mode space.
* `integral_zeroModeTrace_eq_log_det`: `∫₀¹ Z = log det G(1) − log det G(0)`.
* `integral_zeroModeTrace_eq_h0Gram`: for a basis `β` of `H⁰`,
  `∫₀¹ Z = log det G⁰_{H₁}(β) − log det G⁰_{H}(β)` — the `H⁰` part of the L² variation along
  `H_u = e^{uf}H` (the mass forms of `(e^{uf}A, H)` and `(A, e^{uf}H)` coincide).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ArithCoh.Jorgenson.DeligneLineAnomaly

/-! ### Traces in orthonormal and arbitrary bases -/

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem trace_eq_sum_inner_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ V) (X : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V X = ∑ i, ⟪e i, X (e i)⟫_ℂ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

theorem trace_eq_gram_inv_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (y : Module.Basis κ ℂ V) (X : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V X =
      ((gram y)⁻¹ * Matrix.of fun i j => ⟪y i, X (y j)⟫_ℂ).trace := by
  set My := LinearMap.toMatrix y y X
  have hX : ∀ j, X (y j) = ∑ l, My l j • y l := by
    intro j
    simp only [My, LinearMap.toMatrix_apply]
    exact (y.sum_repr (X (y j))).symm
  have hQ : (Matrix.of fun i j => ⟪y i, X (y j)⟫_ℂ) = gram y * My := by
    ext i j
    rw [Matrix.of_apply, hX, inner_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_right, gram, Matrix.of_apply, mul_comm]
  obtain ⟨e⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V) :=
    ⟨stdOrthonormalBasis ℂ V⟩
  have hdet : IsUnit (gram y).det := by
    have hy : LinearIndependent ℂ y := y.linearIndependent
    have hcard : Fintype.card κ = Module.finrank ℂ V := (Module.finrank_eq_card_basis y).symm
    set y' := y.reindex (Fintype.equivFinOfCardEq hcard)
    have h1 : gram y = Matrix.reindex (Fintype.equivFinOfCardEq hcard).symm
        (Fintype.equivFinOfCardEq hcard).symm (gram y') := by
      ext i j; simp [gram, y']
    rw [h1, Matrix.det_reindex_self, det_gram_eq_normSq e]
    have : e.toBasis.det y' ≠ 0 := (e.toBasis.isUnit_det y').ne_zero
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (Complex.normSq_pos.mpr this).ne')
  rw [LinearMap.trace_eq_matrix_trace ℂ y, hQ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

end Trace

/-- The Gram determinant of a linearly independent family is real and positive. -/
theorem det_gram_pos_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (v : Fin n → E) (hv : LinearIndependent ℂ v) :
    0 < (gram v).det.re ∧ (gram v).det = (((gram v).det.re : ℝ) : ℂ) := by
  classical
  set V := Submodule.span ℂ (Set.range v)
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let b : Module.Basis (Fin n) ℂ V := Module.Basis.span hv
  have hcard : Module.finrank ℂ V = n := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  let e : OrthonormalBasis (Fin n) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hcard)
  have hg : gram v = gram b := by
    ext i j
    simp only [gram, Matrix.of_apply, Submodule.coe_inner]
    rw [Module.Basis.span_apply hv i, Module.Basis.span_apply hv j]
  rw [hg]
  exact ⟨det_gram_basis_pos e b, det_gram_ofReal e b⟩

end ArithCoh.Jorgenson.DeligneLineAnomaly

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Jorgenson.DeligneLineAnomaly ArithCoh.Jorgenson.PolyakovSurfaceV

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance lineAnomalyZeroModesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H

/-- `G(u) = ⟨z_i, M_{e^{uf}} z_j⟩_A` (`= ⟨ι_u z_i, ι_u z_j⟩_{A_u}`). -/
def ComplexFibreSmoothWeight.zeroGram (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ}
    (z : Fin n → E) (u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ⟪z i, (W.expWeight u).l2Mul P A H (z j)⟫_ℂ

/-- `G'(u) = ⟨z_i, M_{f e^{uf}} z_j⟩_A` (`= ⟨ι_u z_i, M_f ι_u z_j⟩_{A_u}`). -/
def ComplexFibreSmoothWeight.zeroGramDeriv (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ}
    (z : Fin n → E) (u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ⟪z i, (W.derivWeight u).l2Mul P A H (z j)⟫_ℂ

theorem ComplexFibreSmoothWeight.hasDerivAt_zeroGram (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (z : Fin n → E) (u : ℝ) (i j : Fin n) :
    HasDerivAt (fun v => W.zeroGram P A H z v i j) (W.zeroGramDeriv P A H z u i j) u := by
  have hO := W.l2Mul_exp_isBigO P A H u
  apply ConformalResolvent.hasDerivAt_of_isBigO_sq
  refine (Asymptotics.IsBigO.of_bound (‖z i‖ * ‖z j‖) (Eventually.of_forall fun h => ?_)).trans hO
  have heq : W.zeroGram P A H z (u + h) i j - W.zeroGram P A H z u i j -
      (h : ℂ) • W.zeroGramDeriv P A H z u i j =
      ⟪z i, ((W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
        (h : ℂ) • (W.derivWeight u).l2Mul P A H) (z j)⟫_ℂ := by
    simp only [ComplexFibreSmoothWeight.zeroGram, ComplexFibreSmoothWeight.zeroGramDeriv,
      Matrix.of_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      inner_sub_right, inner_smul_right, smul_eq_mul]
  rw [heq]
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖z i‖ * ‖((W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
        (h : ℂ) • (W.derivWeight u).l2Mul P A H) (z j)‖
      ≤ ‖z i‖ * (‖(W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
        (h : ℂ) • (W.derivWeight u).l2Mul P A H‖ * ‖z j‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

theorem ComplexFibreSmoothWeight.finrank_eigenspace_one_conformal
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    Module.finrank ℂ (complexFibreIntegratedResolventEigenspace C σ hSmooth L P
      (W.conformalArea A u) H 1) = Module.finrank ℂ (complexFibreZeroModeSpace P H A) := by
  have h := complexFibreZeroModeCount_conformal P H A W u
  rw [complexFibreZeroModeCount_eq_finrank] at h
  exact_mod_cast h

/-- **The zero-mode trace as a logarithmic derivative of a Gram determinant.** For any basis `z`
of the (fixed) zero-mode space of `E_A`, `Z(u) = Re tr(G(u)⁻¹ G'(u))`. -/
theorem ComplexFibreSmoothWeight.zeroModeTrace_eq_trace (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (z : Module.Basis (Fin n) ℂ (complexFibreZeroModeSpace P H A)) (u : ℝ) :
    W.zeroModeTrace P A H u =
      ((W.zeroGram P A H (fun i => (z i : E)) u)⁻¹ *
        W.zeroGramDeriv P A H (fun i => (z i : E)) u).trace.re := by
  classical
  set S := complexFibreIntegratedResolventEigenspace C σ hSmooth L P (W.conformalArea A u) H 1
  haveI : FiniteDimensional ℂ S := complexFibreIntegratedResolventEigenspace_finiteDimensional
    C σ hSmooth L P _ H 1 one_ne_zero
  set b := complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H
  set M := W.l2Mul P (W.conformalArea A u) H
  let X : S →ₗ[ℂ] S := (S.orthogonalProjection).toLinearMap ∘ₗ (M.toLinearMap ∘ₗ S.subtype)
  have hX : ∀ x y : S, ⟪x, X y⟫_ℂ = ⟪(x : ComplexFibreLineL2 C σ hSmooth L P
      (W.conformalArea A u) H), M y⟫_ℂ :=
    fun x y => Submodule.inner_orthogonalProjection_eq_of_mem_left x _
  -- an orthonormal basis of `S` from the actual Hilbert basis
  let ev : Fin (Module.finrank ℂ S) → S := fun k =>
    ⟨b ⟨1, k⟩, complexFibreIntegratedResolventHilbertBasis_mem C σ hSmooth L P _ H ⟨1, k⟩⟩
  have hon : Orthonormal ℂ ev := by
    have h := b.orthonormal.comp
      (fun k : Fin (Module.finrank ℂ S) =>
        (⟨1, k⟩ : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P
          (W.conformalArea A u) H))
      (fun a c hac => eq_of_heq (Sigma.mk.inj hac).2)
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · have := h.1 k
      simpa [ev] using this
    · have := h.2 hkl
      simpa [ev] using this
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ev) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let e : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S := OrthonormalBasis.mk hon hspan
  have hZ : W.zeroModeTrace P A H u = (LinearMap.trace ℂ S X).re := by
    rw [W.zeroModeTrace_eq_sum, trace_eq_sum_inner_orthonormal e, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [OrthonormalBasis.coe_mk, hX]
    rfl
  -- the basis `ι_u z` of `S`
  have hmem : ∀ x ∈ complexFibreZeroModeSpace P H A, W.conformalTransport P A H u x ∈ S := by
    intro x hx
    rw [show S = _ from W.eigenspace_one_conformal P A H u]
    exact Submodule.mem_map_of_mem hx
  let φ : complexFibreZeroModeSpace P H A →ₗ[ℂ] S :=
    ((W.conformalTransport P A H u).toLinearMap ∘ₗ
      (complexFibreZeroModeSpace P H A).subtype).codRestrict S (fun x => hmem x.1 x.2)
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x x' hxx'
    have h := congrArg (fun s : S => (s : ComplexFibreLineL2 C σ hSmooth L P
      (W.conformalArea A u) H)) hxx'
    have h2 := congrArg (W.conformalTransportInv P A H u) h
    simp only [φ, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      W.conformalTransportInv_transport] at h2
    exact Subtype.ext h2
  have hli : LinearIndependent ℂ (φ ∘ z) := z.linearIndependent.map' φ hφ
  have hcard : Fintype.card (Fin n) = Module.finrank ℂ S := by
    rw [Fintype.card_fin, W.finrank_eigenspace_one_conformal P A H u,
      Module.finrank_eq_card_basis z, Fintype.card_fin]
  let y : Module.Basis (Fin n) ℂ S :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  have hy : ∀ i, (y i : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H) =
      W.conformalTransport P A H u (z i) := fun i => by
    simp [y, φ]
  rw [hZ, trace_eq_gram_inv_mul y]
  have hG : gram y = W.zeroGram P A H (fun i => (z i : E)) u := by
    ext i j
    simp only [gram, Matrix.of_apply, ComplexFibreSmoothWeight.zeroGram]
    rw [Submodule.coe_inner, hy, hy, W.inner_conformalTransport]
  have hQ : (Matrix.of fun i j => ⟪y i, X (y j)⟫_ℂ) =
      W.zeroGramDeriv P A H (fun i => (z i : E)) u := by
    ext i j
    simp only [Matrix.of_apply, ComplexFibreSmoothWeight.zeroGramDeriv]
    rw [hX, hy, hy, ← W.conformalTransport_l2Mul P A H W u (z j), W.inner_conformalTransport,
      ← W.l2Mul_exp_comm P A H u (z j), W.derivWeight_l2Mul P A H u,
      ContinuousLinearMap.comp_apply]
  rw [hG, hQ]

theorem ComplexFibreSmoothWeight.zeroGram_eq_gram (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (z : Fin n → E) (u : ℝ) :
    W.zeroGram P A H z u = gram (fun i => W.conformalTransport P A H u (z i)) := by
  ext i j
  simp only [ComplexFibreSmoothWeight.zeroGram, gram, Matrix.of_apply,
    W.inner_conformalTransport]

theorem ComplexFibreSmoothWeight.det_zeroGram_pos (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (z : Fin n → E) (hz : LinearIndependent ℂ z) (u : ℝ) :
    0 < (W.zeroGram P A H z u).det.re ∧
      (W.zeroGram P A H z u).det = (((W.zeroGram P A H z u).det.re : ℝ) : ℂ) := by
  rw [W.zeroGram_eq_gram]
  refine det_gram_pos_of_linearIndependent _ ?_
  have hinj : Function.Injective (W.conformalTransport P A H u) := fun a c hac => by
    have := congrArg (W.conformalTransportInv P A H u) hac
    simpa [W.conformalTransportInv_transport] using this
  exact hz.map' (W.conformalTransport P A H u).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

/-- **Polyakov's zero-mode term is the variation of the zero-mode Gram determinant**:
`∫₀¹ Z(u) du = log det G(1) − log det G(0)`, `G(u) = ⟨z_i, M_{e^{uf}} z_j⟩` (any basis `z`). -/
theorem ComplexFibreSmoothWeight.integral_zeroModeTrace_eq_log_det
    (W : ComplexFibreSmoothWeight C σ hSmooth L) {n : ℕ}
    (z : Module.Basis (Fin n) ℂ (complexFibreZeroModeSpace P H A)) :
    ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u =
      Real.log (W.zeroGram P A H (fun i => (z i : E)) 1).det.re -
        Real.log (W.zeroGram P A H (fun i => (z i : E)) 0).det.re := by
  have hli : LinearIndependent ℂ (fun i => (z i : E)) :=
    z.linearIndependent.map' (complexFibreZeroModeSpace P H A).subtype
      (Submodule.ker_subtype _)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun v => Real.log (W.zeroGram P A H (fun i => (z i : E)) v).det.re)
      (W.zeroModeTrace P A H u) u := by
    intro u _
    obtain ⟨hp, hr⟩ := W.det_zeroGram_pos P A H _ hli u
    rw [W.zeroModeTrace_eq_trace P A H z u]
    exact hasDerivAt_log_det_re (fun i j => W.hasDerivAt_zeroGram P A H _ u i j) hr hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (W.intervalIntegrable_zeroModeTrace P A H)]

/-! ### The link with `H⁰` -/

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H

/-- The zero mode of `E_A` represented by a class of `H⁰`. -/
def complexFibreH0ZeroMode (x : IH0) : complexFibreZeroModeSpace P H A :=
  ⟨complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H x).val,
    Submodule.mem_map_of_mem (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H x).2⟩

/-- The linear map `H⁰ → (zero-mode space)`. -/
def complexFibreH0ZeroModeMap : IH0 →ₗ[ℂ] complexFibreZeroModeSpace P H A where
  toFun := complexFibreH0ZeroMode P A H
  map_add' x y := by
    apply Subtype.ext
    simp [complexFibreH0ZeroMode]
  map_smul' c x := by
    apply Subtype.ext
    simp [complexFibreH0ZeroMode]

theorem complexFibreH0ZeroModeMap_injective :
    Function.Injective (complexFibreH0ZeroModeMap P A H) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  have h2 := complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H h
  exact (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H).injective
    (Subtype.ext h2)

theorem complexFibreH0ZeroModeMap_surjective :
    Function.Surjective (complexFibreH0ZeroModeMap P A H) := by
  rintro ⟨x, w, hw, rfl⟩
  refine ⟨(complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H).symm ⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  simp [complexFibreH0ZeroModeMap, complexFibreH0ZeroMode]

/-- `H⁰ ≃ (zero-mode space of E_A)`. -/
def complexFibreH0ZeroModeEquiv : IH0 ≃ₗ[ℂ] complexFibreZeroModeSpace P H A :=
  LinearEquiv.ofBijective (complexFibreH0ZeroModeMap P A H)
    ⟨complexFibreH0ZeroModeMap_injective P A H, complexFibreH0ZeroModeMap_surjective P A H⟩

/-- The zero-mode Gram matrix of the basis induced by `β` is the `H⁰` Gram matrix along
`H_u`: `⟨z_i, M_{e^{uf}} z_j⟩_A = ⟨s_i, s_j⟩_{A, H_u}`. -/
theorem ComplexFibreSmoothWeight.zeroGram_h0 (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {n : ℕ} (β : Fin n → IH0) (u : ℝ) :
    W.zeroGram P A H (fun i => (complexFibreH0ZeroModeEquiv P A H (β i) : E)) u =
      W.h0Gram P A H β u := by
  ext i j
  simp only [ComplexFibreSmoothWeight.zeroGram, ComplexFibreSmoothWeight.h0Gram, Matrix.of_apply]
  change ⟪complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H (β i)).val,
    (W.expWeight u).l2Mul P A H (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H (β j)).val)⟫_ℂ = _
  rw [complexFibreIntegratedH0IsometryHarmonic_input, complexFibreIntegratedH0IsometryHarmonic_input,
    ← W.conformal_pairing_eq_inner_l2Mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, ← W.linePairing_lineMetric]
  rfl

/-- **The `H⁰` half of the L² variation along `H_u`**: Polyakov's zero-mode term is
`∫₀¹ Z = log det G⁰_{H₁}(β) − log det G⁰_{H}(β)` for any basis `β` of `H⁰`. -/
theorem ComplexFibreSmoothWeight.integral_zeroModeTrace_eq_h0Gram
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0) :
    ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u =
      Real.log (W.h0Gram P A H β 1).det.re - Real.log (W.h0Gram P A H β 0).det.re := by
  have h := W.integral_zeroModeTrace_eq_log_det P A H (β.map (complexFibreH0ZeroModeEquiv P A H))
  simp only [Module.Basis.map_apply] at h
  rw [h, W.zeroGram_h0, W.zeroGram_h0]

end ArithCoh.Archimedean
