module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyUnconditional

/-!
# The L² metrics on `H⁰`, `H¹` of `(L, H)` under a conformal change `A ↦ e^Φ A`

For the conformal change `A₁ = W.conformalArea A 1` (the line metric `H` fixed):

* **`H¹` is conformally invariant.** The branch's degree-one metric is the quotient norm of the
  weak L² cokernel `F ⧸ range ∂̄_A`, with `F = ComplexFibreFormL2 … P H` independent of `A`
  (the L² norm of `(0,1)`-forms `∫ H |φ|² dx dy` does not involve the area). The closed graphs
  of `∂̄_A` and `∂̄_{A₁}` correspond under `(conformalTransport, id)` (both are closures of the
  same smooth graph, and the two L² norms on sections are comparable), so
  `range ∂̄_A = range ∂̄_{A₁}` (`range_graphDerivative_conformal`); hence the H¹ norms agree
  (`h1_norm_conformal`), the identity of `H¹` is a linear isometry
  (`h1ConformalIsometry`), and the Gram determinant of any basis is unchanged
  (`gram_h1_conformal`).
* **`H⁰` and Polyakov's zero-mode term.** `∫₀¹ Z = log det G⁰_{A₁}(β) − log det G⁰_A(β)`
  for every basis `β` of `H⁰` (`integral_zeroModeTrace_eq_h0Gram_conformal`), the conformal
  analogue of `integral_zeroModeTrace_eq_h0Gram`.

No hypotheses: these are proved from the actual operators.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Jorgenson.DeligneLineAnomaly

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance metricIndepH1PointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)

local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G0" => ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H
local notation "G1" => ComplexFibreIntegratedGraphAmbient C σ hSmooth L P (W.conformalArea A u) H
local notation "g0" => complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H
local notation "g1" => complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P
  (W.conformalArea A u) H
local notation "B0" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "B1" => complexFibreIntegratedGlobalGraph C σ hSmooth L P (W.conformalArea A u) H

/-! ### The closed `∂̄` graphs under the conformal transport -/

/-- The conformal transport `E_A → E_{A_u}` (identity on smooth sections) as a continuous
linear equivalence. -/
def ComplexFibreSmoothWeight.conformalTransportEquiv : E0 ≃L[ℂ] E1 :=
  { (W.conformalTransport P A H u).toLinearMap with
    invFun := W.conformalTransportInv P A H u
    left_inv := W.conformalTransportInv_transport P A H u
    right_inv := W.conformalTransport_transportInv P A H u
    continuous_toFun := (W.conformalTransport P A H u).continuous
    continuous_invFun := (W.conformalTransportInv P A H u).continuous }

/-- `(conformalTransport, id)` on the graph ambients. -/
def ComplexFibreSmoothWeight.conformalGraphEquiv : G0 ≃L[ℂ] G1 :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ E0 F).trans
    ((W.conformalTransportEquiv P A H u).prodCongr (ContinuousLinearEquiv.refl ℂ F))).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F).symm

/-- The smooth section `f` regarded as a smooth section for the area `A_u`. -/
def ComplexFibreSmoothWeight.conformalSection
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ComplexFibreLineEnergySection C σ hSmooth L P (W.conformalArea A u) H :=
  (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)

theorem ComplexFibreSmoothWeight.conformalGraphEquiv_ofSmooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    W.conformalGraphEquiv P A H u (g0 f) = g1 (W.conformalSection P A H u f) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F).injective
  change (W.conformalTransport P A H u (complexFibreLineL2Embedding C σ hSmooth L P A H f),
      complexFibreLineL2SmoothDbar C σ hSmooth L P H A f) =
    (complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H
        (W.conformalSection P A H u f),
      complexFibreLineL2SmoothDbar C σ hSmooth L P H (W.conformalArea A u)
        (W.conformalSection P A H u f))
  refine Prod.ext ?_ ?_
  · exact W.conformalTransport_coe P A H u f
  · change complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)) =
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H
            (W.conformalSection P A H u f)))
    rw [ComplexFibreSmoothWeight.conformalSection, LinearEquiv.apply_symm_apply]

theorem ComplexFibreSmoothWeight.conformalGraphEquiv_smoothRange :
    W.conformalGraphEquiv P A H u '' Set.range g0 = Set.range g1 := by
  ext z
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨W.conformalSection P A H u f, (W.conformalGraphEquiv_ofSmooth P A H u f).symm⟩
  · rintro ⟨f, rfl⟩
    let f0 : ComplexFibreLineEnergySection C σ hSmooth L P A H :=
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H f)
    refine ⟨g0 f0, ⟨f0, rfl⟩, ?_⟩
    rw [W.conformalGraphEquiv_ofSmooth]
    congr 1

theorem ComplexFibreSmoothWeight.conformalGraphEquiv_closedGraph :
    W.conformalGraphEquiv P A H u '' (B0 : Set G0) = (B1 : Set G1) := by
  change W.conformalGraphEquiv P A H u '' closure (Set.range g0) = closure (Set.range g1)
  rw [ContinuousLinearEquiv.image_closure, W.conformalGraphEquiv_smoothRange]

theorem ComplexFibreSmoothWeight.conformalGraphEquiv_mem_iff (v : G0) :
    v ∈ B0 ↔ W.conformalGraphEquiv P A H u v ∈ B1 := by
  have h := W.conformalGraphEquiv_closedGraph P A H u
  constructor
  · intro hv
    have himage : W.conformalGraphEquiv P A H u v ∈
        (W.conformalGraphEquiv P A H u '' (B0 : Set G0)) := ⟨v, hv, rfl⟩
    rw [h] at himage
    exact himage
  · intro hv
    have himage : W.conformalGraphEquiv P A H u v ∈
        (W.conformalGraphEquiv P A H u '' (B0 : Set G0)) := by
      rw [h]; exact hv
    obtain ⟨w, hw, heq⟩ := himage
    have he : w = v := (W.conformalGraphEquiv P A H u).injective heq
    rwa [he] at hw



theorem ComplexFibreSmoothWeight.conformalGraphEquiv_apply (x : E0) (y : F) :
    (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F)
      (W.conformalGraphEquiv P A H u (WithLp.toLp 2 (x, y))) =
        (W.conformalTransport P A H u x, y) := rfl

theorem ComplexFibreSmoothWeight.dbarGraph_conformal_iff (x : E0) (y : F) :
    (x, y) ∈ (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).graph ↔
      (W.conformalTransport P A H u x, y) ∈
        (complexFibreIntegratedDbarOperator C σ hSmooth L P (W.conformalArea A u) H).graph := by
  rw [complexFibreIntegratedDbarOperator_graph C σ hSmooth L P A H,
    complexFibreIntegratedDbarOperator_graph C σ hSmooth L P (W.conformalArea A u) H]
  change WithLp.toLp 2 (x, y) ∈ B0 ↔ WithLp.toLp 2 (W.conformalTransport P A H u x, y) ∈ B1
  have hh := W.conformalGraphEquiv_mem_iff P A H u (WithLp.toLp 2 (x, y))
  have hpoint : W.conformalGraphEquiv P A H u (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (W.conformalTransport P A H u x, y) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F).injective
    exact W.conformalGraphEquiv_apply P A H u x y
  simpa only [hpoint] using hh

/-- **The weak `∂̄`-range is conformally invariant**: `range ∂̄_A = range ∂̄_{A_u}` in the
(area independent) space of L² `(0,1)`-forms. -/
theorem ComplexFibreSmoothWeight.range_graphDerivative_conformal :
    LinearMap.range
        (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap =
      LinearMap.range (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P
        (W.conformalArea A u) H).toLinearMap := by
  rw [← complexFibreIntegratedDbarOperator_linear_range_eq C σ hSmooth L P A H,
    ← complexFibreIntegratedDbarOperator_linear_range_eq C σ hSmooth L P (W.conformalArea A u) H]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h0 := LinearPMap.mem_graph (complexFibreIntegratedDbarOperator C σ hSmooth L P A H) x
    have h1 := (W.dbarGraph_conformal_iff P A H u _ _).mp h0
    obtain ⟨z, _, hz⟩ := (LinearPMap.mem_graph_iff _).mp h1
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    have h1 := LinearPMap.mem_graph
      (complexFibreIntegratedDbarOperator C σ hSmooth L P (W.conformalArea A u) H) z
    rw [← W.conformalTransport_transportInv P A H u (z : E1)] at h1
    have h0 := (W.dbarGraph_conformal_iff P A H u _ _).mpr h1
    obtain ⟨x, _, hx⟩ := (LinearPMap.mem_graph_iff _).mp h0
    exact ⟨x, hx⟩


/-! ### The `H¹` metric -/

local instance metricIndepH1AddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance metricIndepH1HasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

theorem norm_mkQ_congr {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    {B B' : Submodule ℂ V} (h : B = B') (y : V) :
    ‖B.mkQ y‖ = ‖B'.mkQ y‖ := by
  subst h; rfl

/-- **The H¹ norm is conformally invariant.** -/
theorem ComplexFibreSmoothWeight.h1_norm_conformal
    (x : ComplexFibreIntegratedH1 C σ hSmooth L P A H) :
    @Norm.norm (ComplexFibreIntegratedH1 C σ hSmooth L P (W.conformalArea A u) H) _ x = ‖x‖ := by
  rw [complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P (W.conformalArea A u) H,
    complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A H,
    complexFibreIntegratedH1EquivWeak, complexFibreIntegratedH1EquivWeak,
    complexFibreDolbeaultH1WeakEquiv, complexFibreDolbeaultH1WeakEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  generalize (LinearEquiv.ofBijective (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
    (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)).symm x = q
  induction q using Submodule.Quotient.induction_on with
  | _ α =>
    rw [complexFibreOpenSmoothH1WeakEquiv, complexFibreOpenSmoothH1WeakEquiv,
      LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
      complexFibreOpenSmoothH1ToWeakH1, complexFibreOpenSmoothH1ToWeakH1, Submodule.liftQ_apply,
      Submodule.liftQ_apply]
    exact (norm_mkQ_congr (W.range_graphDerivative_conformal P A H u)
      (complexFibreSmoothFormToL2 C σ hSmooth L P H α)).symm

/-- The identity of `H¹` is a linear isometry from the `A`-metric to the `A_u`-metric. -/
def ComplexFibreSmoothWeight.h1ConformalIsometry :
    ComplexFibreIntegratedH1 C σ hSmooth L P A H ≃ₗᵢ[ℂ]
      ComplexFibreIntegratedH1 C σ hSmooth L P (W.conformalArea A u) H where
  toLinearEquiv := LinearEquiv.refl ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)
  norm_map' x := W.h1_norm_conformal P A H u x

/-- **The `H¹` Gram matrix of any family is conformally invariant.** -/
theorem ComplexFibreSmoothWeight.gram_h1_conformal {n : ℕ}
    (γ : Fin n → ComplexFibreIntegratedH1 C σ hSmooth L P A H) :
    gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P (W.conformalArea A u) H) γ =
      gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A H) γ := by
  ext i j
  exact (W.h1ConformalIsometry P A H u).inner_map_map (γ i) (γ j)

/-! ### The `H⁰` metric and Polyakov's zero-mode term -/

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H

/-- The zero-mode Gram matrix of the basis induced by `β` is the `H⁰` pairing for `A_u`. -/
theorem ComplexFibreSmoothWeight.zeroGram_h0_conformal {n : ℕ} (β : Fin n → IH0) :
    W.zeroGram P A H (fun i => (complexFibreH0ZeroModeEquiv P A H (β i) : E0)) u =
      Matrix.of fun i j => complexFibreIntegratedLinePairing C σ hSmooth L P
        (W.conformalArea A u) H (complexFibreH0Section P A H (β i))
          (complexFibreH0Section P A H (β j)) := by
  ext i j
  simp only [ComplexFibreSmoothWeight.zeroGram, Matrix.of_apply]
  change ⟪complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H (β i)).val,
    (W.expWeight u).l2Mul P A H (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H (β j)).val)⟫_ℂ = _
  rw [complexFibreIntegratedH0IsometryHarmonic_input, complexFibreIntegratedH0IsometryHarmonic_input,
    ← W.conformal_pairing_eq_inner_l2Mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem ComplexFibreSmoothWeight.linePairing_conformal_zero
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P (W.conformalArea A 0) H f g =
      complexFibreIntegratedLinePairing C σ hSmooth L P A H f g := by
  simp only [complexFibreIntegratedLinePairing, complexFibreSupportedLinePairingDensity,
    W.conformalArea_zero]

/-- **Polyakov's zero-mode term for the conformal family is the variation of the `H⁰` Gram
determinant**: `∫₀¹ Z = log det G⁰_{A₁}(β) − log det G⁰_A(β)`. -/
theorem ComplexFibreSmoothWeight.integral_zeroModeTrace_eq_h0Gram_conformal
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0) :
    ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u =
      Real.log (gram (V := ComplexFibreIntegratedH0 C σ hSmooth L P (W.conformalArea A 1) H)
          β).det.re -
        Real.log (gram (V := IH0) β).det.re := by
  have h := W.integral_zeroModeTrace_eq_log_det P A H (β.map (complexFibreH0ZeroModeEquiv P A H))
  simp only [Module.Basis.map_apply] at h
  rw [h, W.zeroGram_h0_conformal, W.zeroGram_h0_conformal]
  have h0 : (Matrix.of fun i j => complexFibreIntegratedLinePairing C σ hSmooth L P
      (W.conformalArea A 0) H (complexFibreH0Section P A H (β i))
        (complexFibreH0Section P A H (β j))) = gram (V := IH0) β := by
    ext i j
    simp only [Matrix.of_apply, W.linePairing_conformal_zero]
    rfl
  rw [h0]
  rfl

end ArithCoh.Archimedean
