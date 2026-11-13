module

public import RequestProject.Jorgenson.Gluing.UniformGapIMSLocal

/-!
# IMS cutoffs on the completed graph (T6, (i), R1: the graph layer)

For two chart cutoffs `a, b` of chart `j` with `a² + (1 − b)² = 1` and
`|∂̄a|² + |∂̄b|² ≤ ε A` on a compact region `R ⊇ tsupport a ∪ tsupport b` of the chart:

* `imsNs`, `imsOs`: the complex-linear multiplications `f ↦ a f`, `f ↦ (1 − b) f` on smooth
  sections (`cutL`);
* `imsN`, `imsO`: their bounded extensions to the completed graph (`extendOfNorm`, bound
  `‖·‖ ≤ (1 + ε) ‖·‖`);
* on every closed form `atlasClosedForm 𝔛 P A H γ hγ`, for **every** `u` of the form domain:
  `imsGraph_mass` (`‖ιu‖² = ‖ι imsO u‖² + ‖ι imsN u‖²`) and `imsGraph_energy`
  (`q(imsO u) + q(imsN u) ≤ q(u) + ε ‖ιu‖²`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

/-- The IMS inequality is a closed condition. -/
theorem isClosed_imsSet {V B W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (F : ClosedForm V B W) (ε : ℝ) {T₁ T₂ : V → V} (h₁ : Continuous T₁) (h₂ : Continuous T₂) :
    IsClosed {u | F.q (T₁ u) (T₁ u) + F.q (T₂ u) (T₂ u) ≤ F.q u u + ε * ‖F.ι u‖ ^ 2} := by
  have hq : Continuous fun v => F.q v v :=
    F.q.continuous₂.comp (continuous_id.prodMk continuous_id)
  exact isClosed_le ((hq.comp h₁).add (hq.comp h₂))
    (hq.add (continuous_const.mul (F.ι.continuous.norm.pow 2)))

/-- The data of a two-cutoff IMS localization in chart `j`. -/
structure IMSCutoffs {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (A : ComplexFibreSmoothAreaDensity 𝔛) (j : 𝔛.ι) (ε : ℝ) where
  /-- The localizing cutoff `χ₂ = a`. -/
  a : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)
  /-- `χ₁ = 1 − b`. -/
  b : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)
  /-- The region where the cutoffs vary. -/
  R : Set ℂ
  compact : IsCompact R
  sub : R ⊆ (complexFibreLineFrameChart 𝔛 j).target
  a_sub : tsupport a ⊆ R
  b_sub : tsupport b ⊆ R
  sum : ∀ w, a w ^ 2 + (1 - b w) ^ 2 = 1
  ε_nonneg : 0 ≤ ε
  bound : ∀ w ∈ R, Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (a v : ℂ)) w) +
    Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (b v : ℂ)) w) ≤ ε * A.weight j w

namespace IMSCutoffs

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) {A : ComplexFibreSmoothAreaDensity 𝔛}
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) {j : 𝔛.ι} {ε : ℝ} (C : IMSCutoffs A j ε)

/-- `f ↦ a f` on smooth sections. -/
def imsNs : ComplexFibreLineEnergySection 𝔛 P A H →ₗ[ℂ] ComplexFibreLineEnergySection 𝔛 P A H :=
  (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap ∘ₗ cutL 𝔛 j C.a ∘ₗ
    (complexFibreLineEnergySectionEquiv 𝔛 P A H).toLinearMap

/-- `f ↦ (1 − b) f` on smooth sections. -/
def imsOs : ComplexFibreLineEnergySection 𝔛 P A H →ₗ[ℂ] ComplexFibreLineEnergySection 𝔛 P A H :=
  (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap ∘ₗ
    (LinearMap.id - cutL 𝔛 j C.b) ∘ₗ (complexFibreLineEnergySectionEquiv 𝔛 P A H).toLinearMap

theorem equiv_imsNs (f) : complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f) =
    cutSec 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H f) j C.a := by
  simp [imsNs, cutL_apply]

theorem equiv_imsOs (f) : complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f) =
    complexFibreLineEnergySectionEquiv 𝔛 P A H f -
      cutSec 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H f) j C.b := by
  simp [imsOs, cutL_apply]

theorem scalar_split (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f)) +
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f)) =
      complexFibreIntegratedScalarEnergy 𝔛 P A H (complexFibreLineEnergySectionEquiv 𝔛 P A H f) := by
  rw [equiv_imsNs, equiv_imsOs, add_comm]
  exact ims_scalarEnergy A H C.a C.b _ C.sub C.a_sub C.b_sub P C.sum

theorem dbar_split (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedDbarEnergy 𝔛 P H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f)) +
      complexFibreIntegratedDbarEnergy 𝔛 P H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f)) ≤
      complexFibreIntegratedDbarEnergy 𝔛 P H (complexFibreLineEnergySectionEquiv 𝔛 P A H f) +
        ε * complexFibreIntegratedScalarEnergy 𝔛 P A H
          (complexFibreLineEnergySectionEquiv 𝔛 P A H f) := by
  rw [equiv_imsNs, equiv_imsOs, add_comm]
  exact ims_dbarEnergy A H C.a C.b _ C.sub C.a_sub C.b_sub P C.sum C.ε_nonneg C.bound

theorem norm_sq_graph (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖graphOfSmoothLinear P A H f‖ ^ 2 =
      complexFibreIntegratedDbarEnergy 𝔛 P H (complexFibreLineEnergySectionEquiv 𝔛 P A H f) +
        complexFibreIntegratedScalarEnergy 𝔛 P A H
          (complexFibreLineEnergySectionEquiv 𝔛 P A H f) :=
  norm_sq_graphOfSmooth P A H f

theorem norm_le_of_sq {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : x ^ 2 ≤ (1 + c) * y ^ 2) : x ≤ (1 + c) * y := by
  have h2 : x ^ 2 ≤ ((1 + c) * y) ^ 2 := by nlinarith [sq_nonneg y, mul_nonneg hc (sq_nonneg y)]
  exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h2

theorem norm_graph_imsNs_le (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖graphOfSmoothLinear P A H (C.imsNs P H f)‖ ≤ (1 + ε) * ‖graphOfSmoothLinear P A H f‖ := by
  refine norm_le_of_sq (norm_nonneg _) (norm_nonneg _) C.ε_nonneg ?_
  rw [norm_sq_graph, norm_sq_graph]
  have h1 := C.scalar_split P H f
  have h2 := C.dbar_split P H f
  have h3 := complexFibreIntegratedDbarEnergy_nonneg 𝔛 P H
    (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f))
  have h4 := complexFibreIntegratedScalarEnergy_nonneg 𝔛 P A H
    (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f))
  have h5 := complexFibreIntegratedDbarEnergy_nonneg 𝔛 P H
    (complexFibreLineEnergySectionEquiv 𝔛 P A H f)
  have h6 := C.ε_nonneg
  nlinarith

theorem norm_graph_imsOs_le (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖graphOfSmoothLinear P A H (C.imsOs P H f)‖ ≤ (1 + ε) * ‖graphOfSmoothLinear P A H f‖ := by
  refine norm_le_of_sq (norm_nonneg _) (norm_nonneg _) C.ε_nonneg ?_
  rw [norm_sq_graph, norm_sq_graph]
  have h1 := C.scalar_split P H f
  have h2 := C.dbar_split P H f
  have h3 := complexFibreIntegratedDbarEnergy_nonneg 𝔛 P H
    (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f))
  have h4 := complexFibreIntegratedScalarEnergy_nonneg 𝔛 P A H
    (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f))
  have h5 := complexFibreIntegratedDbarEnergy_nonneg 𝔛 P H
    (complexFibreLineEnergySectionEquiv 𝔛 P A H f)
  have h6 := C.ε_nonneg
  nlinarith

/-- The neck cutoff on the completed graph. -/
def imsNc : complexFibreIntegratedGlobalGraph 𝔛 P A H →L[ℂ] complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  ((graphOfSmoothLinear P A H).comp (C.imsNs P H)).extendOfNorm (graphOfSmoothLinear P A H)

/-- The exterior cutoff on the completed graph. -/
def imsOc : complexFibreIntegratedGlobalGraph 𝔛 P A H →L[ℂ] complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  ((graphOfSmoothLinear P A H).comp (C.imsOs P H)).extendOfNorm (graphOfSmoothLinear P A H)

theorem imsNc_ofSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    C.imsNc P H (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) =
      complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H (C.imsNs P H f) :=
  LinearMap.extendOfNorm_eq (graphOfSmoothLinear_denseRange P A H)
    ⟨_, C.norm_graph_imsNs_le P H⟩ f

theorem imsOc_ofSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    C.imsOc P H (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) =
      complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H (C.imsOs P H f) :=
  LinearMap.extendOfNorm_eq (graphOfSmoothLinear_denseRange P A H)
    ⟨_, C.norm_graph_imsOs_le P H⟩ f

/-- The realified neck cutoff `χ_neck`. -/
def χn : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ]
    Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) := Realify.map (C.imsNc P H)

/-- The realified exterior cutoff `χ_out`. -/
def χo : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ]
    Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) := Realify.map (C.imsOc P H)

theorem χn_up (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    C.χn P H (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) =
      Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H (C.imsNs P H f)) := by
  simp only [χn, Realify.map_apply, Realify.down_up, imsNc_ofSmooth]

theorem χo_up (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    C.χo P H (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) =
      Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H (C.imsOs P H f)) := by
  simp only [χo, Realify.map_apply, Realify.down_up, imsOc_ofSmooth]

theorem realify_denseRange :
    DenseRange (fun f : ComplexFibreLineEnergySection 𝔛 P A H =>
      (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) :
        Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H))) :=
  complexFibreIntegratedGlobalGraphOfSmooth_denseRange 𝔛 P A H

variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] Bd) (hγ : Function.Surjective γ)

set_option maxHeartbeats 1000000 in
/-- **The mass split on the completed graph.** -/
theorem imsGraph_mass (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    ‖(atlasClosedForm 𝔛 P A H γ hγ).ι u‖ ^ 2 =
      ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (C.χo P H u)‖ ^ 2 +
        ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (C.χn P H u)‖ ^ 2 := by
  set F := atlasClosedForm 𝔛 P A H γ hγ
  refine (realify_denseRange P (A := A) H).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [C.χo_up, C.χn_up, atlasClosedForm_ι_ofSmooth, atlasClosedForm_ι_ofSmooth,
    atlasClosedForm_ι_ofSmooth, C.scalar_split]

set_option maxHeartbeats 1000000 in
/-- **The IMS inequality on the completed graph.** -/
theorem imsGraph_energy (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (atlasClosedForm 𝔛 P A H γ hγ).q (C.χo P H u) (C.χo P H u) +
        (atlasClosedForm 𝔛 P A H γ hγ).q (C.χn P H u) (C.χn P H u) ≤
      (atlasClosedForm 𝔛 P A H γ hγ).q u u + ε * ‖(atlasClosedForm 𝔛 P A H γ hγ).ι u‖ ^ 2 := by
  refine (realify_denseRange P (A := A) H).induction_on u
    (isClosed_imsSet _ ε (C.χo P H).continuous (C.χn P H).continuous) fun f => ?_
  rw [C.χo_up, C.χn_up, atlasClosedForm_q_ofSmooth, atlasClosedForm_q_ofSmooth,
    atlasClosedForm_q_ofSmooth, atlasClosedForm_ι_ofSmooth]
  exact C.dbar_split P H f

/-- **Support of the neck piece**: the coefficients of `a f` vanish off the pull-backs of
`tsupport a`. -/
theorem imsNs_supp (f : ComplexFibreLineEnergySection 𝔛 P A H) (i : 𝔛.ι) (z : ℂ)
    (hz : z ∉ regionPull 𝔛 j (tsupport C.a) i) :
    complexFibreOriginalLineCoefficient 𝔛
        (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f)) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient 𝔛
        (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsNs P H f)) i z = 0 := by
  rw [equiv_imsNs]
  exact cutSec_supp 𝔛 _ j C.a subset_rfl i z hz

end IMSCutoffs

end ArithCoh.Jorgenson.Gluing.UniformGap
