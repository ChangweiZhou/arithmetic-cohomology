module

public import RequestProject.Jorgenson.Gluing.CappedHSCut
public import RequestProject.Jorgenson.Gluing.CappedHSProfile

/-!
# Two-sided free-end lower bound at a cut circle with a flat collar (B6 / T2)

Let `F = atlasClosedForm 𝔛 Pt Ar Hm γ hγ` be any AtlasPort closed form with boundary space
`TwoCircleTraceSpace`, whose `i`-th trace component is the circle trace at `|z| = r₀` of a flat
collar `C` (`hγi`). For `C.lo < a < r₀ < b < C.hi`, the energy of `F` dominates the energies of
the inner collar `[a, r₀]` and the outer collar `[r₀, b]` (`fc_two_collars_le`), each bounded
below by the one-sided free-end calibrations (`collar_lower_snd`, `collar_lower_fst`):

* `fc_qt_lower`: `π/2 · (lowR κ ν ℓ₋ + lowL κ ν ℓ₊) · ⟪b_{(i,n,r)}, γ u⟫² / w ≤ q_μ(u, u)`;
* `fc_R_lower`: `π/2 · (lowR + lowL) / w ≤ ⟪R(μ) b_{(i,n,r)}, b_{(i,n,r)}⟫`,

`ℓ₋ = log (r₀/a)`, `ℓ₊ = log (b/r₀)`, `ν = n + ½`, `κ = √(ν² + 4μ)`, `w = max 1 |ν|`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (C : FlatCollar Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] TwoCircleTraceSpace)
  (hγ : Function.Surjective γ)
variable {a r₀ b : ℝ} (ha : C.lo < a) (har : a < r₀) (hrb : r₀ < b) (hb : b < C.hi)

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Inner + outer collar energies ≤ total energy**, on smooth sections. -/
theorem fc_two_collars_le_graph (u : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    qVa (1 / 2) (Real.log (r₀ / a)) (fcRestr C Pt ha har (hrb.trans hb) (gReal Pt u))
        (fcRestr C Pt ha har (hrb.trans hb) (gReal Pt u)) +
      qVa (1 / 2) (Real.log (b / r₀)) (fcRestr C Pt (ha.trans har) hrb hb (gReal Pt u))
        (fcRestr C Pt (ha.trans har) hrb hb (gReal Pt u)) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt u) (gReal Pt u) ∧
    mVa (1 / 2) (Real.log (r₀ / a)) (fcRestr C Pt ha har (hrb.trans hb) (gReal Pt u))
        (fcRestr C Pt ha har (hrb.trans hb) (gReal Pt u)) +
      mVa (1 / 2) (Real.log (b / r₀)) (fcRestr C Pt (ha.trans har) hrb hb (gReal Pt u))
        (fcRestr C Pt (ha.trans har) hrb hb (gReal Pt u)) ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι (gReal Pt u)‖ ^ 2 := by
  have hab : a < b := har.trans hrb
  have hsub := fc_annRegion_subset C ha hab hb
  have hcsub := fc_closedAnnRegion_subset C ha hab hb
  have hq : ∫ z, (annRegion a b).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j) z ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt u) (gReal Pt u) :=
    (integral_region_dbarDensity_le Pt _ _ _ (measurableSet_annRegion a b) hsub).trans
      (le_of_eq (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u).symm)
  have hm : ∫ z, (annRegion a b).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j) z ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι (gReal Pt u)‖ ^ 2 :=
    (integral_region_scalarDensity_le Pt _ _ _ _ (measurableSet_annRegion a b) hsub).trans
      (le_of_eq (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u).symm)
  have sq := integral_annRegion_split har.le le_rfl hrb.le
    ((complexFibreLineDbarEnergyDensity_continuousOn _ Hm
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j).mono hcsub)
  have sm := integral_annRegion_split har.le le_rfl hrb.le
    ((complexFibreLineScalarEnergyDensity_continuousOn _ Ar Hm
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) C.j).mono hcsub)
  simp only [annRegion_self, Set.indicator_empty, integral_zero, add_zero] at sq sm
  have q1 := fcRestr_graph_q_eq C Pt ha har (hrb.trans hb) u
  have q2 := fcRestr_graph_q_eq C Pt (ha.trans har) hrb hb u
  have m1 := fcRestr_graph_m_eq C Pt ha har (hrb.trans hb) u
  have m2 := fcRestr_graph_m_eq C Pt (ha.trans har) hrb hb u
  constructor
  · rw [q1, q2]; linarith
  · rw [m1, m2]; linarith

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Inner + outer collar energies ≤ total energy**, on the completed graph. -/
theorem fc_two_collars_le (u) :
    qVa (1 / 2) (Real.log (r₀ / a)) (fcRestr C Pt ha har (hrb.trans hb) u)
        (fcRestr C Pt ha har (hrb.trans hb) u) +
      qVa (1 / 2) (Real.log (b / r₀)) (fcRestr C Pt (ha.trans har) hrb hb u)
        (fcRestr C Pt (ha.trans har) hrb hb u) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q u u ∧
    mVa (1 / 2) (Real.log (r₀ / a)) (fcRestr C Pt ha har (hrb.trans hb) u)
        (fcRestr C Pt ha har (hrb.trans hb) u) +
      mVa (1 / 2) (Real.log (b / r₀)) (fcRestr C Pt (ha.trans har) hrb hb u)
        (fcRestr C Pt (ha.trans har) hrb hb u) ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι u‖ ^ 2 := by
  set ρ1 := fcRestr C Pt ha har (hrb.trans hb)
  set ρ2 := fcRestr C Pt (ha.trans har) hrb hb
  set F := atlasClosedForm 𝔛 Pt Ar Hm γ hγ
  have cd : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (Q : W →L[ℝ] W →L[ℝ] ℝ) (ρ : E →L[ℝ] W), Continuous fun u => Q (ρ u) (ρ u) :=
    fun Q ρ => (continuous_diag_clm Q).comp ρ.continuous
  refine (gReal_denseRange Pt).induction_on u
    ((isClosed_le ((cd _ ρ1).add (cd _ ρ2)) (continuous_diag_clm F.q)).inter
      (isClosed_le ((cd _ ρ1).add (cd _ ρ2)) (F.ι.continuous.norm.pow 2)))
    fun f => fc_two_collars_le_graph C Pt γ hγ ha har hrb hb f

theorem inner_twoVec_congr {φ ψ : TwoCircleTraceSpace} {i j : Fin 2} (h : twoComp i φ = twoComp j ψ)
    (n : ℤ) (r : Bool) : ⟪twoVec (i, n, r), φ⟫_ℝ = ⟪twoVec (j, n, r), ψ⟫_ℝ := by
  rw [inner_twoVec, inner_twoVec]
  exact congrArg (fun x : CircleTraceSpace => coordOf r (Realify.down x n)) h

theorem twoComp_one (φ : TwoCircleTraceSpace) : twoComp 1 φ = φ.snd := by
  simp [twoComp]

theorem twoComp_zero (φ : TwoCircleTraceSpace) : twoComp 0 φ = φ.fst := by
  simp [twoComp]

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Two-sided free-end lower bound** for the closed form at the circle `|z| = r₀`. -/
theorem fc_qt_lower (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u)
    {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool) (u) :
    π / 2 * (lowR (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2) (Real.log (r₀ / a)) +
        lowL (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2) (Real.log (b / r₀))) *
        (⟪twoVec (i, n, r), γ u⟫_ℝ ^ 2 / traceWeight ((n : ℝ) + 1 / 2)) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).qt μ u u := by
  have hL1 : 0 < Real.log (r₀ / a) := fc_length_pos C ha har
  have hL2 : 0 < Real.log (b / r₀) := fc_length_pos C (ha.trans har) hrb
  obtain ⟨cq, cm⟩ := fc_two_collars_le C Pt γ hγ ha har hrb hb u
  have l1 := collar_lower_snd (τ := 1 / 2) hL1 hμ n r (fcRestr C Pt ha har (hrb.trans hb) u)
  have l2 := collar_lower_fst (τ := 1 / 2) hL2 hμ n r (fcRestr C Pt (ha.trans har) hrb hb u)
  have e1 : ⟪twoVec (1, n, r), γVa (1 / 2) (Real.log (r₀ / a))
      (fcRestr C Pt ha har (hrb.trans hb) u)⟫_ℝ = ⟪twoVec (i, n, r), γ u⟫_ℝ := by
    refine inner_twoVec_congr ?_ n r
    rw [twoComp_one, fcRestr_γ_snd, hγi]
  have e2 : ⟪twoVec (0, n, r), γVa (1 / 2) (Real.log (b / r₀))
      (fcRestr C Pt (ha.trans har) hrb hb u)⟫_ℝ = ⟪twoVec (i, n, r), γ u⟫_ℝ := by
    refine inner_twoVec_congr ?_ n r
    rw [twoComp_zero, fcRestr_γ_fst, hγi]
  rw [e1] at l1
  rw [e2] at l2
  rw [ClosedForm.qt_apply, real_inner_self_eq_norm_sq]
  have hq1 : 0 ≤ mVa (1 / 2) (Real.log (r₀ / a)) (fcRestr C Pt ha har (hrb.trans hb) u)
      (fcRestr C Pt ha har (hrb.trans hb) u) := by rw [mVa_apply]; exact real_inner_self_nonneg
  have hq2 : 0 ≤ mVa (1 / 2) (Real.log (b / r₀)) (fcRestr C Pt (ha.trans har) hrb hb u)
      (fcRestr C Pt (ha.trans har) hrb hb u) := by rw [mVa_apply]; exact real_inner_self_nonneg
  have hm' := mul_le_mul_of_nonneg_left cm hμ.le
  nlinarith

include ha har hrb hb in
set_option maxHeartbeats 2000000 in
/-- **Two-sided lower bound for the DtN diagonal** at the circle `|z| = r₀`. -/
theorem fc_R_lower (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u)
    {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool) :
    π / 2 * (lowR (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2) (Real.log (r₀ / a)) +
        lowL (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2) (Real.log (b / r₀))) /
        traceWeight ((n : ℝ) + 1 / 2) ≤
      ⟪(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R μ (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ := by
  rw [ClosedForm.inner_R _ hμ]
  have h := fc_qt_lower C Pt γ hγ ha har hrb hb i hγi hμ n r
    ((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).E μ (twoVec (i, n, r)))
  have hE : γ ((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).E μ (twoVec (i, n, r))) = twoVec (i, n, r) :=
    ClosedForm.γ_E (atlasClosedForm 𝔛 Pt Ar Hm γ hγ) hμ (twoVec (i, n, r))
  rw [hE, inner_twoVec_self] at h
  refine le_trans (le_of_eq ?_) h
  ring

end ArithCoh.Jorgenson.Gluing.CappedHS
