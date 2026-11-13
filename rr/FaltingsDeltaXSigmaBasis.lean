import FaltingsDeltaXSigmaSpec

/-! # D04 follow-ups: basis independence of `‖det ω_j(P_k)‖` and the d2 residue metric

* `detNormG_basis_change`: changing the basis multiplies `detNormG` by `|det (change matrix)|`.
* **`detNormXSigma_indep`**: `detNormXSigma` is the same for every orthonormal basis of
  `Γ(X_σ, Ω¹)` (a unitary change of basis has `|det| = 1`).
* **`resNorm_mul_deriv_eq_residue`**: the residue norm `‖dφ‖_G(p)` of the partition chart
  coordinate `φ` at `p` times `|(z_p ∘ φ⁻¹)′(φ p)|` is d2's `‖dz_p‖(p)` for any
  `ArakelovOmegaMetric` (in particular `ArakelovOmegaMetric.residueMetric`), i.e.
  `‖dφ‖ = ‖dz_p‖ / |dz_p/dφ|`: our Arakelov metric on `Ω¹` is d2's residue metric.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology Matrix

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas M}

theorem evalMatrix_basis_change (ω₁ ω₂ : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (P : Fin (genus S) → M) :
    evalMatrix ω₂ P = (ω₁.toMatrix ω₂)ᵀ * evalMatrix ω₁ P := by
  ext a l
  have h := congrArg (evalForm (S := S) (P l)) (ω₁.sum_repr (ω₂ a))
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [evalMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Module.Basis.toMatrix_apply]
  rw [← h]

/-- Changing the basis multiplies `‖det ω_a(P_l)‖` by `|det (change of basis)|`. -/
theorem detNormG_basis_change (ω₁ ω₂ : Module.Basis (Fin (genus S)) ℂ (holForms S))
    (G : M → M → ℝ) (P : Fin (genus S) → M) :
    detNormG ω₂ G P = ‖(ω₁.toMatrix ω₂).det‖ * detNormG ω₁ G P := by
  unfold detNormG
  rw [show (Matrix.of fun a l => evalForm (S := S) (P l) (ω₂ a)) = evalMatrix ω₂ P from rfl,
    show (Matrix.of fun a l => evalForm (S := S) (P l) (ω₁ a)) = evalMatrix ω₁ P from rfl,
    evalMatrix_basis_change ω₁ ω₂, Matrix.det_mul, Matrix.det_transpose, norm_mul, mul_assoc]

theorem basis_toMatrix_map_map {ι E F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]
    [Module ℂ E] [AddCommGroup F] [Module ℂ F] (b₀ b : Module.Basis ι ℂ E) (f : E ≃ₗ[ℂ] F) :
    (b₀.map f).toMatrix (b.map f) = b₀.toMatrix b := by
  rw [Module.Basis.toMatrix_map]
  congr 1
  funext a
  exact f.symm_apply_apply (b a)

end ArithCoh.Theta

namespace ArithCoh.Faltings.Noether

local instance faltingsDeltaXSigmaBasisTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsDeltaXSigmaBasisCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsDeltaXSigmaBasisT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P

/-- The theta-form basis given by any orthonormal basis of the energy section. -/
def xSigmaFormBasisOf
    (b : OrthonormalBasis (Fin (genus (S₀))) ℂ
      (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)) :
    Module.Basis (Fin (genus (S₀))) ℂ (holForms (S₀)) :=
  b.toBasis.map ((complexFibreHolomorphicOneFormEnergySectionOfForms C₀ σ hSmooth P).symm.trans
    (complexFibreFormsEquivPartitionHolForms C₀ σ hSmooth P))

/-- **`‖det ω_j(P_k)‖` does not depend on the orthonormal basis** (unitary change, `|det| = 1`). -/
theorem detNormXSigma_indep
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (b : OrthonormalBasis (Fin (genus (S₀))) ℂ
      (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)) :
    detNormG (xSigmaFormBasisOf C σ hSmooth P b)
        (complexFibreMultiplicativeGreen C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
          hConnected) =
      detNormXSigma C σ hSmooth P hGI hg hConnected := by
  funext Pt
  change _ = detNormG (xSigmaFormBasis C σ hSmooth P) _ Pt
  rw [detNormG_basis_change (xSigmaFormBasis C σ hSmooth P) (xSigmaFormBasisOf C σ hSmooth P b)]
  set f := (complexFibreHolomorphicOneFormEnergySectionOfForms C₀ σ hSmooth P).symm.trans
    (complexFibreFormsEquivPartitionHolForms C₀ σ hSmooth P)
  have e1 : xSigmaFormBasis C σ hSmooth P = (xSigmaONBasis C σ hSmooth P).toBasis.map f := rfl
  have e2 : xSigmaFormBasisOf C σ hSmooth P b = b.toBasis.map f := rfl
  have hT : (xSigmaFormBasis C σ hSmooth P).toMatrix (xSigmaFormBasisOf C σ hSmooth P b) =
      (xSigmaONBasis C σ hSmooth P).toBasis.toMatrix b := by
    rw [e1, e2, basis_toMatrix_map_map, OrthonormalBasis.coe_toBasis]
  have hu : ‖((xSigmaONBasis C σ hSmooth P).toBasis.toMatrix b).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary
      ((xSigmaONBasis C σ hSmooth P).toMatrix_orthonormalBasis_mem_unitary b))
  rw [hT, hu, one_mul]

/-- **Our Arakelov metric on `Ω¹` is d2's residue metric**: for every `ArakelovOmegaMetric M`
(e.g. `ArakelovOmegaMetric.residueMetric`), `‖dφ‖_G(p) · |(z_p ∘ φ⁻¹)′(φ p)| = ‖dz_p‖_M(p)`,
`φ` the chosen partition chart at `p`, `z_p` d2's canonical coordinate. -/
theorem resNorm_mul_deriv_eq_residue
    (A : ComplexFibreSmoothAreaDensity C₀ σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (Mω : ArakelovOmegaMetric C σ hSmooth P A hConnected) (p : ComplexRationalPoint C₀ σ) :
    resNorm (S := S₀) (complexFibreMultiplicativeGreen C₀ σ hSmooth P A hConnected) p *
        ‖deriv (fun w => arakelovOmegaChart C σ hSmooth p
          (((S₀).chart (atlasChartIdx (S₀) p)).symm w)) ((S₀).chart (atlasChartIdx (S₀) p) p)‖ =
      Mω.norm p (arakelovOmegaDz C σ hSmooth p) := by
  set G := complexFibreMultiplicativeGreen C₀ σ hSmooth P A hConnected
  set φ := (S₀).chart (atlasChartIdx (S₀) p)
  set ψ := arakelovOmegaChart C σ hSmooth p
  set w₀ := φ p
  have hp : p ∈ φ.source := mem_atlasChartIdx (S₀) p
  have hpψ : p ∈ ψ.source := complexFibreLineFrameChart_mem_source C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C₀ σ p)
  set T := φ.symm.trans ψ
  have hw₀t : w₀ ∈ φ.target := φ.map_source hp
  have hw₀T : w₀ ∈ T.source := by
    refine ⟨hw₀t, ?_⟩
    change φ.symm (φ p) ∈ ψ.source
    rw [φ.left_inv hp]; exact hpψ
  have hTw₀ : T w₀ = ψ p := by
    change ψ (φ.symm (φ p)) = ψ p
    rw [φ.left_inv hp]
  obtain ⟨hTa, hTsa⟩ := complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (atlasChartIdx (S₀) p).val
    (complexFibreCanonicalUnitFrameChart C₀ σ p)
  have hTd : HasDerivAt T (deriv T w₀) w₀ := (hTa w₀ hw₀T).differentiableAt.hasDerivAt
  have hT0 : deriv T w₀ ≠ 0 := by
    have hTt : T w₀ ∈ T.target := T.map_source hw₀T
    have hSd : HasDerivAt T.symm (deriv T.symm (T w₀)) (T w₀) :=
      (hTsa _ hTt).differentiableAt.hasDerivAt
    have hcomp := hSd.comp w₀ hTd
    have hid : HasDerivAt (T.symm ∘ T) 1 w₀ := by
      refine (hasDerivAt_id w₀).congr_of_eventuallyEq ?_
      filter_upwards [T.open_source.mem_nhds hw₀T] with w hw
      exact T.left_inv hw
    have := hcomp.unique hid
    intro h0; rw [h0, mul_zero] at this; exact zero_ne_one this
  -- `φ⁻¹` maps punctured neighbourhoods to punctured neighbourhoods
  have hφ : Tendsto φ.symm (𝓝[≠] w₀) (𝓝[≠] p) := by
    have h1 := φ.continuousAt_symm hw₀t
    rw [ContinuousAt, show φ.symm w₀ = p from φ.left_inv hp] at h1
    refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds hw₀t), self_mem_nhdsWithin]
      with w hw hww
    intro heq
    apply hww
    change w = w₀
    rw [← φ.right_inv hw, heq]
  have hres := (Mω.residue p).comp hφ
  have hslope : Tendsto (fun w => ‖T w - T w₀‖ / ‖w - w₀‖) (𝓝[≠] w₀) (𝓝 ‖deriv T w₀‖) := by
    have hs : Tendsto (fun w => (T w - T w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv T w₀)) := by
      simpa only [slope_fun_def_field] using hTd.tendsto_slope
    simpa only [norm_div] using hs.norm
  have hquot := hres.div hslope (norm_ne_zero_iff.2 hT0)
  have hlim : Tendsto (fun w => ‖w - w₀‖ / G p (φ.symm w)) (𝓝[≠] w₀)
      (𝓝 (Mω.norm p (arakelovOmegaDz C σ hSmooth p) / ‖deriv T w₀‖)) := by
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (T.open_source.mem_nhds hw₀T)]
      with w hww hwT
    change w ≠ w₀ at hww
    have hTw : ψ (φ.symm w) = T w := rfl
    change ‖ψ (φ.symm w) - ψ p‖ / G p (φ.symm w) / (‖T w - T w₀‖ / ‖w - w₀‖) =
      ‖w - w₀‖ / G p (φ.symm w)
    rw [hTw, ← hTw₀]
    have hn : ‖w - w₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hww)
    have hTn : ‖T w - T w₀‖ ≠ 0 := by
      refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hww (T.injOn hwT hw₀T h))
    by_cases hG0 : G p (φ.symm w) = 0
    · rw [hG0]; simp
    · field_simp
  have hR : resNorm (S := S₀) G p = Mω.norm p (arakelovOmegaDz C σ hSmooth p) / ‖deriv T w₀‖ :=
    hlim.limUnder_eq
  rw [hR]
  change _ / ‖deriv T w₀‖ * ‖deriv T w₀‖ = _
  field_simp

end ArithCoh.Faltings.Noether
