import FaltingsThetaPicDelta
import FaltingsArakelovAdmissibleOmegaFinal
import RequestProject.Theta.Surface.FaltingsDeltaBergman
import RequestProject.Theta.Surface.FaltingsDeltaGreen
import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction

/-! # D04 (M8c): the instance of d5's `FaltingsDeltaSpec` on `X_σ` at `A = μ_Ar`

Faltings p.402: `‖θ‖(P₁ + … + P_g − Q) = exp(−δ/8) ‖det ω_j(P_k)‖ Π_j G(P_j,Q) / Π_{j<k} G(P_j,P_k)`.

* `detNormXSigma`: **`‖det ω_j(P_k)‖`** for an orthonormal basis `(ω_j)` of `Γ(X_σ, Ω¹)` (the energy
  inner product `⟨ω, η⟩ = (i/2) ∫ ω ∧ η̄`) and the Arakelov metric on `Ω¹`, `‖dz‖_Ar(p) =
  lim_{q→p} |z(q) − z(p)| / G(p, q)` (residue metric of `G = G_{μ_Ar}`): concretely
  `|det (ω_j(P_l))| · Π_l ‖dz‖_Ar(P_l)`, each coefficient read in the chosen partition chart at `P_l`
  (the product does not depend on the chart).
* `xSigmaGreenKernel`: `G_A` satisfies the abstract interface `ThetaGreenKernel` of the θ lane
  whenever `A` has Bergman curvature (pole expansion in every partition chart, smoothness and
  Laplacian off the pole); `A = μ_Ar` has it (`arakelovMuAr_bergman`), via `Σ_a |ω_a|² = g μ_Ar`
  and the Gram matrix `Im Ω` of the A-normalised basis (`thetaBil_eq_sum_normSq`).
* **`faltingsDeltaSpecXSigma`**: the instance, from `NondegChainMarking.faltingsRatio_constant`.

Hypotheses: `RiemannClassical`, `RiemannVanishingMult` (classical, Props), geometric
irreducibility, `g ≥ 1`. No claim of Faltings is assumed.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta
open scoped Topology ContDiff Laplacian InnerProductSpace ComplexConjugate

namespace ArithCoh.Faltings.Noether

local instance faltingsDeltaXSigmaTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsDeltaXSigmaCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsDeltaXSigmaT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

section Generic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "S" => complexFibrePartitionHolAtlas C σ hSmooth P
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

/-! ### The Green function in the partition charts -/

/-- Off the pole, `log G_A(p, ·)` is smooth in every partition chart. -/
theorem xSigmaGreen_smooth (p : ComplexRationalPoint C σ) (k : P.frames) {z : ℂ}
    (hz : z ∈ ((S).chart k).target) (hzp : ((S).chart k).symm z ≠ p) :
    ContDiffAt ℝ ∞ (fun w => Real.log (GA p (((S).chart k).symm w))) z := by
  set φk := complexFibreLineFrameChart C σ hSmooth O k.val
  have hchart : (S).chart k = φk := rfl
  rw [hchart] at hz hzp ⊢
  obtain ⟨s, hs⟩ := complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A
    hConnected p (φk.symm z) hzp
  set f : ℂ → ℂ := complexFibreScalarInChart C σ hSmooth s.val k.val.center
  have hf : ContDiffAt ℝ ∞ f z :=
    complexFibreScalarInChart_contDiffAt C σ hSmooth s.val k.val.center z s.property hz.1
  have hc : Tendsto φk.symm (𝓝 z) (𝓝 (φk.symm z)) := (φk.symm.continuousAt hz).tendsto
  have hne : ∀ᶠ w in 𝓝 z, φk.symm w ≠ p :=
    hc.eventually (isClosed_singleton.isOpen_compl.mem_nhds hzp)
  have hgerm : ∀ᶠ w in 𝓝 z, complexFibreNormalizedLogPotential C σ hSmooth P A hConnected p
      (φk.symm w) = s.val (φk.symm w) := hs.comp_tendsto hc
  have hev : (fun w => Real.log (GA p (φk.symm w))) =ᶠ[𝓝 z]
      fun w => (-(Complex.reCLM : ℂ →L[ℝ] ℝ)) (f w) := by
    filter_upwards [hne, hgerm] with w hw hw'
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected p _ hw,
      Real.log_exp, hw']
    rfl
  exact ((-(Complex.reCLM : ℂ →L[ℝ] ℝ)).contDiff.contDiffAt.comp z hf).congr_of_eventuallyEq hev

/-- **The pole expansion in a partition chart**: `log G_A(p, z⁻¹ w) = log |w − z(p)| + s(w)` with `s`
smooth at `z(p)` (transported from the canonical chart at `p`). -/
theorem xSigmaGreen_pole (p : ComplexRationalPoint C σ) (k : P.frames)
    (hp : p ∈ ((S).chart k).source) :
    ∃ s : ℂ → ℝ, ContDiffAt ℝ ∞ s ((S).chart k p) ∧
      ∀ᶠ w in 𝓝[≠] ((S).chart k p),
        Real.log (GA p (((S).chart k).symm w)) = Real.log ‖w - (S).chart k p‖ + s w := by
  set φ := complexFibreLineFrameChart C σ hSmooth O k.val
  have hchart : (S).chart k = φ := rfl
  rw [hchart] at hp ⊢
  set ψ := complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  set T := φ.symm.trans ψ
  set w₀ := φ p
  have hpψ : p ∈ ψ.source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  have hw₀t : w₀ ∈ φ.target := φ.map_source hp
  have hw₀T : w₀ ∈ T.source := by
    refine ⟨hw₀t, ?_⟩
    change φ.symm (φ p) ∈ ψ.source
    rw [φ.left_inv hp]; exact hpψ
  have hTw₀ : T w₀ = ψ p := by
    change ψ (φ.symm (φ p)) = ψ p
    rw [φ.left_inv hp]
  obtain ⟨hTa, hTsa⟩ := complexFibreLineFrameChart_transition_analyticOnNhd_both C σ hSmooth O
    k.val (complexFibreCanonicalUnitFrameChart C σ p)
  -- `T′(w₀) ≠ 0`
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
  -- the slope `q = dslope T w₀`
  set q := dslope T w₀
  have hqa : AnalyticAt ℂ q w₀ := by
    have hd : DifferentiableOn ℂ q T.source :=
      (Complex.differentiableOn_dslope (T.open_source.mem_nhds hw₀T)).2
        hTa.differentiableOn
    exact hd.analyticAt (T.open_source.mem_nhds hw₀T)
  have hq0 : q w₀ ≠ 0 := by
    change dslope T w₀ w₀ ≠ 0
    rw [dslope_same]; exact hT0
  set R := complexFibreLogRegularPart C σ hSmooth P A hConnected p
  have hRc : ContDiffAt ℝ ∞ (fun w => (R.val (φ.symm w)).re) w₀ := by
    have h1 : ContDiffAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth R.val k.val.center) w₀ :=
      complexFibreScalarInChart_contDiffAt C σ hSmooth R.val k.val.center w₀ R.property hw₀t.1
    exact (Complex.reCLM.contDiff.contDiffAt).comp w₀ h1
  refine ⟨fun w => Real.log ‖q w‖ - (R.val (φ.symm w)).re,
    (contDiffAt_log_norm_of_analyticAt hqa hq0).sub hRc, ?_⟩
  -- the expansion
  have hTc : Tendsto T (𝓝 w₀) (𝓝 (ψ p)) := by
    have := (hTd.continuousAt).tendsto; rwa [hTw₀] at this
  have hG := hTc.eventually (complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A
    hConnected p)
  have hqne : ∀ᶠ w in 𝓝 w₀, q w ≠ 0 := hqa.continuousAt.eventually_ne hq0
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hG, nhdsWithin_le_nhds hqne,
    nhdsWithin_le_nhds (T.open_source.mem_nhds hw₀T)] with w hww hwG hwq hwT
  change w ≠ w₀ at hww
  have hψφ : ψ.symm (T w) = φ.symm w := ψ.left_inv hwT.2
  have hsub : T w - ψ p = (w - w₀) * q w := by
    rw [← hTw₀, ← sub_smul_dslope T w₀ w, smul_eq_mul]
  rw [hψφ] at hwG
  change Real.log (GA p (φ.symm w)) = _
  rw [hwG]
  change Real.log (‖T w - ψ p‖ * Real.exp (-(R.val (φ.symm w)).re)) = _
  rw [hsub, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hww))
      (norm_ne_zero_iff.2 hwq)) (Real.exp_pos _).ne',
    Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hww)) (norm_ne_zero_iff.2 hwq), Real.log_exp]
  ring

/-! ### The energy inner product is the area pairing `formInner` -/

instance xSigmaPartitionAtlasFintype : Fintype (complexFibrePartitionHolAtlas C σ hSmooth P).ι :=
  (complexFibrePartitionHolAtlas C σ hSmooth P).fintype

/-- The chart partition of the partition atlas given by the weights of `P`. -/
def xSigmaChartPartition : ChartPartition (complexFibrePartitionHolAtlas C σ hSmooth P) where
  toPartitionOfUnity :=
    { toFun := fun i => ⟨P.weight i, complexFibrePartitionWeight_continuous C σ hSmooth O P i⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i x => P.nonneg i x
      sum_eq_one' := fun x _ => by
        rw [finsum_eq_sum_of_fintype]; exact P.sum_one x
      sum_le_one' := fun x => by
        rw [finsum_eq_sum_of_fintype]
        exact (P.sum_one x).le }
  subordinate := fun i => P.support i

/-- **The energy pairing is `formInner`**: `⟨ω, ψ⟩_energy = formInner(ψ, ω)` (`(i/2)∫ ψ ∧ ω̄`). -/
theorem xSigmaPairing_eq_formInner (w₁ w₂ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreHolomorphicOneFormPairing C σ hSmooth P w₁ w₂ =
      formInner (complexFibrePartitionHolAtlas C σ hSmooth P) (xSigmaChartPartition C σ hSmooth P)
        (complexFibreFormsEquivPartitionHolForms C σ hSmooth P w₂)
        (complexFibreFormsEquivPartitionHolForms C σ hSmooth P w₁) := by
  unfold complexFibreHolomorphicOneFormPairing formInner
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmeas : MeasurableSet (((complexFibrePartitionHolAtlas C σ hSmooth P).chart i).target) :=
    ((complexFibrePartitionHolAtlas C σ hSmooth P).chart i).open_target.measurableSet
  rw [← MeasureTheory.integral_indicator hmeas]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ((complexFibrePartitionHolAtlas C σ hSmooth P).chart i).target
  · rw [Set.indicator_of_mem hz]
    simp only [complexFibreSupportedHolomorphicOneFormPairingDensity,
      complexFibrePartitionChartWeight_apply C σ hSmooth O P i hz]
    change _ = ((P.weight i ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) : ℝ) : ℂ) *
      w₂.val i.val z * conj (w₁.val i.val z)
    ring
  · rw [Set.indicator_of_notMem hz]
    simp only [complexFibreSupportedHolomorphicOneFormPairingDensity]
    rw [show complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 by
      unfold complexFibrePartitionChartWeight; exact if_neg hz]
    simp

/-! ### The Bergman form is `Σ_a |ω_a^{ON}|²` -/

variable [Nonempty (ComplexRationalPoint C σ)]

/-- The marking of `X_σ`. -/
abbrev xSigmaMarkingS :=
  xSigmaMarking (C := C) (σ := σ) (hSmooth := hSmooth) (P := P) hConnected

/-- **The coefficient check** (the θ curvature against `μ_Ar`): for every orthonormal basis `b` of
the holomorphic forms and every partition chart, `bergmanForm = Σ_a |b_a|²`. -/
theorem xSigma_bergmanForm_eq (b : OrthonormalBasis (Fin (genus (complexFibrePartitionHolAtlas C σ hSmooth P))) ℂ
      (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P))
    (k : P.frames) (z : ℂ) :
    haveI := hConnected
    (xSigmaMarkingS C σ hSmooth P hConnected).bergmanForm k z =
      ∑ a, Complex.normSq ((b a).val k.val z) := by
  haveI := hConnected
  set m := xSigmaMarkingS C σ hSmooth P hConnected
  set e := complexFibreFormsEquivPartitionHolForms C σ hSmooth P
  let v : Fin (genus (complexFibrePartitionHolAtlas C σ hSmooth P)) →
      ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P :=
    fun j => e.symm (m.normalizedBasis j)
  let φ : ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P →ₗ[ℂ] ℂ :=
    { toFun := fun w => w.val k.val z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφv : ∀ j, φ (v j) = (m.normalizedBasis j).1 k z := by
    intro j
    change (e (e.symm (m.normalizedBasis j))).1 k z = _
    rw [LinearEquiv.apply_symm_apply]
  have hsymm : ∀ j l, (m.periodMatrix j l).im = (m.periodMatrix l j).im := by
    intro j l
    rw [m.isSiegel.1.apply l j]
  have hv : ∀ j l, ⟪v j, v l⟫_ℂ = ((m.periodMatrix j l).im : ℂ) := by
    intro j l
    rw [complexFibreHolomorphicOneFormEnergySection_inner, xSigmaPairing_eq_formInner]
    change formInner _ _ (e (e.symm (m.normalizedBasis l))) (e (e.symm (m.normalizedBasis j))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      NondegChainMarking.formInner_normalizedBasis, hsymm]
  have := thetaBil_eq_sum_normSq m.periodMatrix m.isSiegel.2 b v hv hsymm φ
  simp only [hφv] at this
  exact this

/-! ### `G_A` is a θ-Green kernel when `A` has Bergman density -/

/-- **`G_A` satisfies the θ-lane interface** `ThetaGreenKernel`, if `A / V = (1/g) · bergmanForm`
in every partition chart. -/
theorem xSigmaGreenKernel
    (hA : ∀ (k : P.frames) (z : ℂ),
      A.weight k.val z / ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C σ hSmooth P A =
        haveI := hConnected
        ((genus (complexFibrePartitionHolAtlas C σ hSmooth P) : ℝ))⁻¹ *
          (xSigmaMarkingS C σ hSmooth P hConnected).bergmanForm k z) :
    haveI := hConnected
    (xSigmaMarkingS C σ hSmooth P hConnected).ThetaGreenKernel GA := by
  haveI := hConnected
  refine ⟨fun p q hqp => complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected p q hqp,
    fun p q => complexFibreMultiplicativeGreen_reciprocity C σ hSmooth P A hConnected p q,
    fun p k z hz hzp => xSigmaGreen_smooth C σ hSmooth P A hConnected p k hz hzp,
    fun p k z hz hzp => ?_, fun p k hp => xSigmaGreen_pole C σ hSmooth P A hConnected p k hp⟩
  rw [laplacian_log_multiplicativeGreen_partition C σ hSmooth P A hConnected p k hz hzp]
  have := hA k z
  rw [mul_div_assoc, this]
  ring

end Generic

/-! ### The instance at `A = μ_Ar` -/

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

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "GAr" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected

theorem xSigma_finrank_energy :
    Module.finrank ℂ (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) = genus (S₀) :=
  (complexFibreHolomorphicOneFormEnergySectionOfForms C₀ σ hSmooth P).finrank_eq.symm.trans
    (complexFibreAnalyticGenus_eq_theta_genus C₀ σ hSmooth P)

/-- An orthonormal basis of `Γ(X_σ, Ω¹)` (energy inner product), indexed by `Fin g`. -/
def xSigmaONBasis :
    OrthonormalBasis (Fin (genus (S₀))) ℂ (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P) :=
  (stdOrthonormalBasis ℂ _).reindex (finCongr (xSigma_finrank_energy C σ hSmooth P))

/-- The same basis, as theta forms of the partition atlas. -/
def xSigmaFormBasis : Module.Basis (Fin (genus (S₀))) ℂ (holForms (S₀)) :=
  (xSigmaONBasis C σ hSmooth P).toBasis.map
    ((complexFibreHolomorphicOneFormEnergySectionOfForms C₀ σ hSmooth P).symm.trans
      (complexFibreFormsEquivPartitionHolForms C₀ σ hSmooth P))

/-- **`‖det ω_j(P_k)‖` on `X_σ`** (Faltings p.402): `(ω_j)` orthonormal, `Ω¹` with the Arakelov
(residue) metric of `G_{μ_Ar}`: `|det (ω_j(P_l))| · Π_l ‖dz‖_Ar(P_l)`. -/
def detNormXSigma : (Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) → ℝ :=
  detNormG (xSigmaFormBasis C σ hSmooth P) (GAr)

/-- **`μ_Ar` is the Bergman density**: `μ_Ar / V = (1/g) · bergmanForm` (and `V = 1`). -/
theorem arakelovMuAr_bergman [Nonempty (ComplexRationalPoint C₀ σ)] (k : P.frames) (z : ℂ) :
    (arakelovMuAr C σ hSmooth hGI hg).weight k.val z /
        ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C₀ σ hSmooth P
          (arakelovMuAr C σ hSmooth hGI hg) =
      haveI := hConnected
      ((genus (S₀) : ℝ))⁻¹ * (xSigmaMarkingS C₀ σ hSmooth P hConnected).bergmanForm k z := by
  haveI := hConnected
  have hV : ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C₀ σ hSmooth P
      (arakelovMuAr C σ hSmooth hGI hg) = 1 :=
    arakelovArakelovArea_real_univ C σ hSmooth P _
  rw [hV, div_one, xSigma_bergmanForm_eq C₀ σ hSmooth P hConnected (xSigmaONBasis C σ hSmooth P)]
  have hw := complexFibreArakelovAreaWeight_eq_basis C₀ σ hSmooth P (xSigmaONBasis C σ hSmooth P)
    k.val z
  have hgen : (complexFibreAnalyticGenus C₀ σ hSmooth : ℝ) = (genus (S₀) : ℝ) := by
    exact_mod_cast complexFibreAnalyticGenus_eq_theta_genus C₀ σ hSmooth P
  rw [hgen] at hw
  exact hw

/-- **D04: the instance of d5's `FaltingsDeltaSpec` on `X_σ` at `A = μ_Ar`** (Faltings p.402),
from the classical inputs `RiemannClassical` and `RiemannVanishingMult` only. -/
def faltingsDeltaSpecXSigma [Nonempty (ComplexRationalPoint C₀ σ)] {p₀ : ComplexRationalPoint C₀ σ}
    (h : haveI := hConnected; (xSigmaMarkingD C₀ σ hSmooth P hConnected).RiemannClassical p₀)
    (hV : haveI := hConnected; NondegChainMarking.RiemannVanishingMult h) :
    FaltingsDeltaSpec C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg) hConnected (genus (S₀))
      (xSigmaThetaNormPic C₀ σ hSmooth P hConnected h) (detNormXSigma C σ hSmooth P hGI hg hConnected) := by
  haveI := hConnected
  have hgS : 0 < genus (S₀) := by
    rw [← complexFibreAnalyticGenus_eq_theta_genus C₀ σ hSmooth P]; exact hg
  have hG := xSigmaGreenKernel C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg) hConnected
    (arakelovMuAr_bergman C σ hSmooth P hGI hg hConnected)
  have H := NondegChainMarking.faltingsRatio_constant h hV hG hgS (xSigmaFormBasis C σ hSmooth P)
  have hdetpos : ∀ Pt, (evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt).det ≠ 0 →
      0 < detNormXSigma C σ hSmooth P hGI hg hConnected Pt := fun Pt hd =>
    mul_pos (norm_pos_iff.2 hd) (Finset.prod_pos fun l _ => hG.resNorm_pos _)
  refine ⟨-8 * Real.log H.choose, ?_, fun Pt Q hgen => ?_⟩
  · obtain ⟨P₀, Q₀, hgood, hQ₀, hθ⟩ := H.choose_spec.2.1
    exact ⟨P₀, Q₀, hθ, hdetpos P₀ hgood.2.1, hgood.1, hQ₀⟩
  · obtain ⟨hθ, hdet, hinj, hQ⟩ := hgen
    have hdet0 : (evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt).det ≠ 0 := by
      intro h0
      have : detNormXSigma C σ hSmooth P hGI hg hConnected Pt = 0 := by
        unfold detNormXSigma detNormG
        rw [show (Matrix.of fun a l => evalForm (S := S₀) (Pt l)
          (xSigmaFormBasis C σ hSmooth P a)) = evalMatrix (xSigmaFormBasis C σ hSmooth P) Pt
          from rfl, h0, norm_zero, zero_mul]
      linarith
    have hgood : NondegChainMarking.GoodConfig h (xSigmaFormBasis C σ hSmooth P) Pt :=
      ⟨hinj, hdet0, Q, hθ.ne'⟩
    have hc := H.choose_spec.2.2 Pt Q hgood hQ
    have hcpos := H.choose_spec.1
    have hexp : Real.exp (-(-8 * Real.log H.choose) / 8) = H.choose := by
      rw [show -(-8 * Real.log H.choose) / 8 = Real.log H.choose by ring, Real.exp_log hcpos]
    rw [hexp]
    have hGq : 0 < ∏ j, GAr (Pt j) Q :=
      Finset.prod_pos fun j _ => hG.pos _ _ (hQ j)
    have hpair : 0 < pairProd (GAr) Pt := Finset.prod_pos fun j _ => Finset.prod_pos fun l hl =>
      hG.pos _ _ fun hh => (ne_of_gt (Finset.mem_Ioi.1 hl)) (hinj hh)
    unfold faltingsDeltaRatio
    rw [← hc]
    unfold NondegChainMarking.faltingsRatio
    have e : xSigmaThetaNormPic C₀ σ hSmooth P hConnected h Pt Q =
        NondegChainMarking.thetaNormPic h Pt Q := rfl
    have hdn : 0 < detNormG (xSigmaFormBasis C σ hSmooth P) (GAr) Pt := hdetpos Pt hdet0
    rw [e]
    simp only [detNormXSigma, pairProd] at hpair hdn ⊢
    field_simp

end MuAr

end ArithCoh.Faltings.Noether
