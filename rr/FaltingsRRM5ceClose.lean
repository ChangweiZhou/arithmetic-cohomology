import FaltingsRRM5ceCanonical
import FaltingsArakelovAdmissibleOmegaFinal
import FaltingsArakelovPrincipalLocal
import FaltingsRRActualCanonicalDegree

/-! # M5ce-close: `ArakelovOmegaLogRatioConstant` from admissibility (at `A = μ_Ar`)

The Green-vs-residue log ratio `actualRROmegaGreenResidueLogRatio` of
rr/FaltingsRRHorizontalTraceRestrictionIntersection.lean is the value at a horizontal support
point of ONE global function `m5ceLogRatio w : X_w → ℝ`
(`m5ce_actualLogRatio_eq`): the log of the ratio, at `q`, of the Green metric of
`O(omega_rel)` (the public `actualRRFiniteSheafListPointNorm`, times `exp(-omega_rel_w)`),
transported to `ω` by `eOmega`, and the residue metric `arakelovOmegaResidueNorm` of `ω`.

* `m5ce_logRatio_eq_frame`: on the cotangent frame domain `U_c`,
  `m5ceLogRatio w = log ‖eOmega⁻¹ dz_c‖_Green − log ‖dz_c‖_res` (two homogeneous metrics on the
  same complex line; `dz_c(q) ≠ 0` by the proved frame–chart compatibility).
* `m5ce_weak_of_local`: on `X_σ`, a continuous `u` that is weakly harmonic on a neighbourhood of
  every point is weakly harmonic (smooth partition of unity on a finite subcover).
* `arakelovOmegaLogRatioConstant_of_admissible` (any `A`): from `OmegaAdmissible` of the residue
  metric, continuity of its frame log-norms, the two named Green Props below, and
  `deg(omega_rel_K) = 2g − 2`, the log ratio is the constant `m5ceLogRatioMean w`
  (`RR.arakelovWeakHarmonic_eq_mean` with empty exceptional set).
* `arakelovOmegaLogRatioConstant_muAr` (`A = μ_Ar`): `OmegaAdmissible` is
  `arakelovOmegaResidueMetric_omegaAdmissible_final` (GI, `g ≥ 1`, `ArakelovGreenBergmanIdentity`,
  `ArakelovGagaH1UnitFinrank`), continuity of the residue frame log-norms is derived from
  `arakelovOmegaResidue_chart_laplacian`, and `deg(omega_rel_K) = 2g − 2` is
  `actualRRCanonicalDegree_from_existingS3B`.
* `actualRRLineBundleCanonicalPairing_eq_pair_muAr`: `κ_ω(D) = (D, K̂)` at `μ_Ar`.

## Named Props (NOT proved here)

* `ArakelovOmegaRelGreenAdmissible`: in every frame `eOmega⁻¹(dz_c)` of `O(omega_rel)` on `U_c`,
  the Green metric has `c₁ = deg(omega_rel_K) · μ_A / V` weakly (d6 `ArakelovAdmissibleOn`).
* `ArakelovOmegaRelGreenContinuous`: those Green frame log-norms are continuous on `U_c`
  (including at the support points of `omega_rel`, where the datum uses the selected support
  coordinate and the regularized pole coefficient).
Both are statements about the Green metric of `O(omega_rel)` alone (the residue metric does not
occur in them). They are the `O(D)` analogue of M5b's `ArakelovPrincipalLogAbsCurrent` /
`ArakelovPrincipalLogAbsContinuous` (Poincaré–Lelong and continuity for the algebraic local
frames read through the private point datum). -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators TensorProduct Topology ContDiff Manifold
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Generic pieces -/

/-- `coreNorm` of the weighted Hermitian core. -/
theorem m5ce_coreNorm_weighted {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (c : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ) (H : ℝ) (hH : 0 < H)
    (x : GeometricComplexPointFibre F p) :
    coreNorm (geometricFibreWeightedHermitianCore F p c H hH) x = ‖c x‖ / H :=
  geometricFibreWeightedHermitianCore_norm F p c H hH x

/-- The log ratio of two homogeneous positive metrics on the same complex line does not depend
on the (nonzero) vector. -/
theorem m5ce_log_ratio_transport {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (θ : W ≃ₗ[ℂ] ℂ) (e : V ≃ₗ[ℂ] W) (NG : V → ℝ) (NR : W → ℝ)
    (hG : ∀ (a : ℂ) v, NG (a • v) = ‖a‖ * NG v) (hR : ∀ (a : ℂ) x, NR (a • x) = ‖a‖ * NR x)
    (hGp : ∀ v, v ≠ 0 → 0 < NG v) (hRp : ∀ x, x ≠ 0 → 0 < NR x)
    (v : V) (hv : v ≠ 0) (x : W) (hx : x ≠ 0) :
    Real.log (NG v) - Real.log (NR (e v)) = Real.log (NG (e.symm x)) - Real.log (NR x) := by
  have hev : e v ≠ 0 := e.map_ne_zero_iff.mpr hv
  have hθ : θ (e v) ≠ 0 := θ.map_ne_zero_iff.mpr hev
  set a : ℂ := θ x / θ (e v) with ha
  have hxa : x = a • e v := θ.injective (by rw [map_smul, smul_eq_mul, ha, div_mul_cancel₀ _ hθ])
  have ha0 : a ≠ 0 := by
    intro h0
    apply hx
    rw [hxa, h0, zero_smul]
  have hsymm : e.symm x = a • v := by rw [hxa, map_smul, e.symm_apply_apply]
  rw [hsymm, hxa, hG, hR, Real.log_mul (norm_ne_zero_iff.mpr ha0) (hGp v hv).ne',
    Real.log_mul (norm_ne_zero_iff.mpr ha0) (hRp _ hev).ne']
  ring

/-! ### Single fibre: local weak harmonicity glues -/

section OneFibre
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceCloseOneTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance m5ceCloseOneMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- **Local ⇒ global weak harmonicity.** A continuous `u` with `∫ u Δ_F φ = 0` for every smooth
`φ` supported in `U c` (open, `c ∈ U c`) has `∫ u Δ_F φ = 0` for every smooth `φ`. -/
theorem m5ce_weak_of_local (u : ComplexRationalPoint C σ → ℝ) (hu : Continuous u)
    (U : ComplexRationalPoint C σ → Set (ComplexRationalPoint C σ))
    (hUo : ∀ c, IsOpen (U c)) (hcU : ∀ c, c ∈ U c)
    (hloc : ∀ c (φ : complexFibreSmoothScalarSubmodule C σ hSmooth), tsupport φ.val ⊆ U c →
      ∫ q, ((u q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A φ).val q
        ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A = 0)
    (φ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∫ q, ((u q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A φ).val q
      ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A = 0 := by
  letI := complexFibreChartedSpace C σ hSmooth
  haveI : CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hcU x⟩)
  let V : t → Opens (ComplexRationalPoint C σ) := fun i => ⟨U i.1, hUo i.1⟩
  have hV : (⨆ i, V i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨c, hc⟩, hxc⟩
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C σ hSmooth V hV
  let ψ : t → complexFibreSmoothScalarSubmodule C σ hSmooth := fun i =>
    ⟨fun q => ρ i q • φ.val q, ρ.contMDiff_smul fun x _ => φ.property.contMDiffAt⟩
  have hsum : (∑ i, ψ i) = φ := by
    apply Subtype.ext
    funext q
    rw [Submodule.coe_sum, Finset.sum_apply]
    change ∑ i, ρ i q • φ.val q = φ.val q
    rw [← Finset.sum_smul]
    have h1 := ρ.sum_eq_one (Set.mem_univ q)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, one_smul]
  let L : complexFibreSmoothScalarSubmodule C σ hSmooth →+
      complexFibreSmoothScalarSubmodule C σ hSmooth :=
    AddMonoidHom.mk' (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A)
      (complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A)
  have hLs : complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A (∑ i, ψ i) =
      ∑ i, complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A (ψ i) :=
    map_sum L ψ Finset.univ
  rw [hsum] at hLs
  have hL : (fun q => ((u q : ℝ) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A φ).val q) =
      fun q => ∑ i, ((u q : ℝ) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A (ψ i)).val q := by
    funext q
    rw [hLs, Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum]
  rw [hL, integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => hloc i.1 (ψ i) ?_
    exact (tsupport_smul_subset_left _ _).trans (hρ i)
  · intro i _
    exact complexFibreGlobalAreaMeasure_integrable C σ hSmooth _ P A _
      ((Complex.continuous_ofReal.comp hu).mul (complexFibreSmoothScalar_continuous C σ hSmooth _))

end OneFibre

/-! ### The M5ce data -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceCloseTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance m5ceCloseMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

/-- The Green metric of `O(omega_rel)` at `q`, with its infinite part `exp(omega_rel_w)`:
`exp(-omega_rel_w)` times the public finite-list Green point norm. -/
def m5ceGreenNorm (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (RR.divisorSheaf C₀ hregular hdim omega_rel)) q.val) : ℝ :=
  Real.exp (-(omega_rel.2 w)) *
    actualRRFiniteSheafListPointNorm C₀ hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) omega_rel.1 omega_rel.1.support.toList q v

/-- The point-fibre map `O(omega_rel)_q ≅ ω_q` induced by `eOmega`. -/
def m5ceOmegaFibreEquiv (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (RR.divisorSheaf C₀ hregular hdim omega_rel)) q.val ≃ₗ[ℂ]
    GeometricComplexPointFibre (complexLine C₀ w.embedding (omegaAdj C)) q.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso
      ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso eOmega))).toLinearEquiv

/-- The Green coordinate of the private datum of `O(omega_rel)` at `q`. -/
abbrev m5ceGreenCoordinate (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (RR.divisorSheaf C₀ hregular hdim omega_rel)) q.val ≃ₗ[ℂ] ℂ :=
  RR.PointGreenDatum.coordinate C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) omega_rel.1 omega_rel.1.support.toList q)

/-- The Green coefficient of the private datum of `O(omega_rel)` at `q`. -/
abbrev m5ceGreenCoefficient (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) : ℝ :=
  RR.PointGreenDatum.coefficient C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) omega_rel.1 omega_rel.1.support.toList q)

/-- **The global log ratio** on `X_w`: Green metric of `O(omega_rel)` (through `eOmega`) over
the residue metric of `ω`, evaluated at the Green coordinate unit. -/
def m5ceLogRatio (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) : ℝ :=
  Real.log (m5ceGreenNorm C hregular hdim hSmooth P A hConnected omega_rel w q
      ((m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q).symm 1)) -
    Real.log (arakelovOmegaResidueNorm C w.embedding hSmooth (P w) (A w) (hConnected w) q
      (m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q
        ((m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q).symm 1)))

/-- Its mean `V⁻¹ ∫ u dμ_A`: the constant `c_w`. -/
def m5ceLogRatioMean (w : InfinitePlace K) : ℝ :=
  (Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ)⁻¹ *
    ∫ q, m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w q
      ∂complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)

/-- The Green log-norm of the frame `eOmega⁻¹(dz_c)` of `O(omega_rel)` on the frame domain of `c`. -/
def m5ceGreenFrameLogNorm (w : InfinitePlace K) (c q : ComplexRationalPoint C₀ w.embedding) : ℝ :=
  if h : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c then
    Real.log (m5ceGreenNorm C hregular hdim hSmooth P A hConnected omega_rel w q
      ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).symm
        (arakelovOmegaFrameDifferential C w.embedding hSmooth c q h)))
  else 0

/-- **Named Prop (NOT proved): admissibility of the Green metric of `O(omega_rel)`.** In every
frame `eOmega⁻¹(dz_c)` on the frame domain `U_c`, `c₁ = deg(omega_rel_K) · μ_A / V` weakly. -/
def ArakelovOmegaRelGreenAdmissible : Prop :=
  ∀ (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding),
    ArakelovAdmissibleOn C₀ w.embedding hSmooth (P w) (A w)
      {q : ComplexRationalPoint C₀ w.embedding |
        q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c}
      (m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c)
      ((∑ p ∈ omega_rel.1.support, (omega_rel.1 p : ℝ) * RR.primeGenericDegree C₀ hregular hdim p) *
        Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ)

/-- **Named Prop (NOT proved): continuity of the Green frame log-norms** on their domains. -/
def ArakelovOmegaRelGreenContinuous : Prop :=
  ∀ (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding),
    ContinuousOn (m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c)
      {q : ComplexRationalPoint C₀ w.embedding |
        q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c}

/-! ### The log ratio is a value of the global function -/

/-- The public finite-list Green norm in coordinates. -/
theorem m5ce_greenListNorm_eq (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (RR.divisorSheaf C₀ hregular hdim omega_rel)) q.val) :
    actualRRFiniteSheafListPointNorm C₀ hregular hdim w.embedding hSmooth (P w) (A w)
        (hConnected w) omega_rel.1 omega_rel.1.support.toList q v =
      ‖m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q v‖ /
        m5ceGreenCoefficient C hregular hdim hSmooth P A hConnected omega_rel w q := by
  unfold actualRRFiniteSheafListPointNorm actualRRFiniteSheafListPointCore
  apply m5ce_coreNorm_weighted

/-- The literal body of `actualRROmegaGreenResidueLogRatio` at an arbitrary point. -/
theorem m5ce_body_eq (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding)
    (hH : 0 < Real.exp (omega_rel.2 w) *
      m5ceGreenCoefficient C hregular hdim hSmooth P A hConnected omega_rel w q) :
    Real.log (coreNorm (geometricFibreWeightedHermitianCore
        ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
          (RR.divisorSheaf C₀ hregular hdim omega_rel)) q.val
        (m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q)
        (Real.exp (omega_rel.2 w) *
          m5ceGreenCoefficient C hregular hdim hSmooth P A hConnected omega_rel w q) hH)
        ((m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q).symm 1)) -
      Real.log (coreNorm (arakelovOmegaResidueCore C w.embedding hSmooth (P w) (A w)
          (hConnected w) q)
        (m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q
          ((m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q).symm 1))) =
    m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w q := by
  unfold m5ceLogRatio m5ceGreenNorm
  rw [m5ce_coreNorm_weighted, m5ce_greenListNorm_eq, Real.exp_neg]
  congr 2
  · ring

/-- The Green coefficient is positive. -/
theorem m5ce_greenCoefficient_pos (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) :
    0 < m5ceGreenCoefficient C hregular hdim hSmooth P A hConnected omega_rel w q := by
  have hv : (m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q).symm 1 ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).mpr one_ne_zero
  have h := actualRRFiniteSheafListPointNorm_pos C₀ hregular hdim w.embedding hSmooth (P w) (A w)
    (hConnected w) omega_rel.1 omega_rel.1.support.toList q _ hv
  rw [m5ce_greenListNorm_eq, LinearEquiv.apply_symm_apply, norm_one] at h
  exact one_div_pos.mp h

omit [IsIntegral C.X] in
/-- `dz_c(q) ≠ 0` (from the proved frame–chart compatibility). -/
theorem m5ce_frameDifferential_ne_zero (w : InfinitePlace K)
    (c q : ComplexRationalPoint C₀ w.embedding)
    (h : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c) :
    arakelovOmegaFrameDifferential C w.embedding hSmooth c q h ≠ 0 := by
  intro h0
  obtain ⟨b, -, hb0, hev⟩ := arakelovOmegaFrameChartCompatible_holds C w.embedding hSmooth c q h
  have hq := hev.self_of_nhds h
  have ha : arakelovOmegaFrameCoefficient C w.embedding hSmooth c q h = 0 := by
    unfold arakelovOmegaFrameCoefficient
    rw [h0, map_zero]
  rw [ha, zero_mul] at hq
  exact hb0 hq.symm

/-- **On the frame domain of `c`**, the global log ratio is the Green frame log-norm minus the
residue frame log-norm. -/
theorem m5ce_logRatio_eq_frame (w : InfinitePlace K) (c q : ComplexRationalPoint C₀ w.embedding)
    (h : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c) :
    m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w q =
      m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q -
        (ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
          (hConnected w)).frameLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) c q := by
  unfold m5ceGreenFrameLogNorm ArakelovOmegaMetric.frameLogNorm
  rw [dif_pos h, dif_pos h]
  unfold m5ceLogRatio
  exact m5ce_log_ratio_transport (arakelovOmegaPointCoordinate C w.embedding hSmooth q)
    (m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q)
    (m5ceGreenNorm C hregular hdim hSmooth P A hConnected omega_rel w q)
    (arakelovOmegaResidueNorm C w.embedding hSmooth (P w) (A w) (hConnected w) q)
    (fun a v => by
      unfold m5ceGreenNorm
      rw [actualRRFiniteSheafListPointNorm_smul]
      ring)
    (fun a x => (ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
      (hConnected w)).norm_smul q a x)
    (fun v hv => mul_pos (Real.exp_pos _) (actualRRFiniteSheafListPointNorm_pos C₀ hregular hdim
      w.embedding hSmooth (P w) (A w) (hConnected w) omega_rel.1 omega_rel.1.support.toList q v hv))
    (fun x hx => (ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
      (hConnected w)).norm_pos q x hx)
    _ ((LinearEquiv.map_ne_zero_iff _).mpr one_ne_zero) _
    (m5ce_frameDifferential_ne_zero C hSmooth w c q h)

/-- **Continuity of the global log ratio**, from continuity of both frame log-norms. -/
theorem m5ce_logRatio_continuous
    (hRc : ∀ (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding),
      ContinuousOn ((ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
          (hConnected w)).frameLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) c)
        {q : ComplexRationalPoint C₀ w.embedding |
          q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c})
    (hGc : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (w : InfinitePlace K) :
    Continuous (m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hUo : IsOpen {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth x} :=
    complexRationalPoint_isOpen_preimage_open C₀ w.embedding (cotangentFrameDom C₀ w.embedding hSmooth x)
  have hx : x.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth x :=
    cotangentFrameDom_mem C₀ w.embedding hSmooth x
  have h1 := ((hGc w x).sub (hRc w x)).continuousAt (hUo.mem_nhds hx)
  refine h1.congr ?_
  filter_upwards [hUo.mem_nhds hx] with q hq
  exact (m5ce_logRatio_eq_frame C hregular hdim hSmooth P A hConnected omega_rel eOmega w x q hq).symm

/-- **Local weak harmonicity**: on the frame domain of `c`, `Δ_F (log ratio) = deg − (2g − 2) = 0`
weakly. -/
theorem m5ce_logRatio_weak_local
    (hR : ∀ w : InfinitePlace K, (ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
      (hConnected w)).OmegaAdmissible)
    (hRc : ∀ (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding),
      ContinuousOn ((ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
          (hConnected w)).frameLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) c)
        {q : ComplexRationalPoint C₀ w.embedding |
          q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c})
    (hG : ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hGc : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hdeg : (∑ p ∈ omega_rel.1.support, (omega_rel.1 p : ℝ) * RR.primeGenericDegree C₀ hregular hdim p) =
      2 * (ArakelovOmegaMetric.genus C : ℝ) - 2)
    (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding)
    (φ : complexFibreSmoothScalarSubmodule C₀ w.embedding hSmooth)
    (hφ : tsupport φ.val ⊆ {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c}) :
    ∫ q, ((m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w q : ℝ) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w) φ).val q
      ∂complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w) = 0 := by
  set u := m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w with hudef
  set ℓG := m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c
  set ℓR := (ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
          (hConnected w)).frameLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) c
  set LF := complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w)
  obtain ⟨hiG, heG⟩ := hG w c φ hφ
  have heR := hR w c φ hφ
  change (∫ q, ((ℓR q : ℝ) : ℂ) * (LF φ).val q ∂_) = _ at heR
  have hu : Continuous u :=
    m5ce_logRatio_continuous C hregular hdim hSmooth P A hConnected omega_rel eOmega hRc hGc w
  have hiu : Integrable (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q)
      (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) :=
    complexFibreGlobalAreaMeasure_integrable C₀ w.embedding hSmooth _ (P w) (A w) _
      ((Complex.continuous_ofReal.comp hu).mul
        (complexFibreSmoothScalar_continuous C₀ w.embedding hSmooth _))
  have hfun : (fun q => ((ℓR q : ℝ) : ℂ) * (LF φ).val q) =
      fun q => ((ℓG q : ℝ) : ℂ) * (LF φ).val q - ((u q : ℝ) : ℂ) * (LF φ).val q := by
    funext q
    by_cases hq : q ∈ tsupport φ.val
    · rw [hudef, m5ce_logRatio_eq_frame C hregular hdim hSmooth P A hConnected omega_rel eOmega
        w c q (hφ hq)]
      push_cast
      ring
    · rw [arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport φ q hq]
      ring
  rw [hfun, integral_sub hiG hiu, heG] at heR
  have hV : Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ ≠ 0 :=
    complexFibreGlobalAreaMeasure_real_univ_ne_zero C₀ w.embedding hSmooth _ (P w) (A w) c
  rw [mul_div_assoc, div_self hV, mul_one, hdeg] at heR
  push_cast at heR
  linear_combination -heR

/-- **M5ce-close (any area density)**: the log ratio is the constant `m5ceLogRatioMean w`, given
`OmegaAdmissible` of the residue metric and continuity of its frame log-norms, the two named
Green Props, and `deg(omega_rel_K) = 2g − 2`. -/
theorem arakelovOmegaLogRatioConstant_of_admissible
    (hR : ∀ w : InfinitePlace K, (ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
      (hConnected w)).OmegaAdmissible)
    (hRc : ∀ (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding),
      ContinuousOn ((ArakelovOmegaMetric.residueMetric C w.embedding hSmooth (P w) (A w)
          (hConnected w)).frameLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) c)
        {q : ComplexRationalPoint C₀ w.embedding |
          q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c})
    (hG : ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hGc : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hdeg : (∑ p ∈ omega_rel.1.support, (omega_rel.1 p : ℝ) * RR.primeGenericDegree C₀ hregular hdim p) =
      2 * (ArakelovOmegaMetric.genus C : ℝ) - 2) :
    ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P A hConnected omega_rel eOmega
      (m5ceLogRatioMean C hregular hdim hSmooth P A hConnected omega_rel eOmega) := by
  intro p hp w j
  have hu : Continuous (m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w) :=
    m5ce_logRatio_continuous C hregular hdim hSmooth P A hConnected omega_rel eOmega hRc hGc w
  have hweak := m5ce_weak_of_local C₀ w.embedding hSmooth (P w) (A w) _ hu
    (fun c => {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c})
    (fun c => complexRationalPoint_isOpen_preimage_open C₀ w.embedding
      (cotangentFrameDom C₀ w.embedding hSmooth c))
    (fun c => cotangentFrameDom_mem C₀ w.embedding hSmooth c)
    (fun c φ hφ => m5ce_logRatio_weak_local C hregular hdim hSmooth P A hConnected omega_rel eOmega
      hR hRc hG hGc hdeg w c φ hφ)
  have hint : Integrable (m5ceLogRatio C hregular hdim hSmooth P A hConnected omega_rel eOmega w)
      (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) := by
    have h := (complexFibreGlobalAreaMeasure_integrable C₀ w.embedding hSmooth _ (P w) (A w) _
      (Complex.continuous_ofReal.comp hu)).re
    simpa using h
  have key := RR.arakelovWeakHarmonic_eq_mean C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
    _ ∅ hint hu.continuousOn hweak
  unfold actualRROmegaGreenResidueLogRatio
  refine Eq.trans (m5ce_body_eq C hregular hdim hSmooth P A hConnected omega_rel eOmega w _
    (mul_pos (Real.exp_pos _) (m5ce_greenCoefficient_pos C hregular hdim hSmooth P A hConnected
      omega_rel w _))) ?_
  exact key _ (Finset.notMem_empty _)

/-! ### At `A = μ_Ar` -/

section MuAr
variable (σ : K →+* ℂ)
local instance m5ceCloseArTopology : TopologicalSpace (ComplexRationalPoint C₀ σ) :=
  complexRationalPointTopology C₀ σ
local instance m5ceCloseArMeasurableSpace : MeasurableSpace (ComplexRationalPoint C₀ σ) :=
  borel (ComplexRationalPoint C₀ σ)

omit [IsIntegral C.X] in
/-- **Continuity of the residue frame log-norms at `μ_Ar`** (from the chart form of M4,
`arakelovOmegaResidue_chart_laplacian`, with MDR proved and the frame–chart Prop proved),
conditional on GI, `g ≥ 1` and `ArakelovGreenBergmanIdentity`. -/
theorem m5ce_residueFrameLogNorm_continuousOn_muAr
    (Pσ : ComplexFibreFiniteFramePartition C₀ σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : 0 < complexFibreAnalyticGenus C₀ σ hSmooth)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth Pσ (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C₀ σ hSmooth hGI))
    (c : ComplexRationalPoint C₀ σ) :
    ContinuousOn ((ArakelovOmegaMetric.residueMetric C σ hSmooth Pσ (arakelovMuAr C σ hSmooth hGI hg)
        (complexRationalPoint_preconnected C₀ σ hSmooth hGI)).frameLogNorm C σ hSmooth Pσ
        (arakelovMuAr C σ hSmooth hGI hg) (complexRationalPoint_preconnected C₀ σ hSmooth hGI) c)
      {q : ComplexRationalPoint C₀ σ | q.val default ∈ cotangentFrameDom C₀ σ hSmooth c} := by
  intro x hx
  haveI : Nonempty (ComplexRationalPoint C₀ σ) := ⟨c⟩
  obtain ⟨F, hF, hev, -⟩ := arakelovOmegaResidue_chart_laplacian C σ hSmooth Pσ
    (complexRationalPoint_preconnected C₀ σ hSmooth hGI)
    (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C₀ σ hSmooth hGI hg)
    (arakelovGreenDiagonalRegularization_holds C σ hSmooth Pσ _ _) hBerg
    (arakelovOmegaFrameChartCompatible_holds C σ hSmooth) c x hx
  have hm := arakelovContMDiffAt_of_chart C σ hSmooth
    (fun q => (((ArakelovOmegaMetric.residueMetric C σ hSmooth Pσ (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C₀ σ hSmooth hGI)).frameLogNorm C σ hSmooth Pσ
      (arakelovMuAr C σ hSmooth hGI hg) (complexRationalPoint_preconnected C₀ σ hSmooth hGI) c q :
        ℝ) : ℂ))
    x (fun η => ((F η : ℝ) : ℂ)) ((Complex.ofRealCLM.contDiff.contDiffAt).comp _ hF)
    (by
      filter_upwards [hev] with η hη
      exact congrArg Complex.ofReal hη)
  letI := complexFibreChartedSpace C₀ σ hSmooth
  exact (Complex.continuous_re.continuousAt.comp hm.continuousAt).continuousWithinAt

end MuAr

/-- The family `w ↦ μ_Ar` on the fibres `X_w`. -/
abbrev m5ceMuAr (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth) :
    ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) :=
  fun w => arakelovMuAr C w.embedding hSmooth hGI (hg w)

/-- Connectedness of every `X_w`, from geometric irreducibility. -/
abbrev m5ceConnected (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve)) :
    ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C₀ w.embedding) :=
  fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI

/-- **M5ce-close at `A = μ_Ar`.** Conditional on GI, `g ≥ 1`, `ArakelovGreenBergmanIdentity`,
`ArakelovGagaH1UnitFinrank` (the hypotheses of `arakelovOmegaResidueMetric_omegaAdmissible_final`)
and the two named Green Props `ArakelovOmegaRelGreenAdmissible`, `ArakelovOmegaRelGreenContinuous`,
the log ratio is the constant `m5ceLogRatioMean w` at every place. -/
theorem arakelovOmegaLogRatioConstant_muAr
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hBerg : ∀ w : InfinitePlace K, ArakelovGreenBergmanIdentity C w.embedding hSmooth (P w)
      (arakelovMuAr C w.embedding hSmooth hGI (hg w))
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI))
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1UnitFinrank C w.embedding hSmooth)
    (hG : ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega)
    (hGc : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega) :
    ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega
      (m5ceLogRatioMean C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI) omega_rel eOmega) := by
  intro p hp w
  exact arakelovOmegaLogRatioConstant_of_admissible C hregular hdim hSmooth P _ _ omega_rel eOmega
    (fun w => arakelovOmegaResidueMetric_omegaAdmissible_final C w.embedding hSmooth (P w) hGI (hg w)
      (hBerg w) (hGaga w))
    (fun w c => m5ce_residueFrameLogNorm_continuousOn_muAr C hSmooth w.embedding (P w) hGI (hg w)
      (hBerg w) c)
    hG hGc
    (actualRRCanonicalDegree_from_existingS3B C hregular hdim w.embedding hSmooth hGI omega_rel eOmega)
    p hp w

/-- **M5ce (a) at `μ_Ar`**: `κ_ω(D) = (D, K̂)` with `K̂ = omega_rel + Σ_w c_w F_w`,
`c_w = m5ceLogRatioMean w`, under the hypotheses of `arakelovOmegaLogRatioConstant_muAr`. -/
theorem actualRRLineBundleCanonicalPairing_eq_pair_muAr
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hBerg : ∀ w : InfinitePlace K, ArakelovGreenBergmanIdentity C w.embedding hSmooth (P w)
      (arakelovMuAr C w.embedding hSmooth hGI (hg w))
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI))
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1UnitFinrank C w.embedding hSmooth)
    (hG : ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega)
    (hGc : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega)
    (D : RR.Divisor C₀) :
    actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI) omega_rel eOmega D =
      (actualRRIntersection C₀ hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI)).pair D
        (arakelovCanonicalDivisor C omega_rel
          (m5ceLogRatioMean C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
            (m5ceConnected C hSmooth hGI) omega_rel eOmega)) :=
  actualRRLineBundleCanonicalPairing_eq_pair C hregular hdim hSmooth P _ _ omega_rel eOmega _
    (arakelovOmegaLogRatioConstant_muAr C hregular hdim hSmooth P omega_rel eOmega hGI hg hBerg
      hGaga hG hGc) D

end ArithCoh.Faltings.RiemannRochConstruction
