import FaltingsRRM5ceGreenOffSupport
import FaltingsArakelovAlgebraicMeromorphicCentres

/-! # M5ce-close, Green dictionary, step 3 (reduction): the local form from continuity

`U_off = m5ceOffOpen` (complement of the closures of the primes of `omega_rel`).

* `m5ce_mem_primePoints_of_range`: a complex point whose centre lies on the closure of a prime
  `p` is one of the points of `p_w` (`p` is then horizontal); `m5ce_mem_primePoints_of_not_off`.
* `m5ce_offOpen_punctured`: every `y` has an open neighbourhood whose points other than `y` have
  centre in `U_off` (the points of `X_w` over the support are finitely many).
* **`m5ce_greenFrameLocalForm_of_continuousAt`**: if the Green frame log-norm `ℓ_c` is continuous
  at `y ∈ U_c` (any `y`, on or off the support), the body of
  `ArakelovOmegaRelGreenFrameLocalForm` holds at `y`. Proof: on the punctured neighbourhood,
  `ℓ_c − Σ_{x ≠ y} n_x log G(x,·) − n_y R = log ‖k ∘ Φ_y‖` with
  `k(z) = e^{−ω_w} b(Φ_y⁻¹ z)⁻¹ (z − Φ_y(y))^{n_y}` holomorphic on the punctured disc
  (`m5ce_greenFrameLogNorm_off`, `m5ce_greenLogNorm_split`, `m5ce_greenRegularPart`); continuity
  makes `‖k‖` converge to `exp(u(y)) > 0`, so `k` has a removable singularity
  (Riemann, `Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under`)
  with non-zero value, and `m5ce_logNorm_harmonic_of_chartAnalyticAt` gives `H`.
* **`arakelovOmegaRelGreenFrameLocalForm_of_continuous`**: `ArakelovOmegaRelGreenContinuous ⇒
  ArakelovOmegaRelGreenFrameLocalForm`; hence `arakelovOmegaRelGreenAdmissible_of_continuous`
  and `arakelovOmegaLogRatioConstant_muAr_of_continuous` (M5ce-close at `μ_Ar` from the single
  Green Prop `ArakelovOmegaRelGreenContinuous`).

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Faltings.RootCoordinateRefinement
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open scoped Classical BigOperators Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Complex points over the closure of a prime -/

section Centre
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
attribute [local instance] coordinateAlgebra coordinateFinite

/-- **A complex point centred on the closure of `p` is a point of `p_w`.** -/
theorem m5ce_mem_primePoints_of_range (w : InfinitePlace K) (p : RR.Prime C)
    (q : ComplexRationalPoint C w.embedding)
    (hq : RR.arakelovComplexPointCenter C w.embedding q ∈ Set.range (RR.primeImmersion C p)) :
    q ∈ RR.arakelovPrimePoints C hregular hdim p w := by
  have hbot := RR.arakelovComplexPointCenter_over_bot C w.embedding q
  have hcl : RR.arakelovComplexPointCenter C w.embedding q ∈ closure ({p.1} : Set C.X) := by
    rw [← RR.primeImmersion_range]; exact hq
  have hsp := (specializes_iff_mem_closure.mpr hcl).map C.f.continuous
  have hle := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp
  have hp : (C.f p.1).asIdeal = ⊥ := by
    refine le_bot_iff.mp ?_
    have h2 : (C.f p.1).asIdeal ≤ (C.f (RR.arakelovComplexPointCenter C w.embedding q)).asIdeal :=
      hle
    exact h2.trans (le_of_eq hbot)
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  obtain ⟨u, hu⟩ := hq
  have hu' : (((RR.horizontalCartier C hregular hdim p hp).ι ≫ C.f).base u).asIdeal = ⊥ := by
    have h : ((RR.horizontalCartier C hregular hdim p hp).ι ≫ C.f).base u =
        C.f.base (RR.arakelovComplexPointCenter C w.embedding q) := by
      rw [← hu]; rfl
    rw [h]; exact hbot
  have hgen := RR.arakelovDivisor_isGenericPoint_of_over_bot C (RR.horizontalCartier C hregular hdim p hp) u hu'
  have hc : (RR.horizontalCartier C hregular hdim p hp).ι.base u = p.1 :=
    RR.arakelovDivisor_image_generic C (RR.horizontalCartier C hregular hdim p hp) u hgen p.1
      (RR.primeImmersion_range C p)
  refine RR.arakelovHorizontalPrimePointsComplete C hregular hdim p w q hp ?_
  rw [← hu]
  exact hc

end Centre

/-! ### The M5ce data -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceSPTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance m5ceSPMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

/-- A point not centred in `U_off` is a point of some `p_w`, `p ∈ supp omega_rel`. -/
theorem m5ce_mem_primePoints_of_not_off (w : InfinitePlace K)
    (q : ComplexRationalPoint C₀ w.embedding)
    (hq : RR.arakelovComplexPointCenter C₀ w.embedding q ∉ m5ceOffOpen C omega_rel) :
    ∃ p ∈ omega_rel.1.support, q ∈ RR.arakelovPrimePoints C₀ hregular hdim p w := by
  have h : RR.arakelovComplexPointCenter C₀ w.embedding q ∈
      ⋃ p ∈ omega_rel.1.support, Set.range (RR.primeImmersion C₀ p) := by
    by_contra h'
    exact hq h'
  obtain ⟨p, hp, hpq⟩ := Set.mem_iUnion₂.mp h
  exact ⟨p, hp, m5ce_mem_primePoints_of_range C₀ hregular hdim w p q hpq⟩

include hregular hdim in
/-- **Isolation**: near `y`, every other point is centred in `U_off`. -/
theorem m5ce_offOpen_punctured (w : InfinitePlace K) (y : ComplexRationalPoint C₀ w.embedding) :
    ∃ O : Set (ComplexRationalPoint C₀ w.embedding), IsOpen O ∧ y ∈ O ∧
      ∀ q ∈ O, q ≠ y → RR.arakelovComplexPointCenter C₀ w.embedding q ∈ m5ceOffOpen C omega_rel := by
  haveI : T2Space (ComplexRationalPoint C₀ w.embedding) := complexRationalPoint_t2Space C₀ w.embedding
  let Z : Finset (ComplexRationalPoint C₀ w.embedding) :=
    omega_rel.1.support.biUnion fun p => (RR.arakelovPrimePoints C₀ hregular hdim p w).toFinset
  let Z' : Set (ComplexRationalPoint C₀ w.embedding) := (Z : Set _) \ {y}
  have hZ' : IsClosed Z' := (Z.finite_toSet.diff).isClosed
  refine ⟨Z'ᶜ, hZ'.isOpen_compl, fun h => h.2 rfl, fun q hq hqy => ?_⟩
  by_contra hc
  obtain ⟨p, hp, hqp⟩ := m5ce_mem_primePoints_of_not_off C hregular hdim omega_rel w q hc
  exact hq ⟨Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hqp⟩, hqy⟩

variable (w : InfinitePlace K) (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)

set_option maxHeartbeats 1000000 in
/-- **The local form at `y` from the continuity of `ℓ_c` at `y`** (removable singularity). -/
theorem m5ce_greenFrameLocalForm_of_continuousAt (y : ComplexRationalPoint C₀ w.embedding)
    (hyc : y.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c)
    (hcont : ContinuousAt
      (m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c) y) :
    ∃ W : Set (ComplexRationalPoint C₀ w.embedding), IsOpen W ∧ y ∈ W ∧
      W ⊆ {q | q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c} ∧
      W ⊆ (arakelovGreenPoleChart C₀ w.embedding hSmooth y).source ∧
      (∀ x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support, x ∈ W → x = y) ∧
      ∃ (H : complexFibreSmoothScalarSubmodule C₀ w.embedding hSmooth)
        (R : ComplexRationalPoint C₀ w.embedding → ℝ),
        (∀ q, (H.val q).im = 0) ∧
        (∀ q ∈ W, (complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w) H).val q
          = 0) ∧
        ContinuousAt R y ∧
        (∀ q ∈ W, q ≠ y → R q = Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth
            (P w) (A w) (hConnected w) y q) -
          Real.log ‖arakelovGreenPoleChart C₀ w.embedding hSmooth y q -
            arakelovGreenPoleChart C₀ w.embedding hSmooth y y‖) ∧
        ∀ q ∈ W, m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q =
          (∑ x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support.erase y,
            (m5ceComplexDivisor C hregular hdim omega_rel w x : ℝ) *
              Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
                (hConnected w) x q)) +
          (m5ceComplexDivisor C hregular hdim omega_rel w y : ℝ) * R q + (H.val q).re := by
  set D := m5ceComplexDivisor C hregular hdim omega_rel w with hD
  set ℓ := m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c with hℓ
  set G := complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w) (hConnected w) with hG
  set Φ := arakelovGreenPoleChart C₀ w.embedding hSmooth y with hΦ
  set z₀ := Φ y with hz₀
  set V := m5ceKaehlerDom C hSmooth omega_rel w c with hV
  set b := m5ceKaehlerCoef C hregular hdim hSmooth omega_rel eOmega w c with hb
  set n : ℤ := D y with hn
  set e : ℂ := ((Real.exp (-(omega_rel.2 w)) : ℝ) : ℂ) with he
  have he0 : e ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source _ _ hSmooth _ _
  obtain ⟨WR, hWRo, hyWR, -, R, hRc, hR⟩ :=
    m5ce_greenRegularPart C w.embedding hSmooth (P w) (A w) (hConnected w) y
  obtain ⟨O, hOo, hyO, hO⟩ := m5ce_offOpen_punctured C hregular hdim omega_rel w y
  set W1 : Set (ComplexRationalPoint C₀ w.embedding) :=
    {q | q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c} ∩ WR ∩ O ∩ Φ.source
    with hW1
  have hW1o : IsOpen W1 :=
    (((complexRationalPoint_isOpen_preimage_open C₀ w.embedding _).inter hWRo).inter hOo).inter
      Φ.open_source
  have hyW1 : y ∈ W1 := ⟨⟨⟨hyc, hyWR⟩, hyO⟩, hys⟩
  -- the point evaluation of `b` does not vanish on `V`
  have hpe : ∀ q : ComplexRationalPoint C₀ w.embedding, q.val default ∈ V →
      RR.m5cePointEval V b q ≠ 0 := fun q hq =>
    right_ne_zero_of_mul_eq_one (m5ce_coord_frame_mul_eval C hregular hdim hSmooth P A hConnected
      omega_rel eOmega w c q hq.1 ((RR.arakelovCenter_mem_iff C₀ w.embedding q _).mp hq.2))
  have hV_of : ∀ q ∈ W1, q ≠ y → q.val default ∈ V := fun q hq hqy =>
    ⟨hq.1.1.1, (RR.arakelovCenter_mem_iff C₀ w.embedding q _).mpr (hO q hq.1.2 hqy)⟩
  -- the regularised function `u`
  let u : ComplexRationalPoint C₀ w.embedding → ℝ := fun q =>
    ℓ q - (∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (G x q)) - (n : ℝ) * R q
  have hu : ContinuousAt u y := by
    have hs : ContinuousAt (fun q => ∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (G x q)) y := by
      refine tendsto_finset_sum _ fun x hx => ?_
      have hxy : y ≠ x := fun h => (Finset.mem_erase.mp hx).1 h.symm
      exact continuousAt_const.mul ((complexFibreMultiplicativeGreen_continuous C₀ w.embedding
        hSmooth (P w) (A w) (hConnected w) x).continuousAt.log (complexFibreMultiplicativeGreen_pos
          C₀ w.embedding hSmooth (P w) (A w) (hConnected w) x y hxy).ne')
    exact (hcont.sub hs).sub (continuousAt_const.mul hRc)
  -- the punctured holomorphic function `k`
  let k : ℂ → ℂ := fun z => e * (RR.m5cePointEval V b (Φ.symm z))⁻¹ * (z - z₀) ^ n
  have hk_ne : ∀ q ∈ W1, q ≠ y → k (Φ q) ≠ 0 := by
    intro q hq hqy
    have hne : Φ q - z₀ ≠ 0 := sub_ne_zero.mpr fun h => hqy (Φ.injOn hq.2 hys h)
    simp only [k, Φ.left_inv hq.2]
    exact mul_ne_zero (mul_ne_zero he0 (inv_ne_zero (hpe q (hV_of q hq hqy))))
      (zpow_ne_zero _ hne)
  have hk : ∀ q ∈ W1, q ≠ y → Real.log ‖k (Φ q)‖ = u q := by
    intro q hq hqy
    have hqU := hO q hq.1.2 hqy
    have hqD : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c := hq.1.1.1
    have hne : Φ q - z₀ ≠ 0 := sub_ne_zero.mpr fun h => hqy (Φ.injOn hq.2 hys h)
    have hp0 := hpe q (hV_of q hq hqy)
    have hoff := m5ce_greenFrameLogNorm_off C hregular hdim hSmooth P A hConnected omega_rel eOmega
      w c q hqD hqU
    have hsplit := m5ce_greenLogNorm_split C hSmooth P A hConnected w D y q
    have hRq := hR q hq.1.1.2 hqy
    have hk1 : k (Φ q) = e * (RR.m5cePointEval V b q)⁻¹ * (Φ q - z₀) ^ n := by
      simp only [k, Φ.left_inv hq.2]
    have hnorm : Real.log ‖k (Φ q)‖ = Real.log ‖e * (RR.m5cePointEval V b q)⁻¹‖ +
        (n : ℝ) * Real.log ‖Φ q - z₀‖ := by
      rw [hk1, norm_mul (e * _), Real.log_mul (norm_ne_zero_iff.mpr
        (mul_ne_zero he0 (inv_ne_zero hp0))) (norm_ne_zero_iff.mpr (zpow_ne_zero _ hne)),
        norm_zpow, Real.log_zpow]
    rw [hnorm]
    change _ = ℓ q - _ - _
    rw [show ℓ q = _ from hoff, hsplit, hRq]
    ring
  -- `k` is holomorphic on the punctured chart neighbourhood
  set S : Set ℂ := Φ.target ∩ Φ.symm ⁻¹' W1 with hS
  have hSo : IsOpen S := Φ.isOpen_inter_preimage_symm hW1o
  have hz₀S : z₀ ∈ S := ⟨Φ.map_source hys, by
    change Φ.symm (Φ y) ∈ W1; rw [Φ.left_inv hys]; exact hyW1⟩
  have hSy : ∀ z ∈ S, z ≠ z₀ → Φ.symm z ≠ y := fun z hz hzz h => hzz (by
    rw [← Φ.right_inv hz.1, h])
  set T0 := (complexFibreOpenLineFrameChart C₀ w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreAlgebraicOpenPreimage C₀ w.embedding V)
    (complexFibreCanonicalUnitFrameChart C₀ w.embedding y)).target with hT0
  have hT0eq : T0 = Φ.target ∩ Φ.symm ⁻¹' {q | q.val default ∈ V} := rfl
  have hT0o : IsOpen T0 := (complexFibreOpenLineFrameChart C₀ w.embedding hSmooth _ _ _).open_target
  set bf := RR.arakelovStructureSectionChartCoefficient C₀ w.embedding hSmooth y V b with hbf
  have hbf_eq : ∀ z ∈ T0, RR.m5cePointEval V b (Φ.symm z) = bf z := by
    intro z hz
    have hzV : (Φ.symm z).val default ∈ V := by
      rw [hT0eq] at hz; exact hz.2
    rw [RR.m5cePointEval_eq_sectionEvaluation V b _ hzV,
      ← RR.arakelovStructureSection_chartCoefficient_apply C₀ w.embedding hSmooth y V b z hz
        (complexRationalPointLift C₀ w.embedding V (Φ.symm z) hzV)
        (complexRationalPointLift_inclusion C₀ w.embedding V (Φ.symm z) hzV)]
  have hdiff : ∀ z ∈ S, z ≠ z₀ → DifferentiableAt ℂ k z := by
    intro z hz hzz
    have hzT : z ∈ T0 := by
      rw [hT0eq]
      exact ⟨hz.1, hV_of _ hz.2 (hSy z hz hzz)⟩
    have hb0 : bf z ≠ 0 := by
      rw [← hbf_eq z hzT]
      exact hpe _ (hV_of _ hz.2 (hSy z hz hzz))
    have hA : AnalyticAt ℂ (fun z => e * (bf z)⁻¹ * (z - z₀) ^ n) z := by
      have h1 := RR.arakelovStructureSection_chartCoefficient_analyticOnNhd C₀ w.embedding hSmooth
        y V b z hzT
      exact (analyticAt_const.mul (h1.inv hb0)).mul
        ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hzz))
    refine hA.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hT0o.mem_nhds hzT] with z' hz'
    simp only [k, hbf_eq z' hz']
  -- the limit of `‖k‖`
  have hsymm : Tendsto Φ.symm (𝓝 z₀) (𝓝 y) := by
    have h := Φ.continuousAt_symm (Φ.map_source hys)
    rw [ContinuousAt, Φ.left_inv hys] at h
    exact h
  have hlim : Tendsto (fun z => ‖k z‖) (𝓝[≠] z₀) (𝓝 (Real.exp (u y))) := by
    have h1 : Tendsto (fun z => Real.exp (u (Φ.symm z))) (𝓝[≠] z₀) (𝓝 (Real.exp (u y))) :=
      ((Real.continuous_exp.tendsto _).comp (hu.tendsto.comp hsymm)).mono_left
        nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hSo.mem_nhds hz₀S), self_mem_nhdsWithin] with z hz hzz
    have hq := hz.2
    have hqy := hSy z hz hzz
    have h2 := hk _ hq hqy
    have h3 := hk_ne _ hq hqy
    rw [Φ.right_inv hz.1] at h2 h3
    rw [← h2, Real.exp_log (norm_pos_iff.mpr h3)]
  -- removable singularity
  have hev : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ k z := by
    filter_upwards [nhdsWithin_le_nhds (hSo.mem_nhds hz₀S), self_mem_nhdsWithin] with z hz hzz
    exact hdiff z hz hzz
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] z₀) fun z => ‖k z - k z₀‖ := by
    refine Filter.isBoundedUnder_of_eventually_le (a := Real.exp (u y) + 1 + ‖k z₀‖) ?_
    filter_upwards [(tendsto_order.1 hlim).2 _ (lt_add_one (Real.exp (u y)))] with z hz
    exact (norm_sub_le _ _).trans (by linarith)
  have hlimk := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hev
    hbdd
  set L := limUnder (𝓝[≠] z₀) k with hL
  have hLn : ‖L‖ = Real.exp (u y) := tendsto_nhds_unique hlimk.norm hlim
  have hL0 : L ≠ 0 := fun h => by
    have := hLn; rw [h, norm_zero] at this; exact (Real.exp_pos _).ne this
  let kt : ℂ → ℂ := Function.update k z₀ L
  have hktc : ContinuousAt kt z₀ := continuousAt_update_same.mpr hlimk
  have hktd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ kt z := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzz
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hzz] with z' hz'
    exact Function.update_of_ne hz' _ _
  have hktA : AnalyticAt ℂ kt z₀ :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hktd hktc
  let F : ComplexRationalPoint C₀ w.embedding → ℂ := fun q => kt (Φ q)
  have hF : RR.M5ceChartAnalyticAt C₀ w.embedding hSmooth y F :=
    ⟨kt, hktA, Eventually.of_forall fun _ => rfl⟩
  have hFy : F y = L := Function.update_self _ _ _
  obtain ⟨H, W, hWo, hyW, hWS, hWs, hHim, hHre, hLF⟩ :=
    RR.m5ce_logNorm_harmonic_of_chartAnalyticAt (A w) hF (by rw [hFy]; exact hL0) W1 hW1o hyW1
  have hFu : ∀ q ∈ W, Real.log ‖F q‖ = u q := by
    intro q hq
    by_cases hqy : q = y
    · subst hqy
      rw [hFy, hLn, Real.log_exp]
    · have hne : Φ q ≠ z₀ := fun h => hqy (Φ.injOn (hWS hq).2 hys h)
      change Real.log ‖Function.update k z₀ L (Φ q)‖ = u q
      rw [Function.update_of_ne hne]
      exact hk q (hWS hq) hqy
  refine ⟨W, hWo, hyW, fun q hq => (hWS hq).1.1.1, hWs, fun x hx hxW => ?_, H, R, hHim, hLF, hRc,
    fun q hq hqy => hR q (hWS hq).1.1.2 hqy, fun q hq => ?_⟩
  · by_contra hxy
    exact m5ceComplexDivisor_eq_zero_of_off C hregular hdim omega_rel w x
      (hO x (hWS hxW).1.2 hxy) hx
  · rw [hHre q hq, hFu q hq]
    change ℓ q = _ + _ * R q + (ℓ q - _ - _ * R q)
    ring

/-- **`ArakelovOmegaRelGreenContinuous ⇒ ArakelovOmegaRelGreenFrameLocalForm`.** -/
theorem arakelovOmegaRelGreenFrameLocalForm_of_continuous
    (hC : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega) :
    ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
  fun w c y hy => m5ce_greenFrameLocalForm_of_continuousAt C hregular hdim hSmooth P A hConnected
    omega_rel eOmega w c y hy ((hC w c).continuousAt
      ((complexRationalPoint_isOpen_preimage_open C₀ w.embedding _).mem_nhds hy))

variable {C hregular hdim hSmooth P A hConnected omega_rel eOmega}

/-- **`ArakelovOmegaRelGreenAdmissible` from `ArakelovOmegaRelGreenContinuous`** (when every
nonempty `X_w` has `μ_A(X_w) = 1`). -/
theorem arakelovOmegaRelGreenAdmissible_of_continuous
    (hC : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hV : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint C₀ w.embedding) →
      Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ = 1) :
    ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
  arakelovOmegaRelGreenAdmissible_of_localForm
    (arakelovOmegaRelGreenFrameLocalForm_of_continuous C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hC) hV

/-- **M5ce-close at `μ_Ar` from the single Green Prop `ArakelovOmegaRelGreenContinuous`.** -/
theorem arakelovOmegaLogRatioConstant_muAr_of_continuous
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hBerg : ∀ w : InfinitePlace K, ArakelovGreenBergmanIdentity C w.embedding hSmooth (P w)
      (arakelovMuAr C w.embedding hSmooth hGI (hg w))
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI))
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1UnitFinrank C w.embedding hSmooth)
    (hC : ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega) :
    ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega
      (m5ceLogRatioMean C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI) omega_rel eOmega) :=
  arakelovOmegaLogRatioConstant_muAr_of_localForm hGI hg hBerg hGaga
    (arakelovOmegaRelGreenFrameLocalForm_of_continuous C hregular hdim hSmooth P _ _ omega_rel
      eOmega hC)

#print axioms m5ce_greenFrameLocalForm_of_continuousAt
#print axioms arakelovOmegaLogRatioConstant_muAr_of_continuous

end ArithCoh.Faltings.RiemannRochConstruction
