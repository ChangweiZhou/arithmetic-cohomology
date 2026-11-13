import FaltingsRRM5ceClosed
import FaltingsPrincipalUnconditional
import FaltingsArakelovAlgebraicMeromorphicDim
import FaltingsRRM5ceGreenSupport
import FaltingsRRComplexFibreConnectedIdentity

/-! # The pointwise isometry `Ô(div̂ f) ≅ Ô` from the algebraic identification `e(T) = f`

For an LCI curve `C` and `f ∈ K(X)ˣ`, let `U_f = m5ceOffOpen C (div f, 0)` (the open of `X` off
the closures of the primes of `div f`) and `T_f = m5ceListSection … U_f (div f) supp` the unit
section of `O(div f)` on `U_f`.

* `ArakelovPrincipalIsoGerm f` (named ALGEBRAIC Prop): some iso `e : O(div f) ≅ O_X` maps `T_f`
  to `f`, i.e. the germ of `e(T_f)` at every point of `U_f` is `f`.
* `arakelovPrincipal_isoRatio_off` (off the support): with that `e`, the ratio `ρ_e(q)` of
  `m5ce_isoRatio_spec` is `|f(q)| · coef_q = exp(log |f(q)| − log ‖1_{div f}‖_G(q)) = e^{-c_w(f)}`
  (`m5ce_listCoordinate_one`, `m5ce_listCoef_away`, `m5ce_log_listCoef`, Green's expansion
  `arakelovPrincipal_greenExpansion_pointwise_of_current` with the two built analytic inputs).
* `arakelovPrincipal_isoRatio_eq` (everywhere): `ρ_e` is continuous (`m5ce_isoRatio_continuousAt`),
  the support points are isolated (`m5ce_offOpen_punctured`) and no point of `X_w` is isolated
  (`complexRationalPoint_singleton_not_mem_nhds`).
* **`arakelovPrincipalGreenIsometry_of_isoGerm`**: `ArakelovPrincipalIsoGerm f ⇒
  ArakelovPrincipalGreenIsometry f`, and M5b / Theorem 7(a) at genus one with `hS` replaced by
  the algebraic Prop.

## What remains
`ArakelovPrincipalIsoGerm f` itself (pure sheaf algebra, see UPDATE 5 in
rr/FaltingsRRM5ceGreenLocalForm.lean): compare an iso `e₀ : O(div f) ≅ O_X` with the local frames
of `O(div f)` (`T = φ_x · frame` near every `x`), conclude `e₀(T)/f ∈ Γ(X, O_X)ˣ` and rescale `e₀`.
It is NOT replaceable by a per-place-constant isometry: for M5b the constants must come from a
global unit (product formula), which needs the same algebra at the vertical primes.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RootCoordinateRefinement ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open ArithCoh.Faltings.Calculus ArithCoh.Faltings.CanonicalCartier
open scoped Classical BigOperators Topology TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction

section Principal
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "dv" => RR.actualRRFiniteOrdDivisor C.toProjectiveFlatRelativeCurve hregular
local instance arakelovPFTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
local instance arakelovPFMeasurableW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))

/-- `div f` as an Arakelov divisor with zero infinite part (only its finite part is used). -/
abbrev arakelovPFDiv (f : C.X.functionFieldˣ) : RR.Divisor C.toProjectiveFlatRelativeCurve :=
  (RR.actualRRFiniteOrdDivisor C.toProjectiveFlatRelativeCurve hregular f, 0)

/-- `U_f`: the open of `X` off the closures of the primes of `div f`. -/
abbrev arakelovPFOpen (f : C.X.functionFieldˣ) : C.X.Opens :=
  m5ceOffOpen C (arakelovPFDiv C hregular f)

/-- `T_f`: the unit section of `O(div f)` on `U_f`. -/
abbrev arakelovPFSection (f : C.X.functionFieldˣ) :
    Γ(RR.finiteSheafList C.toProjectiveFlatRelativeCurve hregular hdim
      (RR.actualRRFiniteOrdDivisor C.toProjectiveFlatRelativeCurve hregular f)
      (RR.actualRRFiniteOrdDivisor C.toProjectiveFlatRelativeCurve hregular f).support.toList,
      arakelovPFOpen C hregular f) :=
  m5ceListSection C₀ hregular hdim (arakelovPFOpen C hregular f)
    (RR.actualRRFiniteOrdDivisor C₀ hregular f) (RR.actualRRFiniteOrdDivisor C₀ hregular f).support.toList

/-- **The algebraic identification (named Prop)**: some iso `e : O(div f) ≅ O_X` maps the unit
section `T_f` of `O(div f)` on `U_f` to `f` (germs at every point of `U_f`). -/
def ArakelovPrincipalIsoGerm (f : C.X.functionFieldˣ) : Prop :=
  ∃ e : RR.finiteSheafList C₀ hregular hdim (RR.actualRRFiniteOrdDivisor C₀ hregular f)
      (RR.actualRRFiniteOrdDivisor C₀ hregular f).support.toList ≅
      SheafOfModules.unit C.X.ringCatSheaf,
    ∀ (x : C.X) (hx : x ∈ arakelovPFOpen C hregular f),
      algebraMap (C.X.presheaf.stalk x) C.X.functionField
          (C.X.presheaf.germ (arakelovPFOpen C hregular f) x hx
            (e.hom.app (arakelovPFOpen C hregular f) (arakelovPFSection C hregular hdim f))) =
        (f : C.X.functionField)

/-- **Off the support the ratio is `e^{-c_w(f)}`.** -/
theorem arakelovPrincipal_isoRatio_off (f : C.X.functionFieldˣ)
    (e : RR.finiteSheafList C₀ hregular hdim (RR.actualRRFiniteOrdDivisor C₀ hregular f)
      (RR.actualRRFiniteOrdDivisor C₀ hregular f).support.toList ≅
      SheafOfModules.unit C.X.ringCatSheaf)
    (he : ∀ (x : C.X) (hx : x ∈ arakelovPFOpen C hregular f),
      algebraMap (C.X.presheaf.stalk x) C.X.functionField
          (C.X.presheaf.germ (arakelovPFOpen C hregular f) x hx
            (e.hom.app (arakelovPFOpen C hregular f) (arakelovPFSection C hregular hdim f))) =
        (f : C.X.functionField))
    (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding)
    (hq : RR.arakelovComplexPointCenter C₀ w.embedding q ∈ arakelovPFOpen C hregular f) :
    m5ceIsoRatio C hregular hdim hSmooth w (P w) (A w) (hConnected w)
        (RR.actualRRFiniteOrdDivisor C₀ hregular f)
        (RR.actualRRFiniteOrdDivisor C₀ hregular f).support.toList e q =
      Real.exp (-RR.arakelovPrincipalFibreCoeff C₀ hSmooth P A f w) := by
  set U := arakelovPFOpen C hregular f
  set T := arakelovPFSection C hregular hdim f
  have hU := m5ce_range_of_center C₀ w.embedding U q hq
  have hqV := (RR.arakelovCenter_mem_iff C₀ w.embedding q U).mpr hq
  have hdisj : ∀ p ∈ (dv f).support.toList, Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C₀ p)) :=
    fun p hp => m5ceOffOpen_disjoint C (arakelovPFDiv C hregular f) p (Finset.mem_toList.mp hp)
  have haway : ∀ p ∈ (dv f).support.toList, m5ceAway C₀ hregular hdim w.embedding p q := fun p hp =>
    m5ce_away_of_disjoint C₀ hregular hdim w.embedding p U (hdisj p hp) q hq
  set χ := RR.PointGreenDatum.coordinate C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) (dv f) (dv f).support.toList q)
  set c := RR.PointGreenDatum.coefficient C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) (dv f) (dv f).support.toList q)
  set t := m5cePv (complexFibreι C₀ w.embedding) q.val (RR.finiteSheafList C₀ hregular hdim (dv f) (dv f).support.toList) U
    hU T
  have hχ : χ t = 1 := m5ce_listCoordinate_one C₀ hregular hdim w.embedding U hSmooth (P w) (A w)
    (hConnected w) q hU (dv f) (dv f).support.toList hdisj hq
  have hts : χ.symm 1 = t := by rw [← hχ, LinearEquiv.symm_apply_apply]
  have hev : m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w (dv f) (dv f).support.toList e q t) =
      RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U)
        ((complexFibreι C₀ w.embedding).app U (e.hom.app U T)) q := by
    rw [RR.m5cePointEval_of_mem _ _ q hqV hU]
    exact m5ce_unitHomCoord_pointSection (complexFibreι C₀ w.embedding) q.val _ e.hom U hU T
  have hρ : m5ceIsoRatio C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f) (dv f).support.toList e q =
      ‖RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U)
        ((complexFibreι C₀ w.embedding).app U (e.hom.app U T)) q‖ * c := by
    rw [← hev, ← hts]
    rfl
  -- the value is `f(q)`
  have hlog : RR.arakelovLogAbs C₀ w.embedding (f : C.X.functionField) q =
      Real.log ‖RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U)
        ((complexFibreι C₀ w.embedding).app U (e.hom.app U T)) q‖ := by
    rw [RR.arakelovLogAbs_eq_of_germ C₀ w.embedding _ q _ (he _ hq),
      RR.arakelovComplexPointValue_germ_eq_sectionEvaluation C₀ w.embedding q U hq _
        (complexFibreι C₀ w.embedding ⁻¹ᵁ U) le_rfl _
        (complexRationalPointLift_inclusion C₀ w.embedding _ q hqV),
      RR.m5cePointEval_eq_sectionEvaluation _ _ q hqV, Scheme.Hom.app_eq_appLE]
  -- Green's expansion off the points of `div f`
  have hnot : q ∉ RR.arakelovPrincipalPointSet C₀ hregular hdim f w := by
    intro hm
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨-, hc⟩ := RR.arakelovPrimePoints_center C₀ hregular hdim p w q
      (List.mem_toFinset.mp hqp)
    refine Set.disjoint_left.mp (hdisj p (Finset.mem_toList.mpr hp)) hq ?_
    rw [hc, RR.primeImmersion_range]
    exact subset_closure rfl
  have hG := RR.arakelovPrincipal_greenExpansion_pointwise_of_current C₀ hregular hdim hSmooth P A
    hConnected f
    (RR.arakelovPrincipalLogAbsCurrent_holds C₀ hregular hdim hSmooth P A
      (RR.arakelovComplexPointUniformizer_holds C₀) f)
    (RR.arakelovPrincipalLogAbsContinuous_holds C₀ hregular hdim f) w q hnot
  have hc : Real.log c = -arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
      (m5ceComplexDivisor C hregular hdim (arakelovPFDiv C hregular f) w) q := by
    have hca : c = _ := m5ce_listCoef_away C₀ hregular hdim w.embedding hSmooth (P w) (A w)
      (hConnected w) (dv f) (dv f).support.toList q haway
    rw [hca]
    exact m5ce_log_listCoef C hregular hdim hSmooth P A hConnected (arakelovPFDiv C hregular f) w q
      (fun p hp => haway p (Finset.mem_toList.mpr hp))
  have hcpos : 0 < c := m5ce_datumCoef_pos _ _ _
  have hρpos := m5ce_isoRatio_pos C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f) (dv f).support.toList e q
  have hnpos : 0 < ‖RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U)
      ((complexFibreι C₀ w.embedding).app U (e.hom.app U T)) q‖ := by
    rw [hρ] at hρpos
    exact pos_of_mul_pos_left hρpos hcpos.le
  rw [hρ, ← Real.exp_log (mul_pos hnpos hcpos), Real.log_mul hnpos.ne' hcpos.ne', ← hlog, hc, hG]
  congr 1
  change _ - _ + -arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
      (RR.arakelovPrincipalComplexDivisor C₀ hregular hdim f w) q = _
  ring

/-- **Everywhere the ratio is `e^{-c_w(f)}`** (continuity, isolated support points, no isolated
points of `X_w`). -/
theorem arakelovPrincipal_isoRatio_eq (f : C.X.functionFieldˣ)
    (e : RR.finiteSheafList C₀ hregular hdim (dv f) (dv f).support.toList ≅
      SheafOfModules.unit C.X.ringCatSheaf)
    (he : ∀ (x : C.X) (hx : x ∈ arakelovPFOpen C hregular f),
      algebraMap (C.X.presheaf.stalk x) C.X.functionField
          (C.X.presheaf.germ (arakelovPFOpen C hregular f) x hx
            (e.hom.app (arakelovPFOpen C hregular f) (arakelovPFSection C hregular hdim f))) =
        (f : C.X.functionField))
    (w : InfinitePlace K) (y : ComplexRationalPoint C₀ w.embedding) :
    m5ceIsoRatio C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f)
        (dv f).support.toList e y =
      Real.exp (-RR.arakelovPrincipalFibreCoeff C₀ hSmooth P A f w) := by
  obtain ⟨O, hO, hyO, hOff⟩ := m5ce_offOpen_punctured C hregular hdim (arakelovPFDiv C hregular f) w y
  have hne : (𝓝[≠] y).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_compl, Set.mem_compl_iff,
      mem_interior_iff_mem_nhds]
    exact complexRationalPoint_singleton_not_mem_nhds C₀ w.embedding hSmooth y
  have h1 : Tendsto (m5ceIsoRatio C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f)
      (dv f).support.toList e) (𝓝[≠] y)
      (𝓝 (m5ceIsoRatio C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f)
        (dv f).support.toList e y)) :=
    (m5ce_isoRatio_continuousAt C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f)
      (dv f).support.toList e y).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (m5ceIsoRatio C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f)
      (dv f).support.toList e) (𝓝[≠] y)
      (𝓝 (Real.exp (-RR.arakelovPrincipalFibreCoeff C₀ hSmooth P A f w))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hyO), self_mem_nhdsWithin] with q hq hqy
    exact (arakelovPrincipal_isoRatio_off C hregular hdim hSmooth P A hConnected f e he w q
      (hOff q hq.2 hqy)).symm
  exact tendsto_nhds_unique h1 h2

/-- **The pointwise isometry `Ô(div̂ f) ≅ Ô` from the algebraic identification.** -/
theorem arakelovPrincipalGreenIsometry_of_isoGerm (f : C.X.functionFieldˣ)
    (hI : ArakelovPrincipalIsoGerm C hregular hdim f) :
    RR.ArakelovPrincipalGreenIsometry C₀ hregular hdim hSmooth P A hConnected f := by
  obtain ⟨e, he⟩ := hI
  refine ⟨e, fun w t v => ?_⟩
  have h := m5ce_isoRatio_spec C hregular hdim hSmooth w (P w) (A w) (hConnected w) (dv f)
    (dv f).support.toList e t v
  rw [arakelovPrincipal_isoRatio_eq C hregular hdim hSmooth P A hConnected f e he w t] at h
  exact h.symm

/-- **M5b without `hS`**, from the algebraic identification `ArakelovPrincipalIsoGerm f`. -/
theorem arakelovPrincipal_pair_eq_zero_isoGerm
    (S : ArakelovPairingSpec C₀ hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ) (hI : ArakelovPrincipalIsoGerm C hregular hdim f)
    (D : RR.Divisor C₀) :
    S.pair (RR.arakelovPrincipal C₀ hregular hSmooth P A f) D = 0 :=
  RR.arakelovPrincipal_pair_eq_zero_isometry C₀ hregular hdim hSmooth P A hConnected S f
    (arakelovPrincipalGreenIsometry_of_isoGerm C hregular hdim hSmooth P A hConnected f hI) D

end Principal

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RR ArithCoh.Faltings.RiemannRochConstruction

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **Theorem 7(a) at genus one without `hS`**, from the algebraic identification
`ArakelovPrincipalIsoGerm` for every `f` (`X.C` is LCI). -/
theorem faltingsTheorem7a_genusOne_isoGerm (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hI : ∀ f : X.C.X.functionFieldˣ, ArakelovPrincipalIsoGerm X.C X.regular X.dim f) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_genusOne_isometry N X hmin hgen fun f =>
    arakelovPrincipalGreenIsometry_of_isoGerm X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected f (hI f)

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovPrincipal_isoRatio_off
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovPrincipal_isoRatio_eq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovPrincipalGreenIsometry_of_isoGerm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovPrincipal_pair_eq_zero_isoGerm
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne_isoGerm
