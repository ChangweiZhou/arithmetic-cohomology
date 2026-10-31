import FaltingsRRM5ceGreenLocalForm
import FaltingsRRM5ceGreenUnitFrame
import FaltingsRRM5ceGreenChartAnalytic
import FaltingsArakelovAdmissibleOmegaFinal

/-! # M5ce-close, Green dictionary, steps 2b + sum rewrite: the local form off the support

`U_off = (⋃_{p ∈ supp omega_rel} range (primeImmersion p))ᶜ` (`m5ceOffOpen`).

* `m5ce_greenRegularPart`: the Green regular part `log G(y,·) − log |Φ_y − Φ_y(y)|` extends
  continuously at `y` (from the diagonal regularization `arakelovGreenDiagonalRegularization_holds`).
* `m5ce_coord_frame_mul_eval` (2b'): on `U_c ∩ ι⁻¹ U_off`, the Green coordinate of the frame
  `eOmega⁻¹(dz_c)` times the point evaluation of a FIXED regular function `b` (the cotangent-frame
  coefficient of the Kähler image of the unit frame `T_D`) is `1`.
* `m5ce_log_listCoef` (sum rewrite): `log coef_q = −Σ_x D_w(x) log G(x,q)` off the support.
* `m5ce_greenFrameLogNorm_off`: `ℓ_c = log ‖e^{−ω_w} / b‖ + log ‖1_{D_w}‖_G` there.
* **`m5ce_greenFrameLocalForm_off`**: the body of `ArakelovOmegaRelGreenFrameLocalForm` at every
  `y` whose centre lies in `U_off` (so `D_w(y) = 0`).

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

/-- A point lifted into an open containing it. -/
def m5cePointLift {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X) (V : X.Opens)
    (h : Set.range p ⊆ (V : Set X)) : Spec (CommRingCat.of ℂ) ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι p (by rw [Scheme.Opens.range_ι]; exact h)

theorem m5cePointLift_fac {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X) (V : X.Opens)
    (h : Set.range p ⊆ (V : Set X)) : m5cePointLift p V h ≫ V.ι = p :=
  IsOpenImmersion.lift_fac _ _ _

/-! ### The Green regular part -/

section RegularPart
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance m5ceOSTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance m5ceOSMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- **The Green regular part extends continuously at `y`.** -/
theorem m5ce_greenRegularPart (y : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    ∃ W : Set (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ), IsOpen W ∧ y ∈ W ∧
      W ⊆ (arakelovGreenPoleChart C.toProjectiveFlatRelativeCurve σ hSmooth y).source ∧
      ∃ R : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ → ℝ, ContinuousAt R y ∧
        ∀ q ∈ W, q ≠ y → R q = Real.log (complexFibreMultiplicativeGreen
            C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected y q) -
          Real.log ‖arakelovGreenPoleChart C.toProjectiveFlatRelativeCurve σ hSmooth y q -
            arakelovGreenPoleChart C.toProjectiveFlatRelativeCurve σ hSmooth y y‖ := by
  obtain ⟨N, H, hyN, hR⟩ := arakelovGreenDiagonalRegularization_holds C σ hSmooth P A hConnected y
  set Φ := arakelovGreenPoleChart C.toProjectiveFlatRelativeCurve σ hSmooth y
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source _ σ hSmooth _ _
  refine ⟨Φ.source ∩ Φ ⁻¹' N, Φ.isOpen_inter_preimage hR.1, ⟨hys, hyN⟩, inter_subset_left,
    fun q => H (Φ y, Φ q), ?_, ?_⟩
  · have hc : ContinuousAt H (Φ y, Φ y) :=
      hR.2.2.1.continuousOn.continuousAt (prod_mem_nhds (hR.1.mem_nhds hyN) (hR.1.mem_nhds hyN))
    exact ContinuousAt.comp (f := fun q => (Φ y, Φ q)) hc
      (continuousAt_const.prodMk (Φ.continuousAt hys))
  · rintro q ⟨hqs, hqN⟩ hqy
    have hne : Φ y ≠ Φ q := fun h => hqy (Φ.injOn hys hqs h).symm
    have h := hR.2.2.2 (Φ y) hyN (Φ q) hqN hne
    rw [Φ.left_inv hys, Φ.left_inv hqs] at h
    rw [h]
    ring

end RegularPart

/-! ### The M5ce data -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceOSTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance m5ceOSMeasurableSpaceW (w : InfinitePlace K) :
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

/-- The open of `X` off the closures of the primes of `omega_rel`. -/
def m5ceOffOpen : C.X.Opens :=
  ⟨(⋃ p ∈ omega_rel.1.support, Set.range (RR.primeImmersion C₀ p))ᶜ, by
    refine (isClosed_biUnion_finset fun p _ => ?_).isOpen_compl
    rw [RR.primeImmersion_range]
    exact isClosed_closure⟩

theorem m5ceOffOpen_disjoint (p : RR.Prime C₀) (hp : p ∈ omega_rel.1.support) :
    Disjoint ((m5ceOffOpen C omega_rel : C.X.Opens) : Set C.X)
      (Set.range (RR.primeImmersion C₀ p)) :=
  Set.disjoint_left.mpr fun _ hx hxr => hx (Set.mem_biUnion hp hxr)

/-- Every point of `supp D_w` is a point of some `p_w`, `p ∈ supp omega_rel`. -/
theorem m5ceComplexDivisor_mem_support (w : InfinitePlace K)
    (x : ComplexRationalPoint C₀ w.embedding)
    (hx : x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support) :
    ∃ p ∈ omega_rel.1.support, x ∈ RR.arakelovPrimePoints C₀ hregular hdim p w := by
  by_contra h
  push_neg at h
  apply Finsupp.mem_support_iff.mp hx
  unfold m5ceComplexDivisor
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finsupp.smul_apply, RR.arakelovListSingleSum_apply, List.count_eq_zero_of_not_mem (h p hp)]
  simp

/-- Points over `U_off` are not in `supp D_w`. -/
theorem m5ceComplexDivisor_eq_zero_of_off (w : InfinitePlace K)
    (x : ComplexRationalPoint C₀ w.embedding)
    (hx : RR.arakelovComplexPointCenter C₀ w.embedding x ∈ m5ceOffOpen C omega_rel) :
    x ∉ (m5ceComplexDivisor C hregular hdim omega_rel w).support := by
  intro hs
  obtain ⟨p, hp, hxp⟩ := m5ceComplexDivisor_mem_support C hregular hdim omega_rel w x hs
  obtain ⟨-, hc⟩ := RR.arakelovPrimePoints_center C₀ hregular hdim p w x hxp
  refine Set.disjoint_left.mp (m5ceOffOpen_disjoint C omega_rel p hp) hx ?_
  rw [hc, RR.primeImmersion_range]
  exact subset_closure rfl

/-! ### The sum rewrite -/

theorem m5ce_negCoef_pos (w : InfinitePlace K) (p : RR.Prime C₀)
    (q : ComplexRationalPoint C₀ w.embedding) (hq : m5ceAway C₀ hregular hdim w.embedding p q) :
    0 < m5ceNegCoef C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p q := by
  unfold m5ceNegCoef
  split_ifs with hp
  · exact Finset.prod_pos fun k _ => complexFibreMultiplicativeGreen_pos _ _ _ _ _ _ _ _
      (hq hp k).symm
  · exact one_pos

theorem m5ce_log_negCoef (w : InfinitePlace K) (p : RR.Prime C₀)
    (q : ComplexRationalPoint C₀ w.embedding) (hq : m5ceAway C₀ hregular hdim w.embedding p q) :
    Real.log (m5ceNegCoef C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p q) =
      ((RR.arakelovPrimePoints C₀ hregular hdim p w).map fun x =>
        Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
          (hConnected w) x q)).sum := by
  unfold m5ceNegCoef RR.arakelovPrimePoints
  split_ifs with hp
  · rw [Real.log_prod (fun k _ => (complexFibreMultiplicativeGreen_pos _ _ _ _ _ _ _ _
      (hq hp k).symm).ne')]
    exact Fin.sum_univ_fun_getElem _ (fun x => Real.log (complexFibreMultiplicativeGreen C₀
      w.embedding hSmooth (P w) (A w) (hConnected w) x q))
  · simp

/-- **The sum rewrite**: `log coef_q = −Σ_x D_w(x) log G(x, q)` off the support. -/
theorem m5ce_log_listCoef (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding)
    (hq : ∀ p ∈ omega_rel.1.support, m5ceAway C₀ hregular hdim w.embedding p q) :
    Real.log ((omega_rel.1.support.toList.map fun p =>
        (m5ceNegCoef C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p q) ^
          (-omega_rel.1 p)).prod) =
      -arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (m5ceComplexDivisor C hregular hdim omega_rel w) q := by
  let φ : (ComplexRationalPoint C₀ w.embedding →₀ ℤ) →+ ℝ := AddMonoidHom.mk'
    (fun D => arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w) D q)
    (fun a b => arakelovGreenLogNorm_add _ _ _ _ _ _ a b q)
  rw [Finset.prod_map_toList, Real.log_prod (fun p hp => (zpow_pos
    (m5ce_negCoef_pos C hregular hdim hSmooth P A hConnected w p q (hq p hp)) _).ne')]
  change _ = -φ _
  unfold m5ceComplexDivisor
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Real.log_zpow, m5ce_log_negCoef C hregular hdim hSmooth P A hConnected w p q (hq p hp),
    map_zsmul, zsmul_eq_mul, map_list_sum, List.map_map]
  have hl : ((RR.arakelovPrimePoints C₀ hregular hdim p w).map (φ ∘ fun x =>
      Finsupp.single x (1 : ℤ))) = (RR.arakelovPrimePoints C₀ hregular hdim p w).map fun x =>
        Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
          (hConnected w) x q) :=
    List.map_congr_left fun x _ => arakelovGreenLogNorm_single _ _ _ _ _ _ x q
  rw [hl]
  push_cast
  ring

/-! ### 2b': the coordinate of the frame off the support -/

variable (w : InfinitePlace K) (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)

/-- `U_c ∩ ι⁻¹ U_off`. -/
abbrev m5ceKaehlerDom : (complexFibre C₀ w.embedding).Opens :=
  cotangentFrameDom C₀ w.embedding hSmooth c ⊓
    complexFibreι C₀ w.embedding ⁻¹ᵁ m5ceOffOpen C omega_rel

/-- The Kähler image of the unit frame `T_D` of `O(omega_rel)` on `ι⁻¹ U_off`. -/
def m5ceKaehlerUnitSection : Γ((complexFibreMap C₀ w.embedding).kaehler,
    complexFibreι C₀ w.embedding ⁻¹ᵁ m5ceOffOpen C omega_rel) :=
  (omegaAdjKaehlerIso C w.embedding hSmooth).hom.app _
    (((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).map eOmega.hom).app _
      (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit.app
        (RR.divisorSheaf C₀ hregular hdim omega_rel)).app (m5ceOffOpen C omega_rel)
        (m5ceListSection C₀ hregular hdim (m5ceOffOpen C omega_rel) omega_rel.1
          omega_rel.1.support.toList)))

/-- Its cotangent-frame coefficient on `U_c ∩ ι⁻¹ U_off`: a regular function. -/
def m5ceKaehlerCoef : Γ(complexFibre C₀ w.embedding, m5ceKaehlerDom C hSmooth omega_rel w c) :=
  (cotangentFrame C₀ w.embedding hSmooth c).e _ inf_le_left
    ((complexFibreMap C₀ w.embedding).kaehler.presheaf.map (homOfLE inf_le_right).op
      (m5ceKaehlerUnitSection C hregular hdim hSmooth omega_rel eOmega w))

/-- **2b'**: `coord(eOmega⁻¹ dz_c) · b = 1` on `U_c ∩ ι⁻¹ U_off`. -/
theorem m5ce_coord_frame_mul_eval (q : ComplexRationalPoint C₀ w.embedding)
    (hqD : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c)
    (hqU : RR.arakelovComplexPointCenter C₀ w.embedding q ∈ m5ceOffOpen C omega_rel) :
    m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q
        ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).symm
          (arakelovOmegaFrameDifferential C w.embedding hSmooth c q hqD)) *
      RR.m5cePointEval (m5ceKaehlerDom C hSmooth omega_rel w c)
        (m5ceKaehlerCoef C hregular hdim hSmooth omega_rel eOmega w c) q = 1 := by
  have hU : Set.range q.val ⊆ ((complexFibreι C₀ w.embedding ⁻¹ᵁ m5ceOffOpen C omega_rel :
      (complexFibre C₀ w.embedding).Opens) : Set (complexFibre C₀ w.embedding)) := by
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u default]
    exact (RR.arakelovCenter_mem_iff C₀ w.embedding q _).mpr hqU
  have hrD := arakelovOmegaFrame_range C w.embedding hSmooth c q hqD
  have hrW : Set.range q.val ⊆ (m5ceKaehlerDom C hSmooth omega_rel w c :
      Set (complexFibre C₀ w.embedding)) := fun x hx => ⟨hrD hx, hU hx⟩
  set t := m5cePv (complexFibreι C₀ w.embedding) q.val
    (RR.finiteSheafList C₀ hregular hdim omega_rel.1 omega_rel.1.support.toList)
    (m5ceOffOpen C omega_rel) hU
    (m5ceListSection C₀ hregular hdim (m5ceOffOpen C omega_rel) omega_rel.1
      omega_rel.1.support.toList) with ht_def
  have ht : m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q t = 1 :=
    m5ce_listCoordinate_one C₀ hregular hdim w.embedding (m5ceOffOpen C omega_rel) hSmooth (P w)
      (A w) (hConnected w) q hU _ _
      (fun p hp => m5ceOffOpen_disjoint C omega_rel p (Finset.mem_toList.mp hp)) hqU
  let κ := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso (omegaAdjKaehlerIso C w.embedding hSmooth))).toLinearEquiv
  let a := ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).trans κ).trans
    (actualPointCoordinates _ q.val (cotangentFrameDom C₀ w.embedding hSmooth c)
      (m5cePointLift q.val _ hrD) (m5cePointLift_fac q.val _ hrD)
      (cotangentFrame C₀ w.embedding hSmooth c))
  have hav : a ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).symm
      (arakelovOmegaFrameDifferential C w.embedding hSmooth c q hqD)) = 1 := by
    simp only [a, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    unfold arakelovOmegaFrameDifferential
    rw [LinearEquiv.apply_symm_apply]
    exact actualPointCoordinates_generator _ _ _ _ _ hrD _
  have hat : a t = RR.m5cePointEval (m5ceKaehlerDom C hSmooth omega_rel w c)
      (m5ceKaehlerCoef C hregular hdim hSmooth omega_rel eOmega w c) q := by
    have h1 : (m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q) t =
        geometricComplexPointSection (complexLine C₀ w.embedding (omegaAdj C)) q.val _ hU
          (((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).map eOmega.hom).app _
            (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit.app
              (RR.divisorSheaf C₀ hregular hdim omega_rel)).app (m5ceOffOpen C omega_rel)
              (m5ceListSection C₀ hregular hdim (m5ceOffOpen C omega_rel) omega_rel.1
                omega_rel.1.support.toList))) := by
      unfold m5ceOmegaFibreEquiv
      erw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom]
      exact pointMap_section _ _ _ _ _
    have h2 : κ ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q) t) =
        geometricComplexPointSection (complexFibreMap C₀ w.embedding).kaehler q.val _ hU
          (m5ceKaehlerUnitSection C hregular hdim hSmooth omega_rel eOmega w) := by
      rw [h1]
      simp only [κ]
      erw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Functor.mapIso_hom]
      exact pointMap_section _ _ _ _ _
    simp only [a, LinearEquiv.trans_apply]
    rw [h2, arakelovPointCoordinates_section _ q.val _ _ (m5ceKaehlerDom C hSmooth omega_rel w c)
      inf_le_left inf_le_right _ _ hrW, RR.m5cePointEval_of_mem _ _ q (hrW ⟨default, rfl⟩) hrW]
    rfl
  have hat0 : a t ≠ 0 := fun h0 => by
    have h00 : t = 0 := a.injective (h0.trans (map_zero a).symm)
    rw [h00, map_zero] at ht
    exact zero_ne_one ht
  rw [RR.m5ce_coord_ratio _ a _ t hat0, ht, hav, ← hat, one_mul, one_div,
    inv_mul_cancel₀ hat0]

/-- **`ℓ_c` off the support**: `ℓ_c = log ‖e^{−ω_w} / b‖ + log ‖1_{D_w}‖_G`. -/
theorem m5ce_greenFrameLogNorm_off (q : ComplexRationalPoint C₀ w.embedding)
    (hqD : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c)
    (hqU : RR.arakelovComplexPointCenter C₀ w.embedding q ∈ m5ceOffOpen C omega_rel) :
    m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q =
      Real.log ‖((Real.exp (-(omega_rel.2 w)) : ℝ) : ℂ) *
        (RR.m5cePointEval (m5ceKaehlerDom C hSmooth omega_rel w c)
          (m5ceKaehlerCoef C hregular hdim hSmooth omega_rel eOmega w c) q)⁻¹‖ +
      arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (m5ceComplexDivisor C hregular hdim omega_rel w) q := by
  have hmul := m5ce_coord_frame_mul_eval C hregular hdim hSmooth P A hConnected omega_rel eOmega
    w c q hqD hqU
  have hne := right_ne_zero_of_mul_eq_one hmul
  have hcoord := eq_inv_of_mul_eq_one_left hmul
  have hq : ∀ p ∈ omega_rel.1.support, m5ceAway C₀ hregular hdim w.embedding p q := fun p hp =>
    m5ce_away_of_disjoint C₀ hregular hdim w.embedding p _ (m5ceOffOpen_disjoint C omega_rel p hp)
      q hqU
  have hcoef := m5ce_listCoef_away C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
    omega_rel.1 omega_rel.1.support.toList q (fun p hp => hq p (Finset.mem_toList.mp hp))
  have hpos := m5ce_greenCoefficient_pos C hregular hdim hSmooth P A hConnected omega_rel w q
  have hlog := m5ce_log_listCoef C hregular hdim hSmooth P A hConnected omega_rel w q hq
  unfold m5ceGreenFrameLogNorm
  rw [dif_pos hqD]
  unfold m5ceGreenNorm
  rw [m5ce_greenListNorm_eq, hcoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_div_assoc,
    Real.log_div (mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (inv_ne_zero hne)))
      hpos.ne']
  change _ - Real.log (RR.PointGreenDatum.coefficient C₀ w.embedding _) = _
  rw [hcoef, hlog]
  ring

/-- **The local form of `ArakelovOmegaRelGreenFrameLocalForm` at every `y` over `U_off`.** -/
theorem m5ce_greenFrameLocalForm_off (y : ComplexRationalPoint C₀ w.embedding)
    (hyc : y.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c)
    (hyU : RR.arakelovComplexPointCenter C₀ w.embedding y ∈ m5ceOffOpen C omega_rel) :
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
  set V := m5ceKaehlerDom C hSmooth omega_rel w c with hV
  set b := m5ceKaehlerCoef C hregular hdim hSmooth omega_rel eOmega w c with hb
  obtain ⟨WR, hWRo, hyWR, -, R, hRc, hR⟩ :=
    m5ce_greenRegularPart C w.embedding hSmooth (P w) (A w) (hConnected w) y
  have hy0 : RR.m5cePointEval V b y ≠ 0 := right_ne_zero_of_mul_eq_one
    (m5ce_coord_frame_mul_eval C hregular hdim hSmooth P A hConnected omega_rel eOmega w c y hyc hyU)
  let F : ComplexRationalPoint C₀ w.embedding → ℂ := fun q =>
    ((Real.exp (-(omega_rel.2 w)) : ℝ) : ℂ) * (RR.m5cePointEval V b q)⁻¹
  have hyV : y.val default ∈ V := ⟨hyc, (RR.arakelovCenter_mem_iff C₀ w.embedding y _).mpr hyU⟩
  have hF : RR.M5ceChartAnalyticAt C₀ w.embedding hSmooth y F :=
    (RR.m5ce_chartAnalyticAt_const (hSmooth := hSmooth) y _).mul
      ((RR.m5ce_chartAnalyticAt_pointEval V b y hyV).inv hy0)
  have hFy : F y ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (inv_ne_zero hy0)
  have hSo : IsOpen ({q : ComplexRationalPoint C₀ w.embedding | q.val default ∈ V} ∩ WR) :=
    (complexRationalPoint_isOpen_preimage_open C₀ w.embedding V).inter hWRo
  obtain ⟨H, W, hWo, hyW, hWS, hWs, hHim, hHre, hLF⟩ :=
    RR.m5ce_logNorm_harmonic_of_chartAnalyticAt (A w) hF hFy _ hSo ⟨hyV, hyWR⟩
  have hqV : ∀ q ∈ W, q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c ∧
      RR.arakelovComplexPointCenter C₀ w.embedding q ∈ m5ceOffOpen C omega_rel := fun q hq =>
    ⟨(hWS hq).1.1, (RR.arakelovCenter_mem_iff C₀ w.embedding q _).mp (hWS hq).1.2⟩
  have hyD : y ∉ D.support := m5ceComplexDivisor_eq_zero_of_off C hregular hdim omega_rel w y hyU
  refine ⟨W, hWo, hyW, fun q hq => (hqV q hq).1, hWs, fun x hx hxW => absurd hx
    (m5ceComplexDivisor_eq_zero_of_off C hregular hdim omega_rel w x (hqV x hxW).2), H, R, hHim,
    hLF, hRc, fun q hq hqy => hR q (hWS hq).2 hqy, fun q hq => ?_⟩
  rw [m5ce_greenFrameLogNorm_off C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q
    (hqV q hq).1 (hqV q hq).2, hHre q hq, Finsupp.notMem_support_iff.mp hyD,
    Finset.erase_eq_of_notMem hyD]
  simp only [F, Int.cast_zero, zero_mul, add_zero]
  unfold arakelovGreenLogNorm
  rw [Finsupp.sum]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
