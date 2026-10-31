import FaltingsRRM5ceGreenSupportNegative
import FaltingsNoetherTheorem6Lambda

/-! # M5ce-close CLOSED: `ArakelovOmegaRelGreenContinuous` is a theorem

* Generic: `m5ce_pv_res` (point values do not change under restriction),
  `m5ce_pv_frame_ne_zero` (a local frame of a line bundle has nonzero point values).
* `M5ceFrameAt M d y`: a section `s` of `M` near the centre of `y` with `pv_y s ≠ 0` whose
  Green norm `m5ceDatumNorm M d U s` is continuous at `y`. Closed under restriction
  (`m5ce_frame_res`) and tensor products of the datum (`m5ce_frameAt_tensor`).
* (Fr)+(N) `m5ce_negativeFrameAt`, (P) `m5ce_positiveFrameAt` (dual relation with a negative
  frame), unit, (T) `m5ce_powerFrameAt`, `m5ce_intFrameAt`, **`m5ce_listFrameAt`**: every
  `O(D) = finiteSheafList d ps` (general `d, ps`) has a Green frame at every point.
* (F) `m5ce_coord_section_eq`: the Green coordinate of the point value of a section `s` of
  `O(omega_rel)` is `b(q) ·` the coordinate of `eOmega⁻¹(dz_c)`, `b` a regular function; hence
  **`arakelovOmegaRelGreenContinuous_holds`** (no hypotheses beyond the M5ce data),
  `arakelovOmegaRelGreenAdmissible_holds` (when `μ_A(X_w) = 1`), and
  **`arakelovOmegaLogRatioConstant_muAr_closed`** (M5ce-close at `μ_Ar` without the Green Props).
* For an arbitrary iso `e : O(D) ≅ O_X`: the ratio `m5ceIsoRatio` of the trivial metric (through
  `e`) to the Green metric, `m5ce_isoRatio_pos`, `m5ce_isoRatio_spec`, `m5ce_isoRatio_continuousAt`
  (a first step towards `ArakelovPrincipalGreenIsometry`; see UPDATE 4 in
  rr/FaltingsRRM5ceGreenLocalForm.lean for what remains).
* **`faltingsNoether_theorem6_lambda_closed`**: `faltingsNoether_theorem6_lambda` without the two
  M5ce-close Props `ArakelovOmegaRelGreenAdmissible` / `ArakelovOmegaRelGreenContinuous`.

Private names of other modules are used only through the macros below.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Faltings.RootCoordinateRefinement ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open scoped Classical BigOperators Topology TensorProduct

local macro "nfm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nln%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Generic: restriction and frames -/

section Generic
variable {X Y : Scheme.{0}}

/-- **Point values do not change under restriction.** -/
theorem m5ce_pv_res (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y) (M : X.Modules)
    {U W : X.Opens} (hWU : W ≤ U) (hW : Set.range p ⊆ ((f ⁻¹ᵁ W : Y.Opens) : Set Y))
    (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (s : Γ(M, U)) :
    m5cePv f p M W hW (M.presheaf.map (homOfLE hWU).op s) = m5cePv f p M U hU s := by
  have hW' : Set.range (p ≫ f) ⊆ (W : Set X) := by
    rintro _ ⟨u, rfl⟩; exact hW ⟨u, rfl⟩
  have hU' : Set.range (p ≫ f) ⊆ (U : Set X) := fun _ hx => hWU (hW' hx)
  have h1 := pointSection_comp f M p W hW hW' (M.presheaf.map (homOfLE hWU).op s)
  have h2 := pointSection_comp f M p U hU hU' s
  rw [geometricComplexPointSection_restrict M (p ≫ f) U W hWU hW'] at h1
  apply ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullbackComp p f).app M)).toLinearEquiv.injective
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply]
  exact h1.trans h2.symm

/-- **(Fr) A local frame has nonzero point values.** -/
theorem m5ce_pv_frame_ne_zero (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y) (M : X.Modules)
    (U : X.Opens) (B : ModuleTrivialOn M U) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) :
    m5cePv f p M U hU ((B.e U le_rfl).symm 1) ≠ 0 := by
  intro h0
  have hU' : Set.range (p ≫ f) ⊆ (U : Set X) := by
    rintro _ ⟨u, rfl⟩; exact hU ⟨u, rfl⟩
  have h := pointSection_comp f M p U hU hU' ((B.e U le_rfl).symm 1)
  have hg := actualPointCoordinates_generator M (p ≫ f) U (m5cePointLift (p ≫ f) U hU')
    (m5cePointLift_fac _ _ hU') hU' B
  rw [← h] at hg
  have h0' : geometricComplexPointSection ((Scheme.Modules.pullback f).obj M) p (f ⁻¹ᵁ U) hU
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U
        ((B.e U le_rfl).symm 1)) = 0 := h0
  rw [h0', map_zero, map_zero] at hg
  exact zero_ne_one hg

end Generic

/-! ### Green frames -/

section Frame
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance m5ceCDTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The coefficient of a Green datum is positive. -/
theorem m5ce_datumCoef_pos {M : C.X.Modules} {q : ComplexRationalPoint C σ}
    (d : RR.PointGreenDatum C σ M q) : 0 < RR.PointGreenDatum.coefficient C σ d :=
  (nfm% ActualRRPointGreenDatum.coefficient_pos) d

/-- **A Green frame at `y`**: a section near the centre of `y`, nonvanishing at `y`, whose Green
norm is continuous at `y`. -/
def M5ceFrameAt (M : C.X.Modules) (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (y : ComplexRationalPoint C σ) : Prop :=
  letI := complexRationalPointTopology C σ
  ∃ (U : C.X.Opens) (hyU : RR.arakelovComplexPointCenter C σ y ∈ U) (s : Γ(M, U)),
    m5cePv (complexFibreι C σ) y.val M U (m5ce_range_of_center C σ U y hyU) s ≠ 0 ∧
    ContinuousAt (m5ceDatumNorm C σ M d U s) y

theorem m5ce_isOpen_center (U : C.X.Opens) :
    IsOpen {q : ComplexRationalPoint C σ | RR.arakelovComplexPointCenter C σ q ∈ U} := by
  have h := complexRationalPoint_isOpen_preimage_open C σ (complexFibreι C σ ⁻¹ᵁ U)
  convert h using 1
  ext q
  exact (RR.arakelovCenter_mem_iff C σ q U).symm

theorem m5ce_datumNorm_res (M : C.X.Modules)
    (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q) {U W : C.X.Opens}
    (hWU : W ≤ U) (s : Γ(M, U)) (q : ComplexRationalPoint C σ)
    (hq : RR.arakelovComplexPointCenter C σ q ∈ W) :
    m5ceDatumNorm C σ M d W (M.presheaf.map (homOfLE hWU).op s) q = m5ceDatumNorm C σ M d U s q := by
  rw [m5ceDatumNorm_of_mem C σ M d W _ q hq (m5ce_range_of_center C σ W q hq),
    m5ceDatumNorm_of_mem C σ M d U s q (hWU hq) (m5ce_range_of_center C σ U q (hWU hq)),
    m5ce_pv_res (complexFibreι C σ) q.val M hWU _ (m5ce_range_of_center C σ U q (hWU hq))]

/-- Frames restrict. -/
theorem m5ce_frame_res (M : C.X.Modules)
    (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (y : ComplexRationalPoint C σ) {U W : C.X.Opens} (hWU : W ≤ U)
    (hyW : RR.arakelovComplexPointCenter C σ y ∈ W) (s : Γ(M, U))
    (hs : m5cePv (complexFibreι C σ) y.val M U (m5ce_range_of_center C σ U y (hWU hyW)) s ≠ 0)
    (hc : ContinuousAt (m5ceDatumNorm C σ M d U s) y) :
    m5cePv (complexFibreι C σ) y.val M W (m5ce_range_of_center C σ W y hyW)
        (M.presheaf.map (homOfLE hWU).op s) ≠ 0 ∧
      ContinuousAt (m5ceDatumNorm C σ M d W (M.presheaf.map (homOfLE hWU).op s)) y := by
  refine ⟨?_, ?_⟩
  · rw [m5ce_pv_res (complexFibreι C σ) y.val M hWU _ (m5ce_range_of_center C σ U y (hWU hyW))]
    exact hs
  · refine hc.congr ?_
    filter_upwards [(m5ce_isOpen_center C σ W).mem_nhds hyW] with q hq
    exact (m5ce_datumNorm_res C σ M d hWU s q hq).symm

/-- **Tensor products of frames.** -/
theorem m5ce_frameAt_tensor (M N T : C.X.Modules)
    (dM : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (dN : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ N q)
    (dT : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ T q)
    (y : ComplexRationalPoint C σ) (hM : M5ceFrameAt C σ M dM y) (hN : M5ceFrameAt C σ N dN y)
    (t : ∀ U : C.X.Opens, Γ(M, U) → Γ(N, U) → Γ(T, U))
    (hcoord : ∀ (U : C.X.Opens) (a : Γ(M, U)) (b : Γ(N, U)) (q : ComplexRationalPoint C σ)
      (hq : RR.arakelovComplexPointCenter C σ q ∈ U),
      RR.PointGreenDatum.coordinate C σ (dT q)
          (m5cePv (complexFibreι C σ) q.val T U (m5ce_range_of_center C σ U q hq) (t U a b)) =
        RR.PointGreenDatum.coordinate C σ (dM q)
            (m5cePv (complexFibreι C σ) q.val M U (m5ce_range_of_center C σ U q hq) a) *
          RR.PointGreenDatum.coordinate C σ (dN q)
            (m5cePv (complexFibreι C σ) q.val N U (m5ce_range_of_center C σ U q hq) b))
    (hcoef : ∀ q, RR.PointGreenDatum.coefficient C σ (dT q) =
      RR.PointGreenDatum.coefficient C σ (dM q) * RR.PointGreenDatum.coefficient C σ (dN q)) :
    M5ceFrameAt C σ T dT y := by
  obtain ⟨U₁, hy₁, a₁, ha₁, hca₁⟩ := hM
  obtain ⟨U₂, hy₂, b₂, hb₂, hcb₂⟩ := hN
  have hyU : RR.arakelovComplexPointCenter C σ y ∈ U₁ ⊓ U₂ := ⟨hy₁, hy₂⟩
  obtain ⟨ha, hca⟩ := m5ce_frame_res C σ M dM y (inf_le_left : U₁ ⊓ U₂ ≤ U₁) hyU a₁ ha₁ hca₁
  obtain ⟨hb, hcb⟩ := m5ce_frame_res C σ N dN y (inf_le_right : U₁ ⊓ U₂ ≤ U₂) hyU b₂ hb₂ hcb₂
  set a := M.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op a₁
  set b := N.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op b₂
  refine ⟨U₁ ⊓ U₂, hyU, t _ a b, ?_, ?_⟩
  · intro h0
    have h := hcoord _ a b y hyU
    rw [h0, map_zero] at h
    exact mul_ne_zero ((LinearEquiv.map_ne_zero_iff _).mpr ha)
      ((LinearEquiv.map_ne_zero_iff _).mpr hb) h.symm
  · refine (hca.mul hcb).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply]
    unfold m5ceDatumNorm
    by_cases hq : RR.arakelovComplexPointCenter C σ q ∈ U₁ ⊓ U₂
    · rw [dif_pos hq, dif_pos hq, dif_pos hq, hcoord _ a b q hq, hcoef, norm_mul,
        mul_div_mul_comm]
    · rw [dif_neg hq, dif_neg hq, dif_neg hq, zero_mul]

/-- **The unit frame.** -/
theorem m5ce_unitFrameAt (y : ComplexRationalPoint C σ) :
    M5ceFrameAt C σ (SheafOfModules.unit C.X.ringCatSheaf)
      (fun q => (nfm% actualRRUnitPointGreenDatum) C σ q) y := by
  have hone : ∀ q (hq : RR.arakelovComplexPointCenter C σ q ∈ (⊤ : C.X.Opens)),
      RR.PointGreenDatum.coordinate C σ ((nfm% actualRRUnitPointGreenDatum) C σ q)
        (m5cePv (complexFibreι C σ) q.val _ ⊤ (m5ce_range_of_center C σ ⊤ q hq)
          (1 : Γ(C.X, ⊤))) = 1 := by
    intro q hq
    rw [(nfm% actualRRUnitPointGreenDatum.eq_1)]
    exact (m5ce_unitCoord_pointSection (complexFibreι C σ) q.val ⊤ _ 1).trans
      (by rw [map_one, map_one])
  refine ⟨⊤, trivial, (1 : Γ(C.X, ⊤)), ?_, ?_⟩
  · intro h0
    have h := hone y trivial
    rw [h0, map_zero] at h
    exact zero_ne_one h
  · refine (continuousAt_const (y := (1 : ℝ))).congr (Eventually.of_forall fun q => ?_)
    rw [m5ceDatumNorm_of_mem C σ _ _ ⊤ _ q trivial (m5ce_range_of_center C σ ⊤ q trivial), hone q trivial,
      norm_one]
    rw [(nfm% actualRRUnitPointGreenDatum.eq_1)]
    exact (div_one 1).symm

end Frame

/-! ### The frames of `O(D)` -/

section Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceCDTopologyW :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))

/-- **(Fr)+(N) The negative frame.** -/
theorem m5ce_negativeFrameAt (p : RR.Prime C₀) (y : ComplexRationalPoint C₀ w.embedding) :
    M5ceFrameAt C₀ w.embedding (RR.primeNegative C₀ p)
      (fun q => RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p q) y := by
  obtain ⟨U, hyU, ⟨B⟩⟩ := ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
    (RR.primeNegative_locallyRankOne C₀ hregular hdim p)
    (RR.arakelovComplexPointCenter C₀ w.embedding y)
  exact ⟨U, hyU, (B.e U le_rfl).symm 1, m5ce_pv_frame_ne_zero _ _ _ U B _,
    m5ce_negativeNorm_continuousAt C hregular hdim hSmooth w P A hConnected p y U hyU _⟩

theorem m5ce_positiveCoef_eq (p : RR.Prime C₀) (q : ComplexRationalPoint C₀ w.embedding) :
    RR.PointGreenDatum.coefficient C₀ w.embedding
        (RR.primePositivePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected p q) =
      (RR.PointGreenDatum.coefficient C₀ w.embedding
        (RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected p
          q))⁻¹ := by
  dsimp only [RR.PointGreenDatum.coefficient, RR.primePositivePointGreenDatum,
    RR.primeNegativePointGreenDatum]
  rw [RR.primePositivePointGreenDatum_eq_1]

/-- **(P) The positive frame**, through the dual relation with a negative frame. -/
theorem m5ce_positiveFrameAt (p : RR.Prime C₀) (y : ComplexRationalPoint C₀ w.embedding) :
    M5ceFrameAt C₀ w.embedding (RR.primePositive C₀ hregular hdim p)
      (fun q => RR.primePositivePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p q) y := by
  obtain ⟨U₁, hy₁, e₁, he₁, hce₁⟩ :=
    m5ce_negativeFrameAt C hregular hdim hSmooth w P A hConnected p y
  obtain ⟨U₂, hy₂, ⟨B⟩⟩ := ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
    (RR.primePositive_locallyRankOne C₀ hregular hdim p)
    (RR.arakelovComplexPointCenter C₀ w.embedding y)
  have hyU : RR.arakelovComplexPointCenter C₀ w.embedding y ∈ U₁ ⊓ U₂ := ⟨hy₁, hy₂⟩
  obtain ⟨he, hce⟩ := m5ce_frame_res C₀ w.embedding _ _ y (inf_le_left : U₁ ⊓ U₂ ≤ U₁) hyU e₁ he₁
    hce₁
  set e := (RR.primeNegative C₀ p).presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op e₁
  set s := (RR.primePositive C₀ hregular hdim p).presheaf.map
    (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op ((B.e U₂ le_rfl).symm 1)
  have hs : m5cePv (complexFibreι C₀ w.embedding) y.val _ (U₁ ⊓ U₂)
      (m5ce_range_of_center C₀ w.embedding _ y hyU) s ≠ 0 := by
    rw [m5ce_pv_res (complexFibreι C₀ w.embedding) y.val _ _ _
      (m5ce_range_of_center C₀ w.embedding U₂ y hy₂)]
    exact m5ce_pv_frame_ne_zero _ _ _ U₂ B _
  have hNe : m5ceDatumNorm C₀ w.embedding _ (fun q => RR.primeNegativePointGreenDatum C₀ hregular
      hdim w.embedding hSmooth P A hConnected p q) (U₁ ⊓ U₂) e y ≠ 0 := by
    rw [m5ceDatumNorm_of_mem C₀ w.embedding _ _ _ e y hyU
      (m5ce_range_of_center C₀ w.embedding _ y hyU)]
    exact div_ne_zero (norm_ne_zero_iff.mpr ((LinearEquiv.map_ne_zero_iff _).mpr he))
      (m5ce_datumCoef_pos _ _ _).ne'
  have hyV : y.val default ∈ complexFibreι C₀ w.embedding ⁻¹ᵁ (U₁ ⊓ U₂) :=
    (RR.arakelovCenter_mem_iff C₀ w.embedding y _).mpr hyU
  refine ⟨U₁ ⊓ U₂, hyU, s, hs, ?_⟩
  have hF : ContinuousAt (fun q => ‖RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ (U₁ ⊓ U₂))
      ((complexFibreι C₀ w.embedding).app (U₁ ⊓ U₂)
        (((nln% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p).hom.app (U₁ ⊓ U₂)
          (sheafTensorSection _ _ (U₁ ⊓ U₂) (e ⊗ₜ[Γ(C.X, U₁ ⊓ U₂)] s)))) q‖ /
      m5ceDatumNorm C₀ w.embedding _ (fun q => RR.primeNegativePointGreenDatum C₀ hregular
        hdim w.embedding hSmooth P A hConnected p q) (U₁ ⊓ U₂) e q) y :=
    (m5ce_pointEval_continuousAt C₀ w.embedding hSmooth _ _ y hyV).norm.div hce hNe
  refine hF.congr ?_
  filter_upwards [(m5ce_isOpen_center C₀ w.embedding (U₁ ⊓ U₂)).mem_nhds hyU,
    hce.eventually_ne hNe] with q hq hq0
  have hU := m5ce_range_of_center C₀ w.embedding _ q hq
  have hqV := (RR.arakelovCenter_mem_iff C₀ w.embedding q _).mpr hq
  have h1 := m5ce_positiveCoordinate_pointSection C₀ hregular hdim w.embedding hSmooth P A
    hConnected p q (U₁ ⊓ U₂) hU e s
  rw [m5ceDatumNorm_of_mem C₀ w.embedding _ _ _ e q hq hU] at hq0 ⊢
  rw [m5ceDatumNorm_of_mem C₀ w.embedding _ _ _ s q hq hU, RR.m5cePointEval_of_mem _ _ q hqV hU,
    ← h1, m5ce_positiveCoef_eq C hregular hdim hSmooth w P A hConnected p q, norm_mul]
  have hχ : ‖RR.PointGreenDatum.coordinate C₀ w.embedding
      (RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected p q)
      (m5cePv (complexFibreι C₀ w.embedding) q.val _ (U₁ ⊓ U₂) hU e)‖ ≠ 0 := fun h0 =>
    hq0 (by rw [h0, zero_div])
  have hc := (m5ce_datumCoef_pos C₀ w.embedding
    (RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected p q)).ne'
  field_simp

/-- **(T) Signed powers.** -/
theorem m5ce_powerFrameAt (p : RR.Prime C₀) (positive : Bool) (n : ℕ)
    (y : ComplexRationalPoint C₀ w.embedding) :
    M5ceFrameAt C₀ w.embedding (RR.primePower C₀ hregular hdim p positive n)
      (fun q => RR.primePowerPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p positive n q) y := by
  induction n with
  | zero => exact m5ce_unitFrameAt C₀ w.embedding y
  | succ n ih =>
    cases positive
    · refine m5ce_frameAt_tensor C₀ w.embedding (RR.primeNegative C₀ p)
        (RR.primePower C₀ hregular hdim p false n) _ _ _ _ y
        (m5ce_negativeFrameAt C hregular hdim hSmooth w P A hConnected p y) ih
        (fun U a b => sheafTensorSection _ _ U (a ⊗ₜ[Γ(C.X, U)] b)) ?_ ?_
      · intro U a b q hq
        dsimp only [RR.PointGreenDatum.coordinate, RR.primePowerPointGreenDatum,
          RR.primeNegativePointGreenDatum]
        rw [RR.primePowerPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
        dsimp only
        rw [(nst% actualRRArithmeticTensorPointCoordinates.eq_1)]
        exact m5ce_tensorCoord_pv (complexFibreι C₀ w.embedding) q.val _ _ _ _ _ _ U _ a b
      · intro q
        dsimp only [RR.PointGreenDatum.coefficient, RR.primePowerPointGreenDatum,
          RR.primeNegativePointGreenDatum]
        rw [RR.primePowerPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
    · refine m5ce_frameAt_tensor C₀ w.embedding (RR.primePositive C₀ hregular hdim p)
        (RR.primePower C₀ hregular hdim p true n) _ _ _ _ y
        (m5ce_positiveFrameAt C hregular hdim hSmooth w P A hConnected p y) ih
        (fun U a b => sheafTensorSection _ _ U (a ⊗ₜ[Γ(C.X, U)] b)) ?_ ?_
      · intro U a b q hq
        dsimp only [RR.PointGreenDatum.coordinate, RR.primePowerPointGreenDatum,
          RR.primePositivePointGreenDatum]
        rw [RR.primePowerPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
        dsimp only
        rw [(nst% actualRRArithmeticTensorPointCoordinates.eq_1)]
        exact m5ce_tensorCoord_pv (complexFibreι C₀ w.embedding) q.val _ _ _ _ _ _ U _ a b
      · intro q
        dsimp only [RR.PointGreenDatum.coefficient, RR.primePowerPointGreenDatum,
          RR.primePositivePointGreenDatum]
        rw [RR.primePowerPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]

/-- **(T) Integer multiples.** -/
theorem m5ce_intFrameAt (p : RR.Prime C₀) (z : ℤ) (y : ComplexRationalPoint C₀ w.embedding) :
    M5ceFrameAt C₀ w.embedding (RR.integerPrimeSheaf C₀ hregular hdim p z)
      (fun q => RR.integerPrimePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p z q) y := by
  cases z with
  | ofNat n => exact m5ce_powerFrameAt C hregular hdim hSmooth w P A hConnected p true n y
  | negSucc n => exact m5ce_powerFrameAt C hregular hdim hSmooth w P A hConnected p false (n + 1) y

/-- **(T) Every `O(D) = finiteSheafList d ps` has a Green frame at every point.** -/
theorem m5ce_listFrameAt (d : RR.Prime C₀ →₀ ℤ) (ps : List (RR.Prime C₀))
    (y : ComplexRationalPoint C₀ w.embedding) :
    M5ceFrameAt C₀ w.embedding (RR.finiteSheafList C₀ hregular hdim d ps)
      (fun q => RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected d ps q) y := by
  induction ps with
  | nil => exact m5ce_unitFrameAt C₀ w.embedding y
  | cons p ps ih =>
    refine m5ce_frameAt_tensor C₀ w.embedding (RR.integerPrimeSheaf C₀ hregular hdim p (d p))
      (RR.finiteSheafList C₀ hregular hdim d ps) _ _ _ _ y
      (m5ce_intFrameAt C hregular hdim hSmooth w P A hConnected p (d p) y) ih
      (fun U a b => sheafTensorSection _ _ U (a ⊗ₜ[Γ(C.X, U)] b)) ?_ ?_
    · intro U a b q hq
      dsimp only [RR.PointGreenDatum.coordinate, RR.finiteSheafListPointGreenDatum,
        RR.integerPrimePointGreenDatum]
      rw [RR.finiteSheafListPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
      dsimp only
      rw [(nst% actualRRArithmeticTensorPointCoordinates.eq_1)]
      exact m5ce_tensorCoord_pv (complexFibreι C₀ w.embedding) q.val _ _ _ _ _ _ U _ a b
    · intro q
      dsimp only [RR.PointGreenDatum.coefficient, RR.finiteSheafListPointGreenDatum,
        RR.integerPrimePointGreenDatum]
      rw [RR.finiteSheafListPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]

/-- The unit coordinate (the two unit pull-backs) of the point fibre of `O_X` at `q`. -/
abbrev m5ceUnitCoord (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (SheafOfModules.unit C.X.ringCatSheaf)) q.val ≃ₗ[ℂ] ℂ :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso (pullbackUnitIso (complexFibreι C₀ w.embedding)) ≪≫
      pullbackUnitIso q.val) ≪≫ geometricComplexUnitFibreIso).toLinearEquiv

/-- The point-fibre map of an iso `e : O(D) ≅ O_X`. -/
abbrev m5ceIsoFibre (d : RR.Prime C₀ →₀ ℤ) (ps : List (RR.Prime C₀))
    (e : RR.finiteSheafList C₀ hregular hdim d ps ≅ SheafOfModules.unit C.X.ringCatSheaf)
    (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (RR.finiteSheafList C₀ hregular hdim d ps)) q.val ≃ₗ[ℂ]
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (SheafOfModules.unit C.X.ringCatSheaf)) q.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso
      ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso e))).toLinearEquiv

/-- **The ratio of the trivial metric (through `e`) to the Green metric of `O(D)`** at `q`. -/
def m5ceIsoRatio (d : RR.Prime C₀ →₀ ℤ) (ps : List (RR.Prime C₀))
    (e : RR.finiteSheafList C₀ hregular hdim d ps ≅ SheafOfModules.unit C.X.ringCatSheaf)
    (q : ComplexRationalPoint C₀ w.embedding) : ℝ :=
  ‖m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q
      ((RR.PointGreenDatum.coordinate C₀ w.embedding
        (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected d ps
          q)).symm 1))‖ *
    RR.PointGreenDatum.coefficient C₀ w.embedding
      (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected d ps q)

theorem m5ce_isoRatio_pos (d : RR.Prime C₀ →₀ ℤ) (ps : List (RR.Prime C₀))
    (e : RR.finiteSheafList C₀ hregular hdim d ps ≅ SheafOfModules.unit C.X.ringCatSheaf)
    (q : ComplexRationalPoint C₀ w.embedding) :
    0 < m5ceIsoRatio C hregular hdim hSmooth w P A hConnected d ps e q := by
  refine mul_pos (norm_pos_iff.mpr ?_) (m5ce_datumCoef_pos _ _ _)
  rw [LinearEquiv.map_ne_zero_iff, LinearEquiv.map_ne_zero_iff, LinearEquiv.map_ne_zero_iff]
  exact one_ne_zero

/-- **The ratio relates the two metrics**: `|e(v)| = ρ(q) · ‖v‖_Green` for every `v`. -/
theorem m5ce_isoRatio_spec (d : RR.Prime C₀ →₀ ℤ) (ps : List (RR.Prime C₀))
    (e : RR.finiteSheafList C₀ hregular hdim d ps ≅ SheafOfModules.unit C.X.ringCatSheaf)
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj
      (RR.finiteSheafList C₀ hregular hdim d ps)) q.val) :
    coreNorm (actualRRUnitGreenCore C₀ w.embedding q) (m5ceIsoFibre C hregular hdim w d ps e q v) =
      m5ceIsoRatio C hregular hdim hSmooth w P A hConnected d ps e q *
        coreNorm (actualRRFiniteSheafListPointCore C₀ hregular hdim w.embedding hSmooth P A
          hConnected d ps q) v := by
  set χ := RR.PointGreenDatum.coordinate C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected d ps q)
  set c := RR.PointGreenDatum.coefficient C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected d ps q)
  have hc : c ≠ 0 := (m5ce_datumCoef_pos _ _ _).ne'
  have hv : v = χ v • χ.symm 1 := by
    apply χ.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hL : coreNorm (actualRRFiniteSheafListPointCore C₀ hregular hdim w.embedding hSmooth P A
      hConnected d ps q) v = ‖χ v‖ / c := by
    unfold actualRRFiniteSheafListPointCore
    rw [(nfm% actualRRPointGreenDatumCore.eq_1), m5ce_coreNorm_weighted]
  have hU : ∀ x, coreNorm (actualRRUnitGreenCore C₀ w.embedding q) x = ‖m5ceUnitCoord C w q x‖ := by
    intro x
    unfold actualRRUnitGreenCore
    rw [(nfm% actualRRPointGreenDatumCore.eq_1), m5ce_coreNorm_weighted,
      (nfm% actualRRUnitPointGreenDatum.eq_1)]
    exact div_one _
  have hρ : m5ceIsoRatio C hregular hdim hSmooth w P A hConnected d ps e q =
      ‖m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q (χ.symm 1))‖ * c := rfl
  have hE : m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q v) =
      χ v * m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q (χ.symm 1)) := by
    conv_lhs => rw [hv]
    rw [map_smul, map_smul, smul_eq_mul]
  rw [hL, hU, hρ, hE, norm_mul]
  field_simp

/-- **The ratio is continuous** (from the Green frames of `O(D)`, general `d, ps`). -/
theorem m5ce_isoRatio_continuousAt (d : RR.Prime C₀ →₀ ℤ) (ps : List (RR.Prime C₀))
    (e : RR.finiteSheafList C₀ hregular hdim d ps ≅ SheafOfModules.unit C.X.ringCatSheaf)
    (y : ComplexRationalPoint C₀ w.embedding) :
    ContinuousAt (m5ceIsoRatio C hregular hdim hSmooth w P A hConnected d ps e) y := by
  obtain ⟨U, hyU, s, hs, hcs⟩ := m5ce_listFrameAt C hregular hdim hSmooth w P A hConnected d ps y
  set N := m5ceDatumNorm C₀ w.embedding _ (fun q => RR.finiteSheafListPointGreenDatum C₀ hregular
    hdim w.embedding hSmooth P A hConnected d ps q) U s with hN_def
  have hNy : N y ≠ 0 := by
    rw [hN_def, m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s y hyU
      (m5ce_range_of_center C₀ w.embedding U y hyU)]
    exact div_ne_zero (norm_ne_zero_iff.mpr ((LinearEquiv.map_ne_zero_iff _).mpr hs))
      (m5ce_datumCoef_pos _ _ _).ne'
  have hyV : y.val default ∈ complexFibreι C₀ w.embedding ⁻¹ᵁ U :=
    (RR.arakelovCenter_mem_iff C₀ w.embedding y U).mpr hyU
  have hF : ContinuousAt (fun q => ‖RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U)
      ((complexFibreι C₀ w.embedding).app U (e.hom.app U s)) q‖ / N q) y :=
    (m5ce_pointEval_continuousAt C₀ w.embedding hSmooth _ _ y hyV).norm.div hcs hNy
  refine hF.congr ?_
  filter_upwards [(m5ce_isOpen_center C₀ w.embedding U).mem_nhds hyU, hcs.eventually_ne hNy]
    with q hq hq0
  have hU := m5ce_range_of_center C₀ w.embedding U q hq
  have hqV := (RR.arakelovCenter_mem_iff C₀ w.embedding q U).mpr hq
  set χ := RR.PointGreenDatum.coordinate C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected d ps q)
  set c := RR.PointGreenDatum.coefficient C₀ w.embedding
    (RR.finiteSheafListPointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected d ps q)
  set t := m5cePv (complexFibreι C₀ w.embedding) q.val (RR.finiteSheafList C₀ hregular hdim d ps) U
    hU s
  have hc : c ≠ 0 := (m5ce_datumCoef_pos _ _ _).ne'
  have hNq : N q = ‖χ t‖ / c := by
    rw [hN_def, m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s q hq hU]
  have hχ : ‖χ t‖ ≠ 0 := fun h0 => hq0 (by rw [hNq, h0, zero_div])
  have hev : m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q t) =
      RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U)
        ((complexFibreι C₀ w.embedding).app U (e.hom.app U s)) q := by
    rw [RR.m5cePointEval_of_mem _ _ q hqV hU]
    exact m5ce_unitHomCoord_pointSection (complexFibreι C₀ w.embedding) q.val _ e.hom U hU s
  have ht : t = χ t • χ.symm 1 := by
    apply χ.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hρ : m5ceIsoRatio C hregular hdim hSmooth w P A hConnected d ps e q =
      ‖m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q (χ.symm 1))‖ * c := rfl
  have hE : m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q t) =
      χ t * m5ceUnitCoord C w q (m5ceIsoFibre C hregular hdim w d ps e q (χ.symm 1)) := by
    conv_lhs => rw [ht]
    rw [map_smul, map_smul, smul_eq_mul]
  rw [← hev, hNq, hE, hρ, norm_mul]
  field_simp

end Divisor

/-! ### (F) The Green frame log-norms of `O(omega_rel)` are continuous -/

section Omega
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceCDTopologyO (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance m5ceCDMeasurableSpaceO (w : InfinitePlace K) :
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
  (w : InfinitePlace K) (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)

/-- The Kähler image of a section `s` of `O(omega_rel)` on `U`. -/
def m5ceKaehlerSecOf (U : C.X.Opens)
    (s : Γ(RR.finiteSheafList C₀ hregular hdim omega_rel.1 omega_rel.1.support.toList, U)) :
    Γ((complexFibreMap C₀ w.embedding).kaehler, complexFibreι C₀ w.embedding ⁻¹ᵁ U) :=
  (omegaAdjKaehlerIso C w.embedding hSmooth).hom.app _
    (((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).map eOmega.hom).app _
      (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit.app
        (RR.divisorSheaf C₀ hregular hdim omega_rel)).app U s))

/-- Its cotangent-frame coefficient on `U_c ∩ ι⁻¹ U`: a regular function. -/
def m5ceKaehlerCoefOf (U : C.X.Opens)
    (s : Γ(RR.finiteSheafList C₀ hregular hdim omega_rel.1 omega_rel.1.support.toList, U)) :
    Γ(complexFibre C₀ w.embedding,
      cotangentFrameDom C₀ w.embedding hSmooth c ⊓ complexFibreι C₀ w.embedding ⁻¹ᵁ U) :=
  (cotangentFrame C₀ w.embedding hSmooth c).e _ inf_le_left
    ((complexFibreMap C₀ w.embedding).kaehler.presheaf.map (homOfLE inf_le_right).op
      (m5ceKaehlerSecOf C hregular hdim hSmooth omega_rel eOmega w U s))

/-- **(F)** The Green coordinate of `pv_q s` is `b(q)` times that of `eOmega⁻¹(dz_c(q))`. -/
theorem m5ce_coord_section_eq (U : C.X.Opens)
    (s : Γ(RR.finiteSheafList C₀ hregular hdim omega_rel.1 omega_rel.1.support.toList, U))
    (q : ComplexRationalPoint C₀ w.embedding)
    (hqD : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c)
    (hqU : RR.arakelovComplexPointCenter C₀ w.embedding q ∈ U) :
    m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q
        (m5cePv (complexFibreι C₀ w.embedding) q.val
          (RR.finiteSheafList C₀ hregular hdim omega_rel.1 omega_rel.1.support.toList) U
          (m5ce_range_of_center C₀ w.embedding U q hqU) s) =
      RR.m5cePointEval (cotangentFrameDom C₀ w.embedding hSmooth c ⊓
          complexFibreι C₀ w.embedding ⁻¹ᵁ U)
          (m5ceKaehlerCoefOf C hregular hdim hSmooth omega_rel eOmega w c U s) q *
        m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q
          ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).symm
            (arakelovOmegaFrameDifferential C w.embedding hSmooth c q hqD)) := by
  have hU := m5ce_range_of_center C₀ w.embedding U q hqU
  have hrD := arakelovOmegaFrame_range C w.embedding hSmooth c q hqD
  have hrW : Set.range q.val ⊆ ((cotangentFrameDom C₀ w.embedding hSmooth c ⊓
      complexFibreι C₀ w.embedding ⁻¹ᵁ U : (complexFibre C₀ w.embedding).Opens) :
        Set (complexFibre C₀ w.embedding)) := fun x hx => ⟨hrD hx, hU hx⟩
  set t := m5cePv (complexFibreι C₀ w.embedding) q.val
    (RR.finiteSheafList C₀ hregular hdim omega_rel.1 omega_rel.1.support.toList) U hU s with ht_def
  set v := (m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).symm
    (arakelovOmegaFrameDifferential C w.embedding hSmooth c q hqD) with hv_def
  let κ := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso (omegaAdjKaehlerIso C w.embedding hSmooth))).toLinearEquiv
  let a := ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).trans κ).trans
    (actualPointCoordinates _ q.val (cotangentFrameDom C₀ w.embedding hSmooth c)
      (m5cePointLift q.val _ hrD) (m5cePointLift_fac q.val _ hrD)
      (cotangentFrame C₀ w.embedding hSmooth c))
  have hav : a v = 1 := by
    simp only [a, v, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    unfold arakelovOmegaFrameDifferential
    rw [LinearEquiv.apply_symm_apply]
    exact actualPointCoordinates_generator _ _ _ _ _ hrD _
  have hat : a t = RR.m5cePointEval (cotangentFrameDom C₀ w.embedding hSmooth c ⊓
      complexFibreι C₀ w.embedding ⁻¹ᵁ U)
      (m5ceKaehlerCoefOf C hregular hdim hSmooth omega_rel eOmega w c U s) q := by
    have h1 : (m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q) t =
        geometricComplexPointSection (complexLine C₀ w.embedding (omegaAdj C)) q.val _ hU
          (((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).map eOmega.hom).app _
            (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ w.embedding)).unit.app
              (RR.divisorSheaf C₀ hregular hdim omega_rel)).app U s)) := by
      unfold m5ceOmegaFibreEquiv
      erw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom]
      exact pointMap_section _ _ _ _ _
    have h2 : κ ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q) t) =
        geometricComplexPointSection (complexFibreMap C₀ w.embedding).kaehler q.val _ hU
          (m5ceKaehlerSecOf C hregular hdim hSmooth omega_rel eOmega w U s) := by
      rw [h1]
      simp only [κ]
      erw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Functor.mapIso_hom]
      exact pointMap_section _ _ _ _ _
    simp only [a, LinearEquiv.trans_apply]
    rw [h2, arakelovPointCoordinates_section _ q.val _ _ (cotangentFrameDom C₀ w.embedding hSmooth c ⊓
      complexFibreι C₀ w.embedding ⁻¹ᵁ U) inf_le_left inf_le_right _ _ hrW,
      RR.m5cePointEval_of_mem _ _ q (hrW ⟨default, rfl⟩) hrW]
    rfl
  have hv : v = a.symm 1 := by rw [← hav, LinearEquiv.symm_apply_apply]
  have ht : t = a t • v := by
    rw [hv]
    apply a.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [ht]
  rw [map_smul, smul_eq_mul, hat]

/-- **Continuity of the Green frame log-norm at every point of the frame domain.** -/
theorem m5ce_greenFrameLogNorm_continuousAt (y : ComplexRationalPoint C₀ w.embedding)
    (hy : y.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c) :
    ContinuousAt (m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c)
      y := by
  obtain ⟨U, hyU, s, hs, hcs⟩ := m5ce_listFrameAt C hregular hdim hSmooth w (P w) (A w)
    (hConnected w) omega_rel.1 omega_rel.1.support.toList y
  have hyDom : y.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c ⊓
      complexFibreι C₀ w.embedding ⁻¹ᵁ U :=
    ⟨hy, (RR.arakelovCenter_mem_iff C₀ w.embedding y U).mpr hyU⟩
  set N := m5ceDatumNorm C₀ w.embedding _ (fun q => RR.finiteSheafListPointGreenDatum C₀ hregular
    hdim w.embedding hSmooth (P w) (A w) (hConnected w) omega_rel.1 omega_rel.1.support.toList q)
    U s with hN_def
  set ev := RR.m5cePointEval (cotangentFrameDom C₀ w.embedding hSmooth c ⊓
      complexFibreι C₀ w.embedding ⁻¹ᵁ U)
      (m5ceKaehlerCoefOf C hregular hdim hSmooth omega_rel eOmega w c U s) with hev_def
  have hNq : ∀ q (hqD : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c)
      (hqU : RR.arakelovComplexPointCenter C₀ w.embedding q ∈ U),
      N q = ‖ev q‖ * ‖m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected omega_rel w q
          ((m5ceOmegaFibreEquiv C hregular hdim omega_rel eOmega w q).symm
            (arakelovOmegaFrameDifferential C w.embedding hSmooth c q hqD))‖ /
        m5ceGreenCoefficient C hregular hdim hSmooth P A hConnected omega_rel w q := by
    intro q hqD hqU
    rw [hN_def, m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s q hqU
      (m5ce_range_of_center C₀ w.embedding U q hqU)]
    erw [m5ce_coord_section_eq C hregular hdim hSmooth P A hConnected omega_rel eOmega w c U s q hqD
      hqU]
    rw [norm_mul]
  have hNy : N y ≠ 0 := by
    rw [hN_def, m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s y hyU
      (m5ce_range_of_center C₀ w.embedding U y hyU)]
    exact div_ne_zero (norm_ne_zero_iff.mpr ((LinearEquiv.map_ne_zero_iff _).mpr hs))
      (m5ce_datumCoef_pos _ _ _).ne'
  have hev0 : ev y ≠ 0 := by
    intro h0
    apply hNy
    rw [hNq y hy hyU, h0, norm_zero, zero_mul, zero_div]
  have hℓ : ∀ q (hq : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c ⊓
      complexFibreι C₀ w.embedding ⁻¹ᵁ U), ev q ≠ 0 →
      m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q =
        Real.log (Real.exp (-(omega_rel.2 w)) * (N q / ‖ev q‖)) := by
    intro q hq hq0
    have hqU := (RR.arakelovCenter_mem_iff C₀ w.embedding q U).mp hq.2
    have hqD : q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c := hq.1
    unfold m5ceGreenFrameLogNorm
    rw [dif_pos hqD]
    unfold m5ceGreenNorm
    rw [m5ce_greenListNorm_eq, hNq q hqD hqU]
    have hn : ‖ev q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
    congr 2
    field_simp
  have hevc : ContinuousAt ev y := m5ce_pointEval_continuousAt C₀ w.embedding hSmooth _ _ y hyDom
  have hF : ContinuousAt (fun q => Real.log (Real.exp (-(omega_rel.2 w)) * (N q / ‖ev q‖))) y :=
    (continuousAt_const.mul (hcs.div hevc.norm (norm_ne_zero_iff.mpr hev0))).log
      (mul_ne_zero (Real.exp_pos _).ne' (div_ne_zero hNy (norm_ne_zero_iff.mpr hev0)))
  refine hF.congr ?_
  filter_upwards [(complexRationalPoint_isOpen_preimage_open C₀ w.embedding
      (cotangentFrameDom C₀ w.embedding hSmooth c ⊓ complexFibreι C₀ w.embedding ⁻¹ᵁ U)).mem_nhds
      hyDom,
    hevc.eventually_ne hev0] with q hq hq0
  exact (hℓ q hq hq0).symm

/-- **`ArakelovOmegaRelGreenContinuous` holds** (for every partition `P`, area density `A`,
`omega_rel` and `eOmega`). -/
theorem arakelovOmegaRelGreenContinuous_holds :
    ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
  fun w c y hy => (m5ce_greenFrameLogNorm_continuousAt C hregular hdim hSmooth P A hConnected
    omega_rel eOmega w c y hy).continuousWithinAt

/-- **`ArakelovOmegaRelGreenAdmissible` holds** whenever every nonempty `X_w` has `μ_A(X_w) = 1`. -/
theorem arakelovOmegaRelGreenAdmissible_holds
    (hV : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint C₀ w.embedding) →
      Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ = 1) :
    ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
  arakelovOmegaRelGreenAdmissible_of_continuous
    (arakelovOmegaRelGreenContinuous_holds C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    hV

/-- **M5ce-close at `μ_Ar`, closed**: `ArakelovOmegaLogRatioConstant` without either Green Prop. -/
theorem arakelovOmegaLogRatioConstant_muAr_closed
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hBerg : ∀ w : InfinitePlace K, ArakelovGreenBergmanIdentity C w.embedding hSmooth (P w)
      (arakelovMuAr C w.embedding hSmooth hGI (hg w))
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI))
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1UnitFinrank C w.embedding hSmooth) :
    ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega
      (m5ceLogRatioMean C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI) omega_rel eOmega) :=
  arakelovOmegaLogRatioConstant_muAr_of_continuous hGI hg hBerg hGaga
    (arakelovOmegaRelGreenContinuous_holds C hregular hdim hSmooth P _ _ omega_rel eOmega)

end Omega

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.Lambda ArithCoh.Faltings.Lambda.RGamma IsDedekindDomain
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Theta
open scoped Real

local instance faltingsTheorem6ClosedTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6ClosedCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6ClosedT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), as printed, with the λ-lines built and M5ce closed**:
`faltingsNoether_theorem6_lambda` without the two M5ce-close Props (they are
`arakelovOmegaRelGreenContinuous_holds` and `arakelovOmegaRelGreenAdmissible_holds`, the latter
at `A = μ_Ar`, `μ_Ar(X_w) = 1`). Remaining inputs: `hmod` (d8), GAGA in degree one, and a
Mumford input `M` (d4) for the two λ-lines. -/
theorem faltingsNoether_theorem6_lambda_closed {g : ℕ}
    (hmod : FaltingsModuliInput g (faltingsCanonicalLambdaNormalization g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w))) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalLambdaNormalization g
        (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X →
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
      ∀ (mumfordScalar : K)
        (_M : FaltingsMumfordInput X.C₀ (faltingsCanonicalLambdaOmega X)
          (faltingsCanonicalLambdaOmega2 X) mumfordScalar),
        (faltingsModuliChi (faltingsCanonicalLambdaNormalization g
            (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalLambdaNormalization g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalLambdaNormalization g
                    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w + c)))) ∧
        ∀ (w : InfinitePlace K) (Pt : Fin g → ComplexRationalPoint X.C₀ w.embedding)
          (Q : ComplexRationalPoint X.C₀ w.embedding),
          FaltingsDeltaGeneral X.C₀ w.embedding g (faltingsCanonicalThetaNorm X g w)
            (faltingsCanonicalDetNorm X g w) Pt Q →
          faltingsCanonicalThetaNorm X g w Pt Q =
            Real.exp (-faltingsModuliDelta (faltingsCanonicalLambdaNormalization g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w / 8) *
              faltingsDeltaRatio X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
                (faltingsCanonicalA X w) (X.connected w) g (faltingsCanonicalDetNorm X g w) Pt Q := by
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_lambda hmod
  refine ⟨c, fun K _ _ X hmin hgen hGaga mumfordScalar M => ?_⟩
  have hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
    faltingsCanonical_analyticGenus_pos X (le_trans (by norm_num) hmod.two_le) hgen hGaga
  have hGc := arakelovOmegaRelGreenContinuous_holds X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
    (frrCanonicalEOmega X.C X.regular X.dim)
  have hG : ArakelovOmegaRelGreenAdmissible X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
      (frrCanonicalEOmega X.C X.regular X.dim) := by
    apply arakelovOmegaRelGreenAdmissible_holds
    intro w hne
    rw [faltingsCanonicalA_eq X hg]
    exact arakelovArakelovArea_real_univ X.C w.embedding X.smooth (faltingsCanonicalP X w)
      (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred X.C₀ w.embedding X.smooth
        X.geomIrred (hg w))
  exact hc K X hmin hgen hGaga hG hGc mumfordScalar M

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.RiemannRochConstruction.m5ce_listFrameAt
#print axioms ArithCoh.Faltings.RiemannRochConstruction.m5ce_isoRatio_continuousAt
#print axioms ArithCoh.Faltings.RiemannRochConstruction.m5ce_isoRatio_spec
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaRelGreenContinuous_holds
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaRelGreenAdmissible_holds
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaLogRatioConstant_muAr_closed
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_lambda_closed
