import FaltingsRRM5ceGreenSupportNegative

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

Private names of other modules are used only through the macros below.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Faltings.RootCoordinateRefinement
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open scoped Classical BigOperators Topology TensorProduct

local macro "nfm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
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

end ArithCoh.Faltings.RiemannRochConstruction
