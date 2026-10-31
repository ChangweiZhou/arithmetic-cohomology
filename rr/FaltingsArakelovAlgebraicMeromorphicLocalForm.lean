import FaltingsArakelovAlgebraicMeromorphicCurrent
import FaltingsArakelovAlgebraicFrameLog

/-! # M5b-close, part 6: the local form of `log |f|_w` off the points of `div f`

* `arakelovPrincipalLogAbs_localForm_off`: at every point `y ∉ Z_w` (where `(div f)_{w,y} = 0`),
  `log |f|_w` has the local form required by `ArakelovLogLocalForm`: near `y` it equals
  `log ‖g ∘ Φ_y‖` for the holomorphic, nonvanishing chart coefficient `g` of a unit regular
  function representing `f` (shared file `FaltingsArakelovAlgebraicFrameLog`), hence a real smooth
  `Δ_F`-harmonic scalar.
* `ArakelovPrincipalLogAbsLocalFormAtPoints`: the remaining named Prop, the local form at the
  finitely many points of `div f` on `X_w`.
* `arakelovPrincipalLogAbsLocalForm_of_atPoints`, **`arakelovPrincipalLogAbsCurrent_of_atPoints`**:
  `ArakelovPrincipalLogAbsCurrent` from the local form at the points of `div f` only.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical Topology

namespace ArithCoh.Faltings.RR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovLFTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovLFMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- The local-form condition at one point `y` (the body of `ArakelovLogLocalForm`). -/
def ArakelovLogLocalFormAt (σ : K →+* ℂ)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (u : ComplexRationalPoint C σ → ℝ) (D : ComplexRationalPoint C σ →₀ ℤ)
    (y : ComplexRationalPoint C σ) : Prop :=
  letI := complexRationalPointTopology C σ
  ∃ W : Set (ComplexRationalPoint C σ), IsOpen W ∧ y ∈ W ∧
    W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
    (∀ x ∈ D.support, x ∈ W → x = y) ∧
    ∃ H : complexFibreSmoothScalarSubmodule C σ hSmooth, (∀ q, (H.val q).im = 0) ∧
      (∀ q ∈ W, (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A H).val q = 0) ∧
      ∀ q ∈ W, q ≠ y → u q = (D y : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
        arakelovGreenPoleChart C σ hSmooth y y‖ + (H.val q).re

/-- **The local form off the points of `div f`.** -/
theorem arakelovPrincipalLogAbs_localForm_off (f : C.X.functionFieldˣ) (w : InfinitePlace K)
    (y : ComplexRationalPoint C w.embedding)
    (hy : y ∉ arakelovPrincipalPointSet C hregular hdim f w) :
    ArakelovLogLocalFormAt C hSmooth w.embedding (A w)
      (arakelovLogAbs C w.embedding (f : C.X.functionField))
      (arakelovPrincipalComplexDivisor C hregular hdim f w) y := by
  haveI : T2Space (ComplexRationalPoint C w.embedding) := complexRationalPoint_t2Space C w.embedding
  set Z := arakelovPrincipalPointSet C hregular hdim f w
  set D := arakelovPrincipalComplexDivisor C hregular hdim f w
  obtain ⟨s, hs, hsf⟩ := arakelovPrincipal_isUnit_at_center C hregular hdim
    (arakelovComplexPointCentres_holds C hregular hdim) f w y hy
  obtain ⟨U, hxU, t, rfl⟩ := C.X.presheaf.germ_exist _ s
  set U' := C.X.basicOpen t with hU'def
  have hxU' : arakelovComplexPointCenter C w.embedding y ∈ U' :=
    (Scheme.mem_basicOpen C.X t _ hxU).mpr hs
  let t' : Γ(C.X, U') := C.X.presheaf.map (homOfLE (C.X.basicOpen_le t)).op t
  have ht'u : IsUnit t' := C.X.toRingedSpace.isUnit_res_basicOpen t
  have hgerm : ∀ (x : C.X) (hx : x ∈ U'),
      algebraMap _ C.X.functionField (C.X.presheaf.germ U' x hx t') = (f : C.X.functionField) := by
    intro x hx
    rw [← hsf]
    have hres : C.X.presheaf.germ U' x hx t' = C.X.presheaf.germ U x (C.X.basicOpen_le t hx) t :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hres]
    exact arakelovStalk_algebraMap_germ_eq U x _ _ hxU t
  let V : (complexFibre C w.embedding).Opens := complexFibreι C w.embedding ⁻¹ᵁ U'
  have hmemV : ∀ q : ComplexRationalPoint C w.embedding,
      q.val default ∈ V ↔ arakelovComplexPointCenter C w.embedding q ∈ U' := by
    intro q
    rw [arakelovComplexPointCenter_eq]
    rfl
  let T : Γ(complexFibre C w.embedding, V) := (complexFibreι C w.embedding).appLE U' V le_rfl t'
  have hTu : IsUnit T := ht'u.map _
  let Φ := arakelovGreenPoleChart C w.embedding hSmooth y
  let g := arakelovStructureSectionChartCoefficient C w.embedding hSmooth y V T
  let T0 := (complexFibreOpenLineFrameChart C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreAlgebraicOpenPreimage C w.embedding V) (complexFibreCanonicalUnitFrameChart C w.embedding y)).target
  have hT0 : T0 = Φ.target ∩ Φ.symm ⁻¹' {q | q.val default ∈ V} := rfl
  have hT0o : IsOpen T0 := (complexFibreOpenLineFrameChart C w.embedding hSmooth _ _ _).open_target
  have hZo : IsOpen ((Z : Set (ComplexRationalPoint C w.embedding))ᶜ) :=
    Z.finite_toSet.isClosed.isOpen_compl
  let T1 := T0 ∩ (Φ.target ∩ Φ.symm ⁻¹' (Z : Set (ComplexRationalPoint C w.embedding))ᶜ)
  have hT1o : IsOpen T1 := hT0o.inter (Φ.isOpen_inter_preimage_symm hZo)
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source C w.embedding hSmooth _ _
  have hyT1 : Φ y ∈ T1 := by
    refine ⟨?_, Φ.map_source hys, ?_⟩
    · rw [hT0]
      refine ⟨Φ.map_source hys, ?_⟩
      change (Φ.symm (Φ y)).val default ∈ V
      rw [Φ.left_inv hys, hmemV]; exact hxU'
    · change Φ.symm (Φ y) ∉ Z
      rw [Φ.left_inv hys]; exact hy
  have hT1t : T1 ⊆ Φ.target := fun z hz => hz.2.1
  have hgT0 : ∀ z (hz : z ∈ T0), g z = AffineSchemePoint.sectionEvaluation (complexFibreMap C w.embedding)
      (complexRationalPointLift C w.embedding V (Φ.symm z) (by rw [hT0] at hz; exact hz.2)) T := by
    intro z hz
    exact arakelovStructureSection_chartCoefficient_apply C w.embedding hSmooth y V T z hz _
      (complexRationalPointLift_inclusion C w.embedding V _ _)
  have hg : AnalyticOnNhd ℂ g T1 :=
    (arakelovStructureSection_chartCoefficient_analyticOnNhd C w.embedding hSmooth y V T).mono
      (fun z hz => hz.1)
  have hg0 : ∀ z ∈ T1, g z ≠ 0 := by
    intro z hz
    rw [hgT0 z hz.1]
    unfold AffineSchemePoint.sectionEvaluation
    exact (hTu.map _).ne_zero
  obtain ⟨H, W, hWo, hyW, hWs, hWT, hHre, hHval, hLF⟩ :=
    arakelovChartLogNorm_harmonicExtension C w.embedding hSmooth (A w) y T1 hT1o hT1t hyT1 g hg hg0
  have hDsupp := arakelovPrincipalComplexDivisor_support C hregular hdim f w
  have hDy : D y = 0 := Finsupp.notMem_support_iff.mp (fun h => hy (hDsupp h))
  refine ⟨W, hWo, hyW, hWs, ?_, H, hHre, hLF, ?_⟩
  · intro x hx hxW
    exfalso
    have h1 := (hWT x hxW).2.2
    change Φ.symm (Φ x) ∉ Z at h1
    rw [Φ.left_inv (hWs hxW)] at h1
    exact h1 (hDsupp hx)
  · intro q hq _
    rw [hDy, Int.cast_zero, zero_mul, zero_add, hHval q hq]
    have hqU' : arakelovComplexPointCenter C w.embedding q ∈ U' := by
      have h0 := (hWT q hq).1
      rw [hT0] at h0
      have h2 := h0.2
      change (Φ.symm (Φ q)).val default ∈ V at h2
      rw [Φ.left_inv (hWs hq)] at h2
      exact (hmemV q).mp h2
    rw [arakelovLogAbs_eq_of_germ C w.embedding _ q _ (hgerm _ hqU'),
      arakelovComplexPointValue_germ_eq_sectionEvaluation C w.embedding q U' hqU' t' V le_rfl
        (complexRationalPointLift C w.embedding V q ((hmemV q).mpr hqU'))
        (complexRationalPointLift_inclusion C w.embedding V q _)]
    have h0 := (hWT q hq).1
    rw [hgT0 _ h0]
    have hpq : Φ.symm (Φ q) = q := Φ.left_inv (hWs hq)
    have hl : ∀ (p p' : ComplexRationalPoint C w.embedding) (e : p = p') (hp : p.val default ∈ V)
        (hp' : p'.val default ∈ V),
        complexRationalPointLift C w.embedding V p hp =
          complexRationalPointLift C w.embedding V p' hp' := by
      intro p p' e _ _; subst e; rfl
    rw [hl _ _ hpq]

/-- **Named analytic Prop (local form at the points of `div f`).** -/
def ArakelovPrincipalLogAbsLocalFormAtPoints (f : C.X.functionFieldˣ) : Prop :=
  ∀ (w : InfinitePlace K) (y : ComplexRationalPoint C w.embedding),
    y ∈ arakelovPrincipalPointSet C hregular hdim f w →
      ArakelovLogLocalFormAt C hSmooth w.embedding (A w)
        (arakelovLogAbs C w.embedding (f : C.X.functionField))
        (arakelovPrincipalComplexDivisor C hregular hdim f w) y

/-- The full local form from the local form at the points of `div f`. -/
theorem arakelovPrincipalLogAbsLocalForm_of_atPoints (f : C.X.functionFieldˣ)
    (h : ArakelovPrincipalLogAbsLocalFormAtPoints C hregular hdim hSmooth A f) :
    ArakelovPrincipalLogAbsLocalForm C hregular hdim hSmooth A f := by
  intro w y
  by_cases hy : y ∈ arakelovPrincipalPointSet C hregular hdim f w
  · exact h w y hy
  · exact arakelovPrincipalLogAbs_localForm_off C hregular hdim hSmooth A f w y hy

/-- **`ArakelovPrincipalLogAbsCurrent` from the local form at the points of `div f`.** -/
theorem arakelovPrincipalLogAbsCurrent_of_atPoints (f : C.X.functionFieldˣ)
    (h : ArakelovPrincipalLogAbsLocalFormAtPoints C hregular hdim hSmooth A f) :
    ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f :=
  arakelovPrincipalLogAbsCurrent_of_localForm C hregular hdim hSmooth P A f
    (arakelovPrincipalLogAbsLocalForm_of_atPoints C hregular hdim hSmooth A f h)

end ArithCoh.Faltings.RR
