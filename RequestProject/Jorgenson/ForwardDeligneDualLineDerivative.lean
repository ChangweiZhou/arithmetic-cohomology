module

public import RequestProject.Jorgenson.ForwardDeligneDualLineFibre

/-!
# Item (2) of `ForwardDeligneDualAssembly`, reduced to a derivative frame atlas

`DerivativeFrameAtlas C σ hSmooth M` is the chart-level form of the adjunction comparison
on X_σ: frames `D c` of `complexLine C σ M` around every genuine point `c` whose evaluated
transitions are the derivatives of the global chart transitions,
`g^D_{c c'}(p) = deriv ((φ_c).symm.trans φ_{c'}) (φ_c p)`.
(For `M = omegaAdj C` this is what an isomorphism `complexLine (omegaAdj C) ≅ Ω¹_{X_σ}`
gives through the coordinate-differential frames; see `ForwardDeligneDualLineKaehler`.)

Given such an atlas for `omegaAdj`, the actual `serreFrame`s of
`L' = arithmeticSerreTarget C L hL = omegaAdj ⊗ L⁻¹` are gauge-fixed (`rebaseFrame`, a
rescaling by the regular unit `lineTransition (D c) (fibreFrame Ω)`) to frames
`derivSerreIndex` of `complexLine L'`, and their frame coefficients satisfy *exactly* the
transformation law of `ComplexFibreComplementaryHolomorphicSections`:

  `coeff_{L'}(i, j) z = (coeff_L(i_L, j_L) z)⁻¹ * deriv ((φ i).symm.trans (φ j)) z`

for all `z : ℂ` (`complexFibreLineFrameCoefficient_derivSerreIndex`), where `i_L = derivBaseIndex`
is the `L`-index with the same center and frame domain (hence literally the same chart).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Jorgenson.DeligneDualLine

section Rebase

variable {X : Scheme.{0}} {F G : X.Modules}

/-- Multiplication by a fixed element `t` with a given two-sided inverse `t'`. -/
def mulEquivOfInv {R : Type*} [CommRing R] (t t' : R) (h : t * t' = 1) : R ≃ₗ[R] R where
  toFun r := t * r
  invFun r := t' * r
  map_add' := mul_add t
  map_smul' a r := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv r := by
    change t' * (t * r) = r
    rw [← mul_assoc, mul_comm t' t, h, one_mul]
  right_inv r := by
    change t * (t' * r) = r
    rw [← mul_assoc, h, one_mul]

/-- **Gauge change.** The frame `A` of `F` with coordinates multiplied by the regular unit
`lineTransition D Ω` of two frames of another sheaf `G` on the same open. -/
def rebaseFrame {U : X.Opens} (A : ModuleTrivialOn F U) (D Ω : ModuleTrivialOn G U) :
    ModuleTrivialOn F U where
  e W hW := (A.e W hW).trans (mulEquivOfInv (lineTransition D Ω W hW hW)
    (lineTransition Ω D W hW hW) (lineTransition_mul_reverse D Ω W hW hW))
  res W W' hW h s := by
    change lineTransition D Ω W' _ _ * A.e W' _ _ = resO h (lineTransition D Ω W hW hW * _)
    rw [A.res W W' hW h, map_mul, lineTransition_res]
    rfl

theorem rebaseFrame_e {U : X.Opens} (A : ModuleTrivialOn F U) (D Ω : ModuleTrivialOn G U)
    (W : X.Opens) (hW : W ≤ U) (s : Γ(F, W)) :
    (rebaseFrame A D Ω).e W hW s = lineTransition D Ω W hW hW * A.e W hW s := rfl

/-- Transitions of gauge-changed frames. -/
theorem lineTransition_rebaseFrame {U V : X.Opens} (A : ModuleTrivialOn F U)
    (D Ω : ModuleTrivialOn G U) (B : ModuleTrivialOn F V) (D' Ω' : ModuleTrivialOn G V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) :
    lineTransition (rebaseFrame A D Ω) (rebaseFrame B D' Ω') W hU hV =
      lineTransition D Ω W hU hU * lineTransition Ω' D' W hV hV *
        lineTransition A B W hU hV := by
  have hs : ((rebaseFrame B D' Ω').e W hV).symm 1 =
      lineTransition Ω' D' W hV hV • (B.e W hV).symm 1 := by
      rw [LinearEquiv.symm_apply_eq, rebaseFrame_e, map_smul, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one, lineTransition_mul_reverse]
  have h1 : lineTransition (rebaseFrame A D Ω) (rebaseFrame B D' Ω') W hU hV =
      (rebaseFrame A D Ω).e W hU (((rebaseFrame B D' Ω').e W hV).symm 1) := rfl
  rw [h1, hs, rebaseFrame_e, map_smul, smul_eq_mul]
  have h2 : A.e W hU ((B.e W hV).symm 1) = lineTransition A B W hU hV := rfl
  rw [h2]
  ring

end Rebase

section Fibre

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Restricting frames does not change evaluated transitions. -/
theorem complexLineTransitionAt_mono {M : C.X.Modules} {U V U' V' : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ M) U) (B : ModuleTrivialOn (complexLine C σ M) V)
    (hU : U' ≤ U) (hV : V' ≤ V) (p : ComplexRationalPoint C σ)
    (hA : p.val default ∈ U') (hB : p.val default ∈ V') :
    complexLineTransitionAt C σ (A.mono hU) (B.mono hV) p hA hB =
      complexLineTransitionAt C σ A B p (hU hA) (hV hB) := by
  rw [complexLineTransitionAt_eq_evaluated C σ A B p (hU hA) (hV hB) (U' ⊓ V')
    (inf_le_left.trans hU) (inf_le_right.trans hV)
    (complexRationalPointLift C σ (U' ⊓ V') p ⟨hA, hB⟩)
    (complexRationalPointLift_inclusion C σ _ p _)]
  rfl

/-- Evaluated transitions of gauge-changed frames on X_σ. -/
theorem complexLineTransitionAt_rebaseFrame {M N : C.X.Modules}
    {U V : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ M) U) (D Ω : ModuleTrivialOn (complexLine C σ N) U)
    (B : ModuleTrivialOn (complexLine C σ M) V) (D' Ω' : ModuleTrivialOn (complexLine C σ N) V)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) (hB : p.val default ∈ V) :
    complexLineTransitionAt C σ (rebaseFrame A D Ω) (rebaseFrame B D' Ω') p hA hB =
      complexLineTransitionAt C σ D Ω p hA hA * complexLineTransitionAt C σ Ω' D' p hB hB *
        complexLineTransitionAt C σ A B p hA hB := by
  let q := complexRationalPointLift C σ (U ⊓ V) p ⟨hA, hB⟩
  have hq := complexRationalPointLift_inclusion C σ (U ⊓ V) p ⟨hA, hB⟩
  rw [complexLineTransitionAt_eq_evaluated C σ D Ω p hA hA (U ⊓ V) inf_le_left inf_le_left q hq,
    complexLineTransitionAt_eq_evaluated C σ Ω' D' p hB hB (U ⊓ V) inf_le_right inf_le_right
      q hq]
  unfold complexLineTransitionAt evaluatedLineTransition
  rw [lineTransition_rebaseFrame]
  simp only [sectionEvaluation, map_mul]
  rfl

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance derivativeAtlasPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- **Chart-level adjunction comparison.** Frames of `complexLine C σ M` around every genuine
point whose evaluated transitions are the derivatives of the global chart transitions
(convention: `D c`-coordinate `= g * D c'`-coordinate, as for `d φ_c = φ_{c'}'… d φ_{c'}`
read on the Kähler sheaf). -/
structure DerivativeFrameAtlas (M : C.X.Modules) where
  dom : ComplexRationalPoint C σ → (complexFibre C σ).Opens
  frame : ∀ c, ModuleTrivialOn (complexLine C σ M) (dom c)
  mem : ∀ c, c.val default ∈ dom c
  transition : ∀ (c c' p : ComplexRationalPoint C σ) (h : p.val default ∈ dom c)
    (h' : p.val default ∈ dom c'),
    p ∈ (complexFibreGlobalChartAt C σ hSmooth c).source →
    p ∈ (complexFibreGlobalChartAt C σ hSmooth c').source →
    complexLineTransitionAt C σ (frame c) (frame c') p h h' =
      deriv ((complexFibreGlobalChartAt C σ hSmooth c).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth c'))
        (complexFibreGlobalChartAt C σ hSmooth c p)

end Fibre

section Serre

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))

local notation "C₀" => C.toProjectiveFlatRelativeCurve

local instance derivSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-- The common frame domain: the atlas domain at `c` meets the pulled-back arithmetic open. -/
abbrev derivDom (c : ComplexRationalPoint C₀ σ) (O : C.X.Opens) : (complexFibre C₀ σ).Opens :=
  Dat.dom c ⊓ complexFibreι C₀ σ ⁻¹ᵁ O

/-- The gauge-fixed frame of `complexLine L'`: the pulled-back `serreFrame` rescaled by the
transition from the atlas frame `D c` to the pulled-back `omegaAdj` frame. -/
def derivSerreFrame (c : ComplexRationalPoint C₀ σ) {O : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O) (x : C.X) (hO : O ≤ lineInverseCover L hL x) :
    ModuleTrivialOn (complexLine C₀ σ (arithmeticSerreTarget C L hL)) (derivDom C σ hSmooth Dat c O) :=
  rebaseFrame ((fibreFrame C₀ σ (serreFrame C L hL Ω x hO)).mono inf_le_right)
    ((Dat.frame c).mono inf_le_left) ((fibreFrame C₀ σ Ω).mono inf_le_right)

/-- The frame-chart index of `L'` carrying the gauge-fixed frame. -/
def derivSerreIndex (c : ComplexRationalPoint C₀ σ) {O : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O) (x : C.X) (hO : O ≤ lineInverseCover L hL x)
    (hc : c.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O) :
    ComplexFibreLineFrameChartIndex C₀ σ (arithmeticSerreTarget C L hL) :=
  ⟨c, derivDom C σ hSmooth Dat c O, derivSerreFrame C σ L hL hSmooth Dat c Ω x hO,
    ⟨Dat.mem c, hc⟩⟩

/-- The `L`-index with the same center and frame domain. -/
def derivBaseIndex (c : ComplexRationalPoint C₀ σ) {O : C.X.Opens}
    (x : C.X) (hO : O ≤ lineInverseCover L hL x)
    (hc : c.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O) :
    ComplexFibreLineFrameChartIndex C₀ σ L :=
  ⟨c, derivDom C σ hSmooth Dat c O,
    (fibreFrame C₀ σ ((lineInverseOriginalCoordinates L hL x).mono hO)).mono inf_le_right,
    ⟨Dat.mem c, hc⟩⟩

/-- The two indices have literally the same chart. -/
theorem complexFibreLineFrameChart_derivSerreIndex (c : ComplexRationalPoint C₀ σ)
    {O : C.X.Opens} (Ω : ModuleTrivialOn (omegaAdj C) O) (x : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hc : c.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O) :
    complexFibreLineFrameChart C₀ σ hSmooth _ (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc) =
      complexFibreLineFrameChart C₀ σ hSmooth _ (derivBaseIndex C σ L hL hSmooth Dat c x hO hc) :=
  rfl

/-- **(2) for `L'`, pointwise.** The evaluated transition of the gauge-fixed frames is the
chart derivative times the inverse `L` transition. -/
theorem complexLineTransitionAt_derivSerreFrame (c c' : ComplexRationalPoint C₀ σ)
    {O O' : C.X.Opens} (Ω : ModuleTrivialOn (omegaAdj C) O)
    (Ω' : ModuleTrivialOn (omegaAdj C) O') (x y : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hO' : O' ≤ lineInverseCover L hL y)
    (p : ComplexRationalPoint C₀ σ)
    (h1 : p.val default ∈ derivDom C σ hSmooth Dat c O)
    (h2 : p.val default ∈ derivDom C σ hSmooth Dat c' O')
    (hs1 : p ∈ (complexFibreGlobalChartAt C₀ σ hSmooth c).source)
    (hs2 : p ∈ (complexFibreGlobalChartAt C₀ σ hSmooth c').source) :
    complexLineTransitionAt C₀ σ (derivSerreFrame C σ L hL hSmooth Dat c Ω x hO)
        (derivSerreFrame C σ L hL hSmooth Dat c' Ω' y hO') p h1 h2 =
      (complexLineTransitionAt C₀ σ
          ((fibreFrame C₀ σ ((lineInverseOriginalCoordinates L hL x).mono hO)).mono
            inf_le_right)
          ((fibreFrame C₀ σ ((lineInverseOriginalCoordinates L hL y).mono hO')).mono
            inf_le_right) p h1 h2)⁻¹ *
        deriv ((complexFibreGlobalChartAt C₀ σ hSmooth c).symm.trans
          (complexFibreGlobalChartAt C₀ σ hSmooth c'))
          (complexFibreGlobalChartAt C₀ σ hSmooth c p) := by
  unfold derivSerreFrame
  rw [complexLineTransitionAt_rebaseFrame]
  simp only [complexLineTransitionAt_mono]
  rw [complexLineTransitionAt_serreFrame,
    ← Dat.transition c c' p h1.1 h2.1 hs1 hs2]
  have e1 := complexLineTransitionAt_comp C₀ σ (Dat.frame c) (fibreFrame C₀ σ Ω)
    (fibreFrame C₀ σ Ω') p h1.1 h1.2 h2.2
  have e2 := complexLineTransitionAt_comp C₀ σ (Dat.frame c) (fibreFrame C₀ σ Ω')
    (Dat.frame c') p h1.1 h2.2 h2.1
  rw [← e2, ← e1]
  ring

/-- **(2) for `L'`, coefficient form: the transformation law of
`ComplexFibreComplementaryHolomorphicSections`.** For the gauge-fixed indices, the actual
frame coefficient of `L'` is the inverse `L` coefficient (same chart) times the derivative of
the chart transition, for every `z` (both sides vanish off the overlap). -/
theorem complexFibreLineFrameCoefficient_derivSerreIndex (c c' : ComplexRationalPoint C₀ σ)
    {O O' : C.X.Opens} (Ω : ModuleTrivialOn (omegaAdj C) O)
    (Ω' : ModuleTrivialOn (omegaAdj C) O') (x y : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hO' : O' ≤ lineInverseCover L hL y)
    (hc : c.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O)
    (hc' : c'.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O') (z : ℂ) :
    complexFibreLineFrameCoefficient C₀ σ hSmooth _
        (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc)
        (derivSerreIndex C σ L hL hSmooth Dat c' Ω' y hO' hc') z =
      (complexFibreLineFrameCoefficient C₀ σ hSmooth _
          (derivBaseIndex C σ L hL hSmooth Dat c x hO hc)
          (derivBaseIndex C σ L hL hSmooth Dat c' y hO' hc') z)⁻¹ *
        deriv ((complexFibreLineFrameChart C₀ σ hSmooth _
            (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc)).symm.trans
          (complexFibreLineFrameChart C₀ σ hSmooth _
            (derivSerreIndex C σ L hL hSmooth Dat c' Ω' y hO' hc'))) z := by
  classical
  unfold complexFibreLineFrameCoefficient
  have hzL : (z ∈ ((complexFibreLineFrameChart C₀ σ hSmooth _
      (derivBaseIndex C σ L hL hSmooth Dat c x hO hc)).symm.trans
      (complexFibreLineFrameChart C₀ σ hSmooth _
        (derivBaseIndex C σ L hL hSmooth Dat c' y hO' hc'))).source) ↔
      (z ∈ ((complexFibreLineFrameChart C₀ σ hSmooth _
      (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc)).symm.trans
      (complexFibreLineFrameChart C₀ σ hSmooth _
        (derivSerreIndex C σ L hL hSmooth Dat c' Ω' y hO' hc'))).source) := Iff.rfl
  by_cases hz : z ∈ ((complexFibreLineFrameChart C₀ σ hSmooth _
      (derivSerreIndex C σ L hL hSmooth Dat c Ω x hO hc)).symm.trans
      (complexFibreLineFrameChart C₀ σ hSmooth _
        (derivSerreIndex C σ L hL hSmooth Dat c' Ω' y hO' hc'))).source
  · rw [dif_pos hz, dif_pos (hzL.mpr hz)]
    have hz1 := hz.1
    have hz2 := hz.2
    have hs1 : (complexFibreGlobalChartAt C₀ σ hSmooth c).symm z ∈
        (complexFibreGlobalChartAt C₀ σ hSmooth c).source :=
      (complexFibreGlobalChartAt C₀ σ hSmooth c).map_target hz1.1
    have hright : complexFibreGlobalChartAt C₀ σ hSmooth c
        ((complexFibreGlobalChartAt C₀ σ hSmooth c).symm z) = z :=
      (complexFibreGlobalChartAt C₀ σ hSmooth c).right_inv hz1.1
    have h := complexLineTransitionAt_derivSerreFrame C σ L hL hSmooth Dat c c' Ω Ω' x y hO hO'
      ((complexFibreGlobalChartAt C₀ σ hSmooth c).symm z) hz1.2 hz2.2 hs1 hz2.1
    rw [hright] at h
    exact h
  · rw [dif_neg hz, dif_neg (fun h => hz (hzL.mp h)), inv_zero, zero_mul]

end Serre

end ArithCoh.Jorgenson.DeligneDualLine
