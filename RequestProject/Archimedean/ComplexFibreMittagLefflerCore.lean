module

public import RequestProject.Archimedean.ComplexFibreArakelovAreaDensity
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# MDol (1)–(2): simple-pole functions on `X_σ` and base-point-freeness

A *simple-pole function at `p`* on the compact Riemann surface `X_σ` is a family of
chart coefficients `f_i`, invariant under the frame-chart transitions, holomorphic away
from `p`, and with a genuine simple pole at `p` in every chart containing `p`
(`ComplexFibreSimplePoleFunction`).

Proved here, with no `sorry` and no axiom beyond Lean's standard ones:

* `complexFibreForm_eq_zero_of_eventuallyEq_zero`: the **identity theorem** for actual
  holomorphic one-forms on a preconnected `X_σ`;
* `ComplexFibreSimplePoleFunction.mulEnd`: if every holomorphic one-form vanishes at `p`,
  multiplication by a simple-pole function at `p` is a `ℂ`-linear endomorphism of the
  holomorphic one-forms (the removable singularity at `p` is filled by the limit);
* `ComplexFibreSimplePoleFunction.false_of_formsVanishAt`: an eigenvector `ω` of that
  endomorphism satisfies `(f - λ) ω = 0`, hence `ω = 0` near `p`, hence `ω = 0`; so a
  simple-pole function at a common zero of all forms is impossible when `g ≥ 1`;
* `complexFibreCanonicalBasePointFreeness_of_mittagLeffler`: the Mittag-Leffler property
  `ComplexFibreMittagLefflerSimplePole` (a simple-pole function exists at every common
  zero of the forms) implies `ComplexFibreCanonicalBasePointFreeness`.

Connectedness of `X_σ` is an explicit `PreconnectedSpace` hypothesis. It is necessary
(base-point-freeness fails for a disconnected `X_σ` having a genus-zero component and a
component of positive genus) and is supplied by `complexRationalPoint_preconnected`
(rr/FaltingsRRComplexFibreConnectedPole.lean) under geometric irreducibility.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance mittagLefflerCorePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Two functions continuous at `z` that agree on a punctured neighbourhood agree at `z`. -/
theorem complexFibreML_eq_of_nhdsNE {F G : ℂ → ℂ} {z : ℂ} (hF : ContinuousAt F z)
    (hG : ContinuousAt G z) (h : F =ᶠ[𝓝[≠] z] G) : F z = G z :=
  tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

/-! ### The identity theorem for holomorphic one-forms -/

/-- Local vanishing of a holomorphic one-form transfers from one chart to another. -/
theorem complexFibreForm_eventuallyEq_zero_transfer (ω : Forms)
    {q : ComplexRationalPoint C σ} {i j : I} (hi : q ∈ (φ i).source) (hj : q ∈ (φ j).source)
    (h : ω.val j =ᶠ[𝓝 ((φ j) q)] 0) : ω.val i =ᶠ[𝓝 ((φ i) q)] 0 := by
  set T := (φ i).symm.trans (φ j) with hTdef
  have hz : (φ i) q ∈ T.source := by
    refine ⟨(φ i).map_source hi, ?_⟩
    change (φ i).symm ((φ i) q) ∈ (φ j).source
    rw [(φ i).left_inv hi]
    exact hj
  have hTz : T ((φ i) q) = (φ j) q := by
    change (φ j) ((φ i).symm ((φ i) q)) = _
    rw [(φ i).left_inv hi]
  have hcont : Tendsto T (𝓝 ((φ i) q)) (𝓝 ((φ j) q)) := by
    have := T.continuousAt hz
    rwa [ContinuousAt, hTz] at this
  filter_upwards [T.open_source.mem_nhds hz, hcont.eventually h] with w hw hw0
  simp only [Pi.zero_apply] at hw0 ⊢
  rw [ω.property.2.1 i j w hw, hw0, zero_mul]

/-- **Identity theorem.** On a preconnected `X_σ`, a holomorphic one-form vanishing near
one point in one chart is zero. -/
theorem complexFibreForm_eq_zero_of_eventuallyEq_zero
    [PreconnectedSpace (ComplexRationalPoint C σ)] (ω : Forms)
    {q : ComplexRationalPoint C σ} {i : I} (hi : q ∈ (φ i).source)
    (h : ω.val i =ᶠ[𝓝 ((φ i) q)] 0) : ω = 0 := by
  classical
  let Z : Set (ComplexRationalPoint C σ) :=
    {x | ∃ k : I, x ∈ (φ k).source ∧ ω.val k =ᶠ[𝓝 ((φ k) x)] 0}
  have hZopen : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨k, hk, hx⟩
    refine ⟨(φ k).source ∩ (φ k) ⁻¹' {z | ω.val k =ᶠ[𝓝 z] 0}, ?_, ?_, ⟨hk, hx⟩⟩
    · rintro y ⟨hy, hy'⟩
      exact ⟨k, hy, hy'⟩
    · exact (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source
        isOpen_setOf_eventually_nhds
  have hZcl : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨k, -, hk⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover x
    have han : AnalyticAt ℂ (ω.val k) ((φ k) x) := ω.property.1 k _ ((φ k).map_source hk)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact absurd ⟨k, hk, h0⟩ hx
    · obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      refine ⟨(φ k).source ∩ (φ k) ⁻¹' V, ?_,
        (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source hVo, ⟨hk, hxV⟩⟩
      rintro y ⟨hy, hyV⟩ ⟨l, hl, hyl⟩
      have hyk := complexFibreForm_eventuallyEq_zero_transfer C σ hSmooth ω hy hl hyl
      by_cases hxy : y = x
      · subst hxy
        exact hx ⟨k, hy, hyk⟩
      · have hne' : (φ k) y ≠ (φ k) x := fun h => hxy ((φ k).injOn hy hk h)
        exact hVsub hyV hne' hyk.self_of_nhds
  have hZuniv : Z = Set.univ := (show IsClopen Z from ⟨hZcl, hZopen⟩).eq_univ ⟨q, i, hi, h⟩
  apply Subtype.ext
  funext k z
  by_cases hz : z ∈ (φ k).target
  · have hx : (φ k).symm z ∈ Z := hZuniv ▸ Set.mem_univ _
    obtain ⟨l, hl, hlz⟩ := hx
    have := complexFibreForm_eventuallyEq_zero_transfer C σ hSmooth ω
      ((φ k).map_target hz) hl hlz
    rw [(φ k).right_inv hz] at this
    exact this.self_of_nhds
  · exact ω.property.2.2 k z hz

/-- Two holomorphic one-forms that agree away from the point `p` are equal. -/
theorem complexFibreForm_ext_off_point (p : ComplexRationalPoint C σ) (ω ψ : Forms)
    (h : ∀ (k : I) (z : ℂ), z ∈ (φ k).target → (φ k).symm z ≠ p → ω.val k z = ψ.val k z) :
    ω = ψ := by
  apply Subtype.ext
  funext k z
  by_cases hz : z ∈ (φ k).target
  · by_cases hzp : (φ k).symm z = p
    · apply complexFibreML_eq_of_nhdsNE (ω.property.1 k z hz).continuousAt
        (ψ.property.1 k z hz).continuousAt
      filter_upwards [nhdsWithin_le_nhds ((φ k).open_target.mem_nhds hz),
        self_mem_nhdsWithin] with w hw hwne
      refine h k w hw fun hwp => hwne ?_
      rw [← (φ k).right_inv hw, ← (φ k).right_inv hz, hwp, hzp]
      exact Set.mem_singleton _
    · exact h k z hz hzp
  · rw [ω.property.2.2 k z hz, ψ.property.2.2 k z hz]

/-! ### Simple-pole functions -/

/-- **A meromorphic function on `X_σ` with a single simple pole, at `p`.** Its chart
coefficients are holomorphic off `p`, invariant under the frame-chart transitions off `p`,
and in every chart containing `p` they are `g(w) / (w - z_p)` near `z_p = φ_i p`, with `g`
holomorphic and `g(z_p) ≠ 0`. -/
structure ComplexFibreSimplePoleFunction (p : ComplexRationalPoint C σ) where
  /-- The chart coefficients. -/
  coeff : I → ℂ → ℂ
  analyticAt : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ≠ p →
    AnalyticAt ℂ (coeff i) z
  transition : ∀ (i j : I) (z : ℂ), z ∈ ((φ i).symm.trans (φ j)).source →
    (φ i).symm z ≠ p → coeff i z = coeff j (((φ i).symm.trans (φ j)) z)
  pole : ∀ i : I, p ∈ (φ i).source → ∃ g : ℂ → ℂ, AnalyticAt ℂ g ((φ i) p) ∧
    g ((φ i) p) ≠ 0 ∧ ∀ᶠ w in 𝓝[≠] ((φ i) p), coeff i w = g w / (w - (φ i) p)

/-- Every holomorphic one-form vanishes at `p` (in every chart containing `p`). This is
exactly the vanishing of the Mittag-Leffler obstruction for a simple pole at `p`. -/
def ComplexFibreFormsVanishAt (p : ComplexRationalPoint C σ) : Prop :=
  ∀ (ω : Forms) (i : I), p ∈ (φ i).source → ω.val i ((φ i) p) = 0

/-- **Mittag-Leffler for a simple pole on `X_σ`**: at every common zero of the holomorphic
one-forms there is a meromorphic function with a single simple pole. -/
def ComplexFibreMittagLefflerSimplePole : Prop :=
  ∀ p : ComplexRationalPoint C σ, ComplexFibreFormsVanishAt C σ hSmooth p →
    Nonempty (ComplexFibreSimplePoleFunction C σ hSmooth p)

namespace ComplexFibreSimplePoleFunction

variable {C σ hSmooth} {p : ComplexRationalPoint C σ}
  (f : ComplexFibreSimplePoleFunction C σ hSmooth p)

open Classical in
/-- The coefficients of `f · ω`, with the value at the pole given by the limit. -/
def mulCoeff (ω : I → ℂ → ℂ) (k : I) (z : ℂ) : ℂ :=
  if p ∈ (φ k).source ∧ z = (φ k) p then
    limUnder (𝓝[≠] z) (fun w => f.coeff k w * ω k w)
  else f.coeff k z * ω k z

theorem mulCoeff_of_symm_ne (ω : I → ℂ → ℂ) {k : I} {z : ℂ} (h : (φ k).symm z ≠ p) :
    f.mulCoeff ω k z = f.coeff k z * ω k z := by
  rw [mulCoeff, if_neg]
  rintro ⟨hk, rfl⟩
  exact h ((φ k).left_inv hk)

/-- Near the pole, `f · ω` agrees on a punctured neighbourhood with a holomorphic function. -/
theorem mul_eventuallyEq_analytic (ω : Forms) {k : I} (hk : p ∈ (φ k).source)
    (hω : ω.val k ((φ k) p) = 0) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E ((φ k) p) ∧
      (fun w => f.coeff k w * ω.val k w) =ᶠ[𝓝[≠] ((φ k) p)] E := by
  obtain ⟨g, hg, -, hfg⟩ := f.pole k hk
  obtain ⟨P, hP⟩ := ω.property.1 k _ ((φ k).map_source hk)
  refine ⟨fun w => g w * dslope (ω.val k) ((φ k) p) w,
    hg.mul hP.has_fpower_series_dslope_fslope.analyticAt, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with w hw hne
  have hne' : w ≠ (φ k) p := hne
  have hd : w - (φ k) p ≠ 0 := sub_ne_zero.mpr hne'
  rw [hw, dslope_of_ne _ hne', slope_def_field, hω, sub_zero]
  field_simp

theorem mulCoeff_eventuallyEq_at_pole (ω : Forms) {k : I} (hk : p ∈ (φ k).source)
    (hω : ω.val k ((φ k) p) = 0) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E ((φ k) p) ∧ f.mulCoeff ω.val k =ᶠ[𝓝 ((φ k) p)] E := by
  obtain ⟨E, hE, heq⟩ := f.mul_eventuallyEq_analytic ω hk hω
  refine ⟨E, hE, ?_⟩
  have hlim : Tendsto (fun w => f.coeff k w * ω.val k w) (𝓝[≠] ((φ k) p))
      (𝓝 (E ((φ k) p))) :=
    (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  filter_upwards [eventually_nhdsWithin_iff.mp heq] with w hw
  by_cases hwp : w = (φ k) p
  · subst hwp
    rw [mulCoeff, if_pos ⟨hk, rfl⟩]
    exact hlim.limUnder_eq
  · rw [mulCoeff, if_neg (fun h => hwp h.2)]
    exact hw hwp

variable (hvan : ComplexFibreFormsVanishAt C σ hSmooth p)
include hvan

theorem mulCoeff_analyticAt (ω : Forms) (k : I) {z : ℂ} (hz : z ∈ (φ k).target) :
    AnalyticAt ℂ (f.mulCoeff ω.val k) z := by
  by_cases hpz : p ∈ (φ k).source ∧ z = (φ k) p
  · obtain ⟨hk, rfl⟩ := hpz
    obtain ⟨E, hE, heq⟩ := f.mulCoeff_eventuallyEq_at_pole ω hk (hvan ω k hk)
    exact hE.congr heq.symm
  · have hsym : (φ k).symm z ≠ p := by
      intro h
      apply hpz
      have hk : p ∈ (φ k).source := h ▸ (φ k).map_target hz
      exact ⟨hk, by rw [← h, (φ k).right_inv hz]⟩
    have hprod : AnalyticAt ℂ (fun w => f.coeff k w * ω.val k w) z :=
      (f.analyticAt k z hz hsym).mul (ω.property.1 k z hz)
    refine hprod.congr ?_
    by_cases hk : p ∈ (φ k).source
    · filter_upwards [eventually_ne_nhds (fun h => hpz ⟨hk, h⟩)] with w hw
      rw [mulCoeff, if_neg (fun h => hw h.2)]
    · filter_upwards with w
      rw [mulCoeff, if_neg (fun h => hk h.1)]

omit hvan in
theorem mulCoeff_transition_of_ne (ω : Forms) (i j : I) {z : ℂ}
    (hz : z ∈ ((φ i).symm.trans (φ j)).source) (hzp : (φ i).symm z ≠ p) :
    f.mulCoeff ω.val i z =
      f.mulCoeff ω.val j (((φ i).symm.trans (φ j)) z) *
        deriv ((φ i).symm.trans (φ j)) z := by
  have hsymj : (φ j).symm (((φ i).symm.trans (φ j)) z) = (φ i).symm z := by
    change (φ j).symm ((φ j) ((φ i).symm z)) = _
    exact (φ j).left_inv hz.2
  rw [f.mulCoeff_of_symm_ne ω.val hzp, f.mulCoeff_of_symm_ne ω.val (hsymj ▸ hzp),
    f.transition i j z hz hzp, ω.property.2.1 i j z hz]
  ring

theorem mulCoeff_transition (ω : Forms) (i j : I) (z : ℂ)
    (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    f.mulCoeff ω.val i z =
      f.mulCoeff ω.val j (((φ i).symm.trans (φ j)) z) *
        deriv ((φ i).symm.trans (φ j)) z := by
  by_cases hzp : (φ i).symm z ≠ p
  · exact f.mulCoeff_transition_of_ne ω i j hz hzp
  push_neg at hzp
  set T := (φ i).symm.trans (φ j) with hTdef
  have hTan := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O i j
  have hTz : T z ∈ (φ j).target := (φ j).map_source hz.2
  have hR : AnalyticAt ℂ (fun w => f.mulCoeff ω.val j (T w) * deriv T w) z :=
    ((f.mulCoeff_analyticAt hvan ω j hTz).comp (hTan z hz)).mul (hTan.deriv z hz)
  apply complexFibreML_eq_of_nhdsNE (f.mulCoeff_analyticAt hvan ω i hz.1).continuousAt
    hR.continuousAt
  filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hz), self_mem_nhdsWithin]
    with w hw hwne
  refine f.mulCoeff_transition_of_ne ω i j hw fun hwp => hwne ?_
  rw [← (φ i).right_inv hw.1, ← (φ i).right_inv hz.1, hwp, hzp]
  exact Set.mem_singleton _

/-- The holomorphic one-form `f · ω`. -/
def mulForm (ω : Forms) : Forms :=
  ⟨f.mulCoeff ω.val, fun k z hz => f.mulCoeff_analyticAt hvan ω k hz,
    fun i j z hz => f.mulCoeff_transition hvan ω i j z hz, fun k z hz => by
      rw [mulCoeff, if_neg, ω.property.2.2 k z hz, mul_zero]
      rintro ⟨hk, rfl⟩
      exact hz ((φ k).map_source hk)⟩

theorem mulForm_val_of_symm_ne (ω : Forms) {k : I} {z : ℂ} (h : (φ k).symm z ≠ p) :
    (f.mulForm hvan ω).val k z = f.coeff k z * ω.val k z :=
  f.mulCoeff_of_symm_ne ω.val h

/-- **Multiplication by `f`** is a linear endomorphism of the holomorphic one-forms. -/
def mulEnd : Module.End ℂ Forms where
  toFun := f.mulForm hvan
  map_add' ω ψ := by
    apply complexFibreForm_ext_off_point C σ hSmooth p
    intro k z _ hzp
    change (f.mulForm hvan (ω + ψ)).val k z =
      (f.mulForm hvan ω).val k z + (f.mulForm hvan ψ).val k z
    rw [f.mulForm_val_of_symm_ne hvan _ hzp, f.mulForm_val_of_symm_ne hvan _ hzp,
      f.mulForm_val_of_symm_ne hvan _ hzp]
    change f.coeff k z * (ω.val k z + ψ.val k z) = _
    ring
  map_smul' c ω := by
    apply complexFibreForm_ext_off_point C σ hSmooth p
    intro k z _ hzp
    change (f.mulForm hvan (c • ω)).val k z = c * (f.mulForm hvan ω).val k z
    rw [f.mulForm_val_of_symm_ne hvan _ hzp, f.mulForm_val_of_symm_ne hvan _ hzp]
    change f.coeff k z * (c * ω.val k z) = _
    ring

include f in
/-- **The eigenvector argument.** On a preconnected `X_σ` of positive genus there is no
simple-pole function at a common zero of all holomorphic one-forms. -/
theorem false_of_formsVanishAt [PreconnectedSpace (ComplexRationalPoint C σ)]
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) : False := by
  haveI : Nontrivial Forms := Module.nontrivial_of_finrank_pos hg
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f.mulEnd hvan)
  obtain ⟨ω, hω⟩ := hμ.exists_hasEigenvector
  have happ := hω.apply_eq_smul
  obtain ⟨i, -, hi⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover p
  obtain ⟨g, hga, hg0, hfg⟩ := f.pole i hi
  have hnum : ∀ᶠ w in 𝓝 ((φ i) p), g w - μ * (w - (φ i) p) ≠ 0 :=
    (hga.continuousAt.sub (continuousAt_const.mul
      (continuousAt_id.sub continuousAt_const))).eventually_ne (by simpa using hg0)
  have hzero : ∀ᶠ w in 𝓝[≠] ((φ i) p), ω.val i w = 0 := by
    filter_upwards [hfg, self_mem_nhdsWithin, nhdsWithin_le_nhds hnum,
      nhdsWithin_le_nhds ((φ i).open_target.mem_nhds ((φ i).map_source hi))]
      with w hw hwne hnw hwt
    have hwne' : w ≠ (φ i) p := hwne
    have heig := congrFun (congrFun (congrArg Subtype.val happ) i) w
    have hsym : (φ i).symm w ≠ p := fun h => hwne' (by rw [← (φ i).right_inv hwt, h])
    change (f.mulForm hvan ω).val i w = μ * ω.val i w at heig
    rw [f.mulForm_val_of_symm_ne hvan ω hsym, hw] at heig
    have hd : w - (φ i) p ≠ 0 := sub_ne_zero.mpr hwne'
    have h1 : g w / (w - (φ i) p) * ω.val i w * (w - (φ i) p) = g w * ω.val i w := by
      field_simp
    have : (g w - μ * (w - (φ i) p)) * ω.val i w = 0 := by
      linear_combination (w - (φ i) p) * heig - h1
    exact (mul_eq_zero.mp this).resolve_left hnw
  have hev : ω.val i =ᶠ[𝓝 ((φ i) p)] 0 := by
    rcases (ω.property.1 i _ ((φ i).map_source hi)).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · exact h
    · obtain ⟨w, h1, h2⟩ := (h.and hzero).exists
      exact absurd h2 h1
  exact hω.2 (complexFibreForm_eq_zero_of_eventuallyEq_zero C σ hSmooth ω hi hev)

end ComplexFibreSimplePoleFunction

/-- **MDol (2): base-point-freeness from Mittag-Leffler.** On a preconnected `X_σ`, the
Mittag-Leffler property for simple poles gives `ComplexFibreCanonicalBasePointFreeness`. -/
theorem complexFibreCanonicalBasePointFreeness_of_mittagLeffler
    [PreconnectedSpace (ComplexRationalPoint C σ)]
    (hML : ComplexFibreMittagLefflerSimplePole C σ hSmooth) :
    ComplexFibreCanonicalBasePointFreeness C σ hSmooth := by
  intro hg p
  by_contra hp
  push_neg at hp
  obtain ⟨f⟩ := hML p hp
  exact f.false_of_formsVanishAt hp hg

end ArithCoh.Archimedean
