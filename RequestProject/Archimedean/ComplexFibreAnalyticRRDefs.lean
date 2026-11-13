module

public import RequestProject.Archimedean.ComplexFibreMittagLefflerCore
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Analytic Riemann–Roch on `X_σ`: divisors, `L(D)`, `Ω(D)` and the statement (theta T9)

* `ComplexFibreAnalyticDivisor C σ := ComplexRationalPoint C σ →₀ ℤ`, with
  `complexFibreAnalyticDivisorDeg`.
* **Orders.** Every order is Mathlib's `meromorphicOrderAt` of a chart coefficient,
  `meromorphicOrderAt (f i) (φ_i q)`, required in *every* frame chart containing `q`, so no chart
  choice enters. This is the analytic order a chart-meromorphic algebraic function `f ∈ K(X)`
  has (the shape used by rr/FaltingsArakelovAlgebraicMeromorphic*): an algebraic `f`, written in
  chart coefficients, satisfies `−D ≤ ord` exactly when `div f ≥ −D` at the complex points.
* `complexFibreAnalyticLSubmodule D` (`L(D)`): chart-invariant coefficient families,
  holomorphic at points outside `supp D`, and at `q ∈ supp D` meromorphic with
  `meromorphicOrderAt ≥ −D(q)`. The value at the finitely many points of `supp D` is
  normalised to `0`, so `L(D)` is a submodule of the plain coefficient space with no quotient.
* `complexFibreAnalyticOmegaSubmodule D` (`Ω(D) = H⁰(K − D)`): the same for one-form
  coefficients (transition with the chart derivative), with `meromorphicOrderAt ≥ D(q)`.
  For `D = 0` it is literally the space of holomorphic one-forms
  (`complexFibreAnalyticOmegaSubmodule_zero`), so `dim Ω(0) = g`.
* `ComplexFibreAnalyticRiemannRochAt D`: `L(D)` and `Ω(D)` are finite-dimensional and
  `h⁰(D) − h⁰(K − D) = deg D − g + 1`, with `g = complexFibreAnalyticGenus`.

Also proved here: the identity theorem for holomorphic functions on a preconnected `X_σ` and
**Liouville** (`complexFibreAnalyticL_zero_finrank`): on a compact connected `X_σ`, `L(0)` is
the constants, so `h⁰(0) = 1`. Hence `ComplexFibreAnalyticRiemannRochAt 0`.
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

local instance analyticRRDefsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Divisors -/

/-- A divisor on `X_σ`: a finitely supported integer function on the complex points. -/
abbrev ComplexFibreAnalyticDivisor := ComplexRationalPoint C σ →₀ ℤ

variable {C σ} in
/-- The degree of a divisor. -/
def complexFibreAnalyticDivisorDeg (D : ComplexFibreAnalyticDivisor C σ) : ℤ :=
  D.sum fun _ n => n

/-! ### Order bounds are submodule conditions -/

theorem complexFibreRR_order_add {F G : ℂ → ℂ} {z : ℂ} {m : WithTop ℤ}
    (hF : MeromorphicAt F z) (hG : MeromorphicAt G z)
    (hFo : m ≤ meromorphicOrderAt F z) (hGo : m ≤ meromorphicOrderAt G z) :
    m ≤ meromorphicOrderAt (F + G) z :=
  (le_min hFo hGo).trans (meromorphicOrderAt_add hF hG)

theorem complexFibreRR_order_smul (c : ℂ) {F : ℂ → ℂ} {z : ℂ} {m : WithTop ℤ}
    (hFo : m ≤ meromorphicOrderAt F z) :
    m ≤ meromorphicOrderAt (fun w => c * F w) z := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun w => (0 : ℂ) * F w) = fun _ => (0 : ℂ) := funext fun _ => zero_mul _
    rw [h0, meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ => rfl)]
    exact le_top
  · have h := meromorphicOrderAt_smul_of_ne_zero (f := F) (x := z)
      (analyticAt_const (v := c)) hc
    have he : ((fun _ : ℂ => c) • F) = fun w => c * F w := rfl
    rw [he] at h
    rw [h]
    exact hFo

/-! ### `L(D)` -/

/-- **`L(D)`**: meromorphic functions on `X_σ` with `div f ≥ −D`, as chart coefficients. -/
def complexFibreAnalyticLSubmodule (D : ComplexFibreAnalyticDivisor C σ) :
    Submodule ℂ (I → ℂ → ℂ) where
  carrier := {f |
    (∀ (i : I) (z : ℂ), z ∈ (φ i).target → D ((φ i).symm z) = 0 → AnalyticAt ℂ (f i) z) ∧
    (∀ (i : I) (z : ℂ), z ∈ (φ i).target → D ((φ i).symm z) ≠ 0 →
      f i z = 0 ∧ MeromorphicAt (f i) z ∧
        (((-D ((φ i).symm z) : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (f i) z) ∧
    (∀ (i j : I) (z : ℂ), z ∈ ((φ i).symm.trans (φ j)).source →
      f i z = f j (((φ i).symm.trans (φ j)) z)) ∧
    (∀ (i : I) (z : ℂ), z ∉ (φ i).target → f i z = 0)}
  zero_mem' := by
    refine ⟨fun _ _ _ _ => analyticAt_const, fun _ _ _ _ => ⟨rfl, analyticAt_const.meromorphicAt,
      le_of_le_of_eq le_top
        (meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ => rfl)).symm⟩,
      fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
    refine ⟨fun i z hz hD => (hf1 i z hz hD).add (hg1 i z hz hD), fun i z hz hD => ?_,
      fun i j z hz => ?_, fun i z hz => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hf2 i z hz hD
      obtain ⟨b1, b2, b3⟩ := hg2 i z hz hD
      refine ⟨?_, a2.add b2, complexFibreRR_order_add a2 b2 a3 b3⟩
      change f i z + g i z = 0
      rw [a1, b1, add_zero]
    · change f i z + g i z = f j _ + g j _
      rw [hf3 i j z hz, hg3 i j z hz]
    · change f i z + g i z = 0
      rw [hf4 i z hz, hg4 i z hz, add_zero]
  smul_mem' := by
    rintro c f ⟨hf1, hf2, hf3, hf4⟩
    refine ⟨fun i z hz hD => analyticAt_const.mul (hf1 i z hz hD), fun i z hz hD => ?_,
      fun i j z hz => ?_, fun i z hz => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hf2 i z hz hD
      refine ⟨?_, analyticAt_const.meromorphicAt.mul a2, complexFibreRR_order_smul c a3⟩
      change c * f i z = 0
      rw [a1, mul_zero]
    · change c * f i z = c * f j _
      rw [hf3 i j z hz]
    · change c * f i z = 0
      rw [hf4 i z hz, mul_zero]

/-! ### `Ω(D) = H⁰(K − D)` -/

/-- **`Ω(D)`**: meromorphic one-forms on `X_σ` with `div ω ≥ D`, as chart coefficients. -/
def complexFibreAnalyticOmegaSubmodule (D : ComplexFibreAnalyticDivisor C σ) :
    Submodule ℂ (I → ℂ → ℂ) where
  carrier := {ω |
    (∀ (i : I) (z : ℂ), z ∈ (φ i).target → D ((φ i).symm z) = 0 → AnalyticAt ℂ (ω i) z) ∧
    (∀ (i : I) (z : ℂ), z ∈ (φ i).target → D ((φ i).symm z) ≠ 0 →
      ω i z = 0 ∧ MeromorphicAt (ω i) z ∧
        ((D ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (ω i) z) ∧
    (∀ (i j : I) (z : ℂ), z ∈ ((φ i).symm.trans (φ j)).source →
      ω i z = ω j (((φ i).symm.trans (φ j)) z) * deriv ((φ i).symm.trans (φ j)) z) ∧
    (∀ (i : I) (z : ℂ), z ∉ (φ i).target → ω i z = 0)}
  zero_mem' := by
    refine ⟨fun _ _ _ _ => analyticAt_const, fun _ _ _ _ => ⟨rfl, analyticAt_const.meromorphicAt,
      le_of_le_of_eq le_top
        (meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ => rfl)).symm⟩,
      fun _ _ _ _ => (zero_mul _).symm, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
    refine ⟨fun i z hz hD => (hf1 i z hz hD).add (hg1 i z hz hD), fun i z hz hD => ?_,
      fun i j z hz => ?_, fun i z hz => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hf2 i z hz hD
      obtain ⟨b1, b2, b3⟩ := hg2 i z hz hD
      refine ⟨?_, a2.add b2, complexFibreRR_order_add a2 b2 a3 b3⟩
      change f i z + g i z = 0
      rw [a1, b1, add_zero]
    · change f i z + g i z = (f j _ + g j _) * _
      rw [hf3 i j z hz, hg3 i j z hz, add_mul]
    · change f i z + g i z = 0
      rw [hf4 i z hz, hg4 i z hz, add_zero]
  smul_mem' := by
    rintro c f ⟨hf1, hf2, hf3, hf4⟩
    refine ⟨fun i z hz hD => analyticAt_const.mul (hf1 i z hz hD), fun i z hz hD => ?_,
      fun i j z hz => ?_, fun i z hz => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hf2 i z hz hD
      refine ⟨?_, analyticAt_const.meromorphicAt.mul a2, complexFibreRR_order_smul c a3⟩
      change c * f i z = 0
      rw [a1, mul_zero]
    · change c * f i z = c * f j _ * _
      rw [hf3 i j z hz, mul_assoc]
    · change c * f i z = 0
      rw [hf4 i z hz, mul_zero]

/-- `Ω(0)` is literally the space of holomorphic one-forms. -/
theorem complexFibreAnalyticOmegaSubmodule_zero :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth 0 =
      complexFibreUnitCorrectedHolomorphicOneFormSubmodule C σ hSmooth := by
  ext ω
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨fun i z hz => h1 i z hz rfl, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨fun i z hz _ => h1 i z hz, fun _ _ _ h => absurd rfl h, h3, h4⟩

/-- `h⁰(K) = g`. -/
theorem complexFibreAnalyticOmega_zero_finrank :
    Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0) =
      complexFibreAnalyticGenus C σ hSmooth := by
  rw [complexFibreAnalyticOmegaSubmodule_zero]
  rfl

/-! ### The statement -/

/-- **Analytic Riemann–Roch at `D`** (theta T9 on `X_σ`):
`h⁰(D) − h⁰(K − D) = deg D − g + 1`, both spaces being finite-dimensional. -/
def ComplexFibreAnalyticRiemannRochAt (D : ComplexFibreAnalyticDivisor C σ) : Prop :=
  FiniteDimensional ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) ∧
  FiniteDimensional ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) ∧
  (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) : ℤ) -
      Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) =
    complexFibreAnalyticDivisorDeg D - complexFibreAnalyticGenus C σ hSmooth + 1

/-- Analytic Riemann–Roch for every divisor. -/
def ComplexFibreAnalyticRiemannRoch : Prop :=
  ∀ D : ComplexFibreAnalyticDivisor C σ, ComplexFibreAnalyticRiemannRochAt C σ hSmooth D

/-! ### Identity theorem for holomorphic functions and Liouville -/

/-- The constant function `c`. -/
def complexFibreAnalyticConst (c : ℂ) : complexFibreAnalyticLSubmodule C σ hSmooth 0 := by
  classical
  refine ⟨fun i z => if z ∈ (φ i).target then c else 0, ?_, ?_, ?_, ?_⟩
  · intro i z hz _
    refine (analyticAt_const (v := c)).congr ?_
    filter_upwards [(φ i).open_target.mem_nhds hz] with w hw
    change c = if w ∈ (φ i).target then c else 0
    rw [if_pos hw]
  · intro _ _ _ h
    exact absurd rfl h
  · intro i j z hz
    change (if z ∈ (φ i).target then c else 0) =
      if ((φ i).symm.trans (φ j)) z ∈ (φ j).target then c else 0
    rw [if_pos (show z ∈ (φ i).target from hz.1),
      if_pos (show ((φ i).symm.trans (φ j)) z ∈ (φ j).target from (φ j).map_source hz.2)]
  · intro i z hz
    simp only [if_neg hz]

/-- A holomorphic function vanishing near one point of a preconnected `X_σ` is zero. -/
theorem complexFibreAnalyticL_eq_zero_of_eventuallyEq_zero
    [PreconnectedSpace (ComplexRationalPoint C σ)]
    (f : complexFibreAnalyticLSubmodule C σ hSmooth 0)
    {q : ComplexRationalPoint C σ} {i : I} (hi : q ∈ (φ i).source)
    (h : f.val i =ᶠ[𝓝 ((φ i) q)] 0) : f = 0 := by
  classical
  have htrans : ∀ {x : ComplexRationalPoint C σ} {k l : I}, x ∈ (φ k).source →
      x ∈ (φ l).source → f.val l =ᶠ[𝓝 ((φ l) x)] 0 → f.val k =ᶠ[𝓝 ((φ k) x)] 0 := by
    intro x k l hk hl hx
    set T := (φ k).symm.trans (φ l)
    have hz : (φ k) x ∈ T.source := by
      refine ⟨(φ k).map_source hk, ?_⟩
      change (φ k).symm ((φ k) x) ∈ (φ l).source
      rw [(φ k).left_inv hk]
      exact hl
    have hTz : T ((φ k) x) = (φ l) x := by
      change (φ l) ((φ k).symm ((φ k) x)) = _
      rw [(φ k).left_inv hk]
    have hcont : Tendsto T (𝓝 ((φ k) x)) (𝓝 ((φ l) x)) := by
      have := T.continuousAt hz
      rwa [ContinuousAt, hTz] at this
    filter_upwards [T.open_source.mem_nhds hz, hcont.eventually hx] with w hw hw0
    simp only [Pi.zero_apply] at hw0 ⊢
    rw [f.property.2.2.1 k l w hw, hw0]
  let Z : Set (ComplexRationalPoint C σ) :=
    {x | ∃ k : I, x ∈ (φ k).source ∧ f.val k =ᶠ[𝓝 ((φ k) x)] 0}
  have hZopen : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨k, hk, hx⟩
    refine ⟨(φ k).source ∩ (φ k) ⁻¹' {z | f.val k =ᶠ[𝓝 z] 0}, ?_, ?_, ⟨hk, hx⟩⟩
    · rintro y ⟨hy, hy'⟩
      exact ⟨k, hy, hy'⟩
    · exact (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source
        isOpen_setOf_eventually_nhds
  have hZcl : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨k, -, hk⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover x
    have han : AnalyticAt ℂ (f.val k) ((φ k) x) :=
      f.property.1 k _ ((φ k).map_source hk) rfl
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact absurd ⟨k, hk, h0⟩ hx
    · obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      refine ⟨(φ k).source ∩ (φ k) ⁻¹' V, ?_,
        (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source hVo, ⟨hk, hxV⟩⟩
      rintro y ⟨hy, hyV⟩ ⟨l, hl, hyl⟩
      have hyk := htrans hy hl hyl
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
    have := htrans ((φ k).map_target hz) hl hlz
    rw [(φ k).right_inv hz] at this
    exact this.self_of_nhds
  · exact f.property.2.2.2 k z hz

/-- The global value of a holomorphic function, through the canonical chart at the point. -/
def complexFibreAnalyticLValue (f : complexFibreAnalyticLSubmodule C σ hSmooth 0)
    (q : ComplexRationalPoint C σ) : ℂ :=
  f.val ((complexFibreCanonicalUnitPartition C σ hSmooth).cover q).choose
    ((φ ((complexFibreCanonicalUnitPartition C σ hSmooth).cover q).choose) q)

theorem complexFibreAnalyticLValue_eq (f : complexFibreAnalyticLSubmodule C σ hSmooth 0)
    {q : ComplexRationalPoint C σ} {i : I} (hi : q ∈ (φ i).source) :
    complexFibreAnalyticLValue C σ hSmooth f q = f.val i ((φ i) q) := by
  set j := ((complexFibreCanonicalUnitPartition C σ hSmooth).cover q).choose
  have hj : q ∈ (φ j).source :=
    ((complexFibreCanonicalUnitPartition C σ hSmooth).cover q).choose_spec.2
  have hz : (φ j) q ∈ ((φ j).symm.trans (φ i)).source := by
    refine ⟨(φ j).map_source hj, ?_⟩
    change (φ j).symm ((φ j) q) ∈ (φ i).source
    rw [(φ j).left_inv hj]
    exact hi
  have h := f.property.2.2.1 j i _ hz
  have hT : ((φ j).symm.trans (φ i)) ((φ j) q) = (φ i) q := by
    change (φ i) ((φ j).symm ((φ j) q)) = _
    rw [(φ j).left_inv hj]
  rw [hT] at h
  exact h

theorem complexFibreAnalyticLValue_continuous (f : complexFibreAnalyticLSubmodule C σ hSmooth 0) :
    Continuous (complexFibreAnalyticLValue C σ hSmooth f) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨i, -, hi⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover q
  have hc : ContinuousAt (fun x => f.val i ((φ i) x)) q :=
    ((f.property.1 i _ ((φ i).map_source hi) rfl).continuousAt).comp ((φ i).continuousAt hi)
  refine hc.congr ?_
  filter_upwards [(φ i).open_source.mem_nhds hi] with x hx
  exact (complexFibreAnalyticLValue_eq C σ hSmooth f hx).symm

/-- **Liouville.** On a compact connected `X_σ`, every holomorphic function is constant. -/
theorem complexFibreAnalyticL_zero_eq_const [ConnectedSpace (ComplexRationalPoint C σ)]
    (f : complexFibreAnalyticLSubmodule C σ hSmooth 0) :
    ∃ c : ℂ, f = complexFibreAnalyticConst C σ hSmooth c := by
  classical
  letI : CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ
  obtain ⟨q₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((complexFibreAnalyticLValue_continuous C σ hSmooth f).norm.continuousOn)
  obtain ⟨i, -, hi⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover q₀
  set z₀ := (φ i) q₀
  have hz₀ : z₀ ∈ (φ i).target := (φ i).map_source hi
  have hd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (f.val i) z := by
    filter_upwards [(φ i).open_target.mem_nhds hz₀] with z hz
    exact (f.property.1 i z hz rfl).differentiableAt
  have hlm : IsLocalMax (norm ∘ f.val i) z₀ := by
    filter_upwards [(φ i).open_target.mem_nhds hz₀] with z hz
    have h1 := complexFibreAnalyticLValue_eq C σ hSmooth f ((φ i).map_target hz)
    rw [(φ i).right_inv hz] at h1
    have h2 := complexFibreAnalyticLValue_eq C σ hSmooth f hi
    change ‖f.val i z‖ ≤ ‖f.val i z₀‖
    rw [← h1, ← h2]
    exact hmax (Set.mem_univ _)
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hd hlm
  refine ⟨f.val i z₀, ?_⟩
  have hsub := complexFibreAnalyticL_eq_zero_of_eventuallyEq_zero C σ hSmooth
    (f - complexFibreAnalyticConst C σ hSmooth (f.val i z₀)) hi (by
      filter_upwards [hconst, (φ i).open_target.mem_nhds hz₀] with z hz hzt
      change f.val i z - (if z ∈ (φ i).target then f.val i z₀ else 0) = 0
      rw [if_pos hzt, hz, sub_self])
  exact sub_eq_zero.mp hsub

theorem complexFibreAnalyticConst_injective [Nonempty (ComplexRationalPoint C σ)] :
    Function.Injective (complexFibreAnalyticConst C σ hSmooth) := by
  intro a b h
  obtain ⟨i, -, hi⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover
    (Classical.arbitrary _)
  have := congrFun (congrFun (congrArg Subtype.val h) i) ((φ i) (Classical.arbitrary _))
  simpa [complexFibreAnalyticConst, (φ i).map_source hi] using this

/-- **`h⁰(0) = 1`.** -/
theorem complexFibreAnalyticL_zero_finrank [ConnectedSpace (ComplexRationalPoint C σ)] :
    Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth 0) = 1 := by
  classical
  have hone : complexFibreAnalyticConst C σ hSmooth 1 ≠ 0 := by
    intro h
    have h0 : complexFibreAnalyticConst C σ hSmooth 1 =
        complexFibreAnalyticConst C σ hSmooth 0 := by
      rw [h]
      apply Subtype.ext
      funext i z
      change (0 : ℂ) = if z ∈ (φ i).target then 0 else 0
      split_ifs <;> rfl
    exact one_ne_zero (complexFibreAnalyticConst_injective C σ hSmooth h0)
  apply finrank_eq_one_iff_of_nonzero' _ hone |>.mpr
  intro f
  obtain ⟨c, rfl⟩ := complexFibreAnalyticL_zero_eq_const C σ hSmooth f
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext i z
  change c * (if z ∈ (φ i).target then (1 : ℂ) else 0) = if z ∈ (φ i).target then c else 0
  split_ifs <;> simp

instance complexFibreAnalyticL_zero_finiteDimensional
    [ConnectedSpace (ComplexRationalPoint C σ)] :
    FiniteDimensional ℂ (complexFibreAnalyticLSubmodule C σ hSmooth 0) :=
  Module.finite_of_finrank_eq_succ (complexFibreAnalyticL_zero_finrank C σ hSmooth)

/-- **Riemann–Roch at `D = 0`**: `1 − g = 0 − g + 1`. -/
theorem complexFibreAnalyticRiemannRochAt_zero [ConnectedSpace (ComplexRationalPoint C σ)] :
    ComplexFibreAnalyticRiemannRochAt C σ hSmooth 0 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [complexFibreAnalyticOmegaSubmodule_zero]
    exact complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional_ofTheta C σ hSmooth
  · rw [complexFibreAnalyticL_zero_finrank, complexFibreAnalyticOmega_zero_finrank]
    simp [complexFibreAnalyticDivisorDeg]
    ring

end ArithCoh.Archimedean
