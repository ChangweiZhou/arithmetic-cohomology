module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRNormalize
public import RequestProject.Archimedean.ComplexFibreAnalyticRREffective

/-!
# Comparison maps between the spaces `L(E)`

* `complexFibreRRNormalize_memL` / `_memOmega`: normalised families land in `L(E)` / `Ω(E)`.
* `complexFibreRRL_ext` / `complexFibreRROmega_ext`: elements agreeing off a finite set are equal.
* `complexFibreRRLMono E E' hle : L(E) →ₗ L(E')`, injective, for `E ≤ E'`; hence every `L(E)`
  is finite-dimensional on a compact connected `X_σ` (`complexFibreAnalyticL_finiteDimensional`).
* `complexFibreRRLRestrict`: an element of `L(E')` with order `≥ -E` everywhere, as an element
  of `L(E)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance analyticRRMapsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

section Mem

variable (S : Finset (ComplexRationalPoint C σ)) (E : ComplexFibreAnalyticDivisor C σ)
  (hSE : ∀ q, E q ≠ 0 → q ∈ S)
  (F : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ℂ → ℂ)
  (hF1 : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      i).target → (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∉ S → AnalyticAt ℂ (F i) z)
include hSE hF1

theorem complexFibreRRNormalize_memL
    (hF2 : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ∈ S →
      MeromorphicAt (F i) z ∧ ((-E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (F i) z)
    (hF3 : ∀ (i j : I) (z : ℂ), z ∈ ((φ i).symm.trans (φ j)).source → (φ i).symm z ∉ S →
      F i z = F j (((φ i).symm.trans (φ j)) z)) :
    complexFibreRRNormalize (hSmooth := hSmooth) S E F ∈
      complexFibreAnalyticLSubmodule C σ hSmooth E := by
  have hF2' : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ∈ S →
      E ((φ i).symm z) = 0 → MeromorphicAt (F i) z ∧ 0 ≤ meromorphicOrderAt (F i) z := by
    intro i z hz hS hE
    obtain ⟨h1, h2⟩ := hF2 i z hz hS
    rw [hE, neg_zero] at h2
    exact ⟨h1, h2⟩
  refine ⟨fun i z hz hE => complexFibreRRNormalize_analyticAt S E F hF1 hF2' hz (Or.inr hE),
    fun i z hz hE => ?_, fun i j z hz => ?_,
    fun i z hz => complexFibreRRNormalize_off S E F hz⟩
  · have hS := hSE _ hE
    obtain ⟨hm, ho⟩ := complexFibreRRNormalize_order S E F hF1 hF2'
      (fun i z hz hE => (hF2 i z hz (hSE _ hE)).1) hz hE
    refine ⟨complexFibreRRNormalize_of_ne S E F hz hS hE, hm, ?_⟩
    rw [ho]
    exact (hF2 i z hz hS).2
  · have := complexFibreRRNormalize_transition S E (fun _ _ _ => 1) F hF1 hF2'
      (fun _ _ _ _ => analyticAt_const) (fun i j z hz hS => by rw [mul_one]; exact hF3 i j z hz hS)
      i j hz
    rw [mul_one] at this
    exact this

theorem complexFibreRRNormalize_memOmega
    (hF2 : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ∈ S →
      MeromorphicAt (F i) z ∧ ((E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (F i) z)
    (hF3 : ∀ (i j : I) (z : ℂ), z ∈ ((φ i).symm.trans (φ j)).source → (φ i).symm z ∉ S →
      F i z = F j (((φ i).symm.trans (φ j)) z) * deriv ((φ i).symm.trans (φ j)) z) :
    complexFibreRRNormalize (hSmooth := hSmooth) S E F ∈
      complexFibreAnalyticOmegaSubmodule C σ hSmooth E := by
  have hF2' : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ∈ S →
      E ((φ i).symm z) = 0 → MeromorphicAt (F i) z ∧ 0 ≤ meromorphicOrderAt (F i) z := by
    intro i z hz hS hE
    obtain ⟨h1, h2⟩ := hF2 i z hz hS
    rw [hE] at h2
    exact ⟨h1, h2⟩
  refine ⟨fun i z hz hE => complexFibreRRNormalize_analyticAt S E F hF1 hF2' hz (Or.inr hE),
    fun i z hz hE => ?_, fun i j z hz => ?_,
    fun i z hz => complexFibreRRNormalize_off S E F hz⟩
  · have hS := hSE _ hE
    obtain ⟨hm, ho⟩ := complexFibreRRNormalize_order S E F hF1 hF2'
      (fun i z hz hE => (hF2 i z hz (hSE _ hE)).1) hz hE
    refine ⟨complexFibreRRNormalize_of_ne S E F hz hS hE, hm, ?_⟩
    rw [ho]
    exact (hF2 i z hz hS).2
  · exact complexFibreRRNormalize_transition S E (fun i j => deriv ((φ i).symm.trans (φ j))) F
      hF1 hF2' (fun i j z hz =>
        (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O i j).deriv z hz)
      hF3 i j hz

end Mem

/-! ### Extensionality off a finite set -/

theorem complexFibreRRL_ext {E : ComplexFibreAnalyticDivisor C σ}
    (S : Finset (ComplexRationalPoint C σ)) (f g : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (h : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ∉ S → f.val i z = g.val i z) :
    f = g := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (φ i).target
  · by_cases hS : (φ i).symm z ∈ S
    · by_cases hE : E ((φ i).symm z) = 0
      · apply complexFibreML_eq_of_nhdsNE (f.property.1 i z hz hE).continuousAt
          (g.property.1 i z hz hE).continuousAt
        filter_upwards [complexFibreRR_eventually_ne_not_mem (S := S) hz] with w hw
        exact h i w hw.1 hw.2
      · rw [(f.property.2.1 i z hz hE).1, (g.property.2.1 i z hz hE).1]
    · exact h i z hz hS
  · rw [f.property.2.2.2 i z hz, g.property.2.2.2 i z hz]

theorem complexFibreRROmega_ext {E : ComplexFibreAnalyticDivisor C σ}
    (S : Finset (ComplexRationalPoint C σ))
    (f g : complexFibreAnalyticOmegaSubmodule C σ hSmooth E)
    (h : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → (φ i).symm z ∉ S → f.val i z = g.val i z) :
    f = g := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (φ i).target
  · by_cases hS : (φ i).symm z ∈ S
    · by_cases hE : E ((φ i).symm z) = 0
      · apply complexFibreML_eq_of_nhdsNE (f.property.1 i z hz hE).continuousAt
          (g.property.1 i z hz hE).continuousAt
        filter_upwards [complexFibreRR_eventually_ne_not_mem (S := S) hz] with w hw
        exact h i w hw.1 hw.2
      · rw [(f.property.2.1 i z hz hE).1, (g.property.2.1 i z hz hE).1]
    · exact h i z hz hS
  · rw [f.property.2.2.2 i z hz, g.property.2.2.2 i z hz]

/-! ### Restriction and monotonicity -/

theorem complexFibreRRL_meromorphicAt {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) : MeromorphicAt (f.val i) z := by
  by_cases hE : E ((φ i).symm z) = 0
  · exact (f.property.1 i z hz hE).meromorphicAt
  · exact (f.property.2.1 i z hz hE).2.1

theorem complexFibreRRL_order_ge {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) :
    ((-E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z := by
  by_cases hE : E ((φ i).symm z) = 0
  · rw [hE, neg_zero]
    exact (f.property.1 i z hz hE).meromorphicOrderAt_nonneg
  · exact (f.property.2.1 i z hz hE).2.2

/-- An element of `L(E')` with order `≥ -E` everywhere, as an element of `L(E)`. -/
def complexFibreRRLRestrict (E E' : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E')
    (hf : ∀ (i : I) (z : ℂ), z ∈ (φ i).target →
      ((-E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z) :
    complexFibreAnalyticLSubmodule C σ hSmooth E := by
  classical
  exact ⟨complexFibreRRNormalize (hSmooth := hSmooth) (E.support ∪ E'.support) E f.val,
    complexFibreRRNormalize_memL _ E (fun q hq => Finset.mem_union_left _
      (Finsupp.mem_support_iff.mpr hq)) f.val
      (fun i z hz hS => f.property.1 i z hz (Finsupp.notMem_support_iff.mp
        (fun h => hS (Finset.mem_union_right _ h))))
      (fun i z hz _ => ⟨complexFibreRRL_meromorphicAt f hz, hf i z hz⟩)
      (fun i j z hz _ => f.property.2.2.1 i j z hz)⟩

open Classical in
theorem complexFibreRRLRestrict_eq (E E' : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E') (hf) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ E.support ∪ E'.support) :
    (complexFibreRRLRestrict E E' f hf).val i z = f.val i z := by
  classical
  exact complexFibreRRNormalize_of_not_mem _ E f.val hz (by convert hS)

theorem complexFibreRRLMono_hord (E E' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, E q ≤ E' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E) (i : I) (z : ℂ) (hz : z ∈ (φ i).target) :
    ((-E' ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z :=
  le_trans (by exact_mod_cast neg_le_neg (hle _)) (complexFibreRRL_order_ge f hz)

/-- The inclusion `L(E) → L(E')` for `E ≤ E'`. -/
def complexFibreRRLMono (E E' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, E q ≤ E' q) :
    complexFibreAnalyticLSubmodule C σ hSmooth E →ₗ[ℂ]
      complexFibreAnalyticLSubmodule C σ hSmooth E' := by
  classical
  exact
    { toFun := fun f => complexFibreRRLRestrict E' E f (complexFibreRRLMono_hord E E' hle f)
      map_add' := fun f g => by
        apply complexFibreRRL_ext (E'.support ∪ E.support)
        intro i z hz hS
        rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply,
          complexFibreRRLRestrict_eq _ _ _ _ hz hS, complexFibreRRLRestrict_eq _ _ _ _ hz hS,
          complexFibreRRLRestrict_eq _ _ _ _ hz hS]
        rfl
      map_smul' := fun c f => by
        apply complexFibreRRL_ext (E'.support ∪ E.support)
        intro i z hz hS
        rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
          complexFibreRRLRestrict_eq _ _ _ _ hz hS, complexFibreRRLRestrict_eq _ _ _ _ hz hS]
        rfl }

open Classical in
theorem complexFibreRRLMono_apply_eq (E E' : ComplexFibreAnalyticDivisor C σ)
    (hle : ∀ q, E q ≤ E' q) (f : complexFibreAnalyticLSubmodule C σ hSmooth E) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ E'.support ∪ E.support) :
    (complexFibreRRLMono (hSmooth := hSmooth) E E' hle f).val i z = f.val i z :=
  complexFibreRRLRestrict_eq E' E f (complexFibreRRLMono_hord E E' hle f) hz hS

theorem complexFibreRRLMono_injective (E E' : ComplexFibreAnalyticDivisor C σ)
    (hle : ∀ q, E q ≤ E' q) : Function.Injective (complexFibreRRLMono (hSmooth := hSmooth) E E' hle) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply complexFibreRRL_ext (E'.support ∪ E.support)
  intro i z hz hS
  have h := congrFun (congrFun (congrArg Subtype.val hf) i) z
  rw [complexFibreRRLMono_apply_eq E E' hle f hz hS] at h
  exact h

/-- **Every `L(E)` is finite-dimensional.** -/
theorem complexFibreAnalyticL_finiteDimensional [ConnectedSpace (ComplexRationalPoint C σ)]
    (E : ComplexFibreAnalyticDivisor C σ) :
    FiniteDimensional ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) := by
  let Ep : ComplexFibreAnalyticDivisor C σ := E.mapRange (fun n => max n 0) (by simp)
  haveI := (complexFibreAnalyticRiemannRochAt_of_nonneg C σ hSmooth Ep
    (fun q => by simp [Ep])).1
  exact Module.Finite.of_injective _ (complexFibreRRLMono_injective E Ep
    (fun q => by simp [Ep]))

end ArithCoh.Archimedean
