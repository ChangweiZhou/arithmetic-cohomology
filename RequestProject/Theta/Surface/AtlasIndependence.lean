module

public import RequestProject.Theta.Core.Sections

/-!
# The genus does not depend on the atlas (milestone T3)

* `subAtlas U e …`: the atlas made of the charts `U.chart (e i)` of a bigger atlas `U` (when
  they still cover `M`);
* `holFormsRestrict`: restriction of forms from `U` to a covering sub-atlas, a linear
  isomorphism (`holFormsRestrict_injective`; `holFormsRestrict_surjective` extends a form chart
  by chart, the value being independent of the auxiliary chart by the chain rule);
* `genus_subAtlas`: `genus (subAtlas U e …) = genus U`;
* `unionAtlas S S' h`: the union of two holomorphically compatible atlases, and
  **`genus_eq_of_compatible`**: compatible atlases have the same genus.
-/

@[expose] public noncomputable section

open Set Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Plumbing

universe u

variable {M : Type u} [TopologicalSpace M]

section Sub

variable (U : FiniteHolAtlas M) {ι : Type u} (e : ι → U.ι) (ft : Fintype ι)
  (cov : ∀ p : M, ∃ i, p ∈ (U.chart (e i)).source)

/-- The sub-atlas of `U` made of the charts `U.chart (e i)`. -/
def subAtlas : FiniteHolAtlas M where
  ι := ι
  fintype := ft
  chart i := U.chart (e i)
  cover := cov
  holo i j := U.holo (e i) (e j)

theorem transition_subAtlas (i j : ι) :
    transition (subAtlas U e ft cov).chart i j = transition U.chart (e i) (e j) := rfl

/-- Restriction of holomorphic forms to a sub-atlas. -/
def holFormsRestrict : holForms U →ₗ[ℂ] holForms (subAtlas U e ft cov) where
  toFun ω := ⟨fun i => ω.1 (e i), fun i => ω.2.1 (e i), fun i z hz => ω.2.2.1 (e i) z hz,
    fun i j z hz => by
      rw [canonicalCocycle_coeff_of_mem _ hz]
      have := ω.2.2.2 (e i) (e j) z hz
      rw [canonicalCocycle_coeff_of_mem U (i := e i) (j := e j) hz] at this
      exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem holFormsRestrict_injective : Function.Injective (holFormsRestrict U e ft cov) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  have h0 : ∀ i z, ω.1 (e i) z = 0 := fun i z => by
    have := congrFun (congrFun (congrArg Subtype.val hω) i) z
    simpa [holFormsRestrict] using this
  refine Subtype.ext (funext fun k => funext fun z => ?_)
  change ω.1 k z = 0
  by_cases hz : z ∈ (U.chart k).target
  · obtain ⟨i, hi⟩ := cov ((U.chart k).symm z)
    have hsrc : z ∈ (transition U.chart k (e i)).source := ⟨hz, hi⟩
    rw [ω.2.2.2 k (e i) z hsrc, h0, mul_zero]
  · exact ω.2.2.1 k z hz

variable {U e ft cov}

/-- The chosen auxiliary sub-chart at a point. -/
def subIdx (p : M) : ι := (cov p).choose

theorem mem_subIdx (p : M) : p ∈ (U.chart (e (subIdx (cov := cov) p))).source := (cov p).choose_spec

/-- The extension value `τ'(z) · η_i(τ z)` computed through the sub-chart `i`. -/
def extVal (η : holForms (subAtlas U e ft cov)) (k : U.ι) (i : ι) (z : ℂ) : ℂ :=
  deriv (transition U.chart k (e i)) z * η.1 i (transition U.chart k (e i) z)

/-- The extension value does not depend on the auxiliary sub-chart. -/
theorem extVal_indep (η : holForms (subAtlas U e ft cov)) (k : U.ι) {i i' : ι} {z : ℂ}
    (hz : z ∈ (U.chart k).target) (hi : (U.chart k).symm z ∈ (U.chart (e i)).source)
    (hi' : (U.chart k).symm z ∈ (U.chart (e i')).source) :
    extVal η k i z = extVal η k i' z := by
  set p := (U.chart k).symm z
  have hki : z ∈ (transition U.chart k (e i)).source := ⟨hz, hi⟩
  have hki' : z ∈ (transition U.chart k (e i')).source := ⟨hz, hi'⟩
  have hτ : transition U.chart k (e i) z = U.chart (e i) p := rfl
  have hτ' : transition U.chart k (e i') z = U.chart (e i') p := rfl
  have hii' : U.chart (e i) p ∈ (transition U.chart (e i) (e i')).source := by
    refine ⟨(U.chart (e i)).map_source hi, ?_⟩
    show (U.chart (e i)).symm (U.chart (e i) p) ∈ (U.chart (e i')).source
    rw [(U.chart (e i)).left_inv hi]; exact hi'
  have hco := η.2.2.2 i i' (U.chart (e i) p) hii'
  rw [canonicalCocycle_coeff_of_mem (subAtlas U e ft cov) (i := i) (j := i') hii'] at hco
  have hpt : transition (subAtlas U e ft cov).chart i i' (U.chart (e i) p) = U.chart (e i') p := by
    change U.chart (e i') ((U.chart (e i)).symm (U.chart (e i) p)) = _
    rw [(U.chart (e i)).left_inv hi]
  rw [hpt, transition_subAtlas] at hco
  have hchain := transition_deriv_cocycle U.chart U.holo k (e i) (e i') hki hki'
  unfold extVal
  rw [hτ, hτ', hco, hchain, hτ]
  ring

open scoped Classical in
/-- The extension of a form on the sub-atlas to all charts of `U`. -/
def extFun (η : holForms (subAtlas U e ft cov)) (k : U.ι) (z : ℂ) : ℂ :=
  if z ∈ (U.chart k).target then extVal η k (subIdx (cov := cov) ((U.chart k).symm z)) z else 0

theorem extFun_eq (η : holForms (subAtlas U e ft cov)) (k : U.ι) {i : ι} {z : ℂ}
    (hz : z ∈ (U.chart k).target) (hi : (U.chart k).symm z ∈ (U.chart (e i)).source) :
    extFun η k z = extVal η k i z := by
  rw [extFun, if_pos hz]
  exact extVal_indep η k hz (mem_subIdx (cov := cov) _) hi

theorem differentiableAt_extVal (η : holForms (subAtlas U e ft cov)) (k : U.ι) (i : ι) {z : ℂ}
    (hz : z ∈ (transition U.chart k (e i)).source) : DifferentiableAt ℂ (extVal η k i) z := by
  have han := analyticOnNhd_of_mem_complexGroupoid (U.holo k (e i))
  have hd1 : DifferentiableAt ℂ (deriv (transition U.chart k (e i))) z :=
    ((han z hz).deriv).differentiableAt
  have hτ : DifferentiableAt ℂ (transition U.chart k (e i)) z := (han z hz).differentiableAt
  have hmem : transition U.chart k (e i) z ∈ (U.chart (e i)).target :=
    (transition U.chart k (e i)).map_source hz |>.2 |> fun _ =>
      (U.chart (e i)).map_source hz.2
  have hη : DifferentiableAt ℂ (η.1 i) (transition U.chart k (e i) z) :=
    (η.2.1 i).differentiableAt ((U.chart (e i)).open_target.mem_nhds hmem)
  exact hd1.mul (hη.comp z hτ)

theorem extFun_mem (η : holForms (subAtlas U e ft cov)) : extFun η ∈ holForms U := by
  refine ⟨fun k z hz => ?_, fun k z hz => by simp [extFun, hz], fun k l z hz => ?_⟩
  · -- holomorphy: locally `extFun = extVal` through a fixed sub-chart
    set i := subIdx (cov := cov) ((U.chart k).symm z)
    have hsrc : z ∈ (transition U.chart k (e i)).source := ⟨hz, mem_subIdx (cov := cov) _⟩
    have heq : extFun η k =ᶠ[𝓝 z] extVal η k i := by
      filter_upwards [(transition U.chart k (e i)).open_source.mem_nhds hsrc] with w hw
      exact extFun_eq η k hw.1 hw.2
    exact (heq.differentiableAt_iff.2 (differentiableAt_extVal η k i hsrc)).differentiableWithinAt
  · -- the cocycle
    set p := (U.chart k).symm z
    set i := subIdx (cov := cov) p
    have hi := mem_subIdx (cov := cov) p
    have hwl : transition U.chart k l z ∈ (U.chart l).target := (U.chart l).map_source hz.2
    have hpl : (U.chart l).symm (transition U.chart k l z) = p := (U.chart l).left_inv hz.2
    rw [extFun_eq η k hz.1 hi, extFun_eq η l hwl (by rw [hpl]; exact hi),
      canonicalCocycle_coeff_of_mem _ hz]
    have hki : z ∈ (transition U.chart k (e i)).source := ⟨hz.1, hi⟩
    have hli : transition U.chart k l z ∈ (transition U.chart l (e i)).source :=
      ⟨hwl, show (U.chart l).symm (transition U.chart k l z) ∈ (U.chart (e i)).source by
        rw [hpl]; exact hi⟩
    have hchain := transition_deriv_cocycle U.chart U.holo k l (e i) hz hki
    have hpt : transition U.chart l (e i) (transition U.chart k l z) =
        transition U.chart k (e i) z := by
      change U.chart (e i) ((U.chart l).symm (transition U.chart k l z)) = U.chart (e i) p
      rw [hpl]
    unfold extVal
    rw [hchain, hpt]
    ring

theorem holFormsRestrict_surjective : Function.Surjective (holFormsRestrict U e ft cov) := by
  intro η
  refine ⟨⟨extFun η, extFun_mem η⟩, Subtype.ext (funext fun i => funext fun z => ?_)⟩
  change extFun η (e i) z = η.1 i z
  by_cases hz : z ∈ (U.chart (e i)).target
  · have hi : (U.chart (e i)).symm z ∈ (U.chart (e i)).source := (U.chart (e i)).map_target hz
    rw [extFun_eq η (e i) hz hi, extVal, transition_deriv_self U.chart (e i) hz, one_mul]
    have : transition U.chart (e i) (e i) z = z := (U.chart (e i)).right_inv hz
    rw [this]
  · rw [extFun, if_neg hz]
    exact (η.2.2.1 i z hz).symm

variable (U e ft cov)

/-- Restriction to a covering sub-atlas is an isomorphism of holomorphic forms. -/
def holFormsRestrictEquiv : holForms U ≃ₗ[ℂ] holForms (subAtlas U e ft cov) :=
  LinearEquiv.ofBijective (holFormsRestrict U e ft cov)
    ⟨holFormsRestrict_injective U e ft cov, holFormsRestrict_surjective⟩

theorem genus_subAtlas : genus (subAtlas U e ft cov) = genus U :=
  (holFormsRestrictEquiv U e ft cov).finrank_eq.symm

end Sub

/-- An atlas whose charts are charts of `U` has the same genus as `U`. -/
theorem genus_eq_of_charts_eq (U S : FiniteHolAtlas M) (e : S.ι → U.ι)
    (he : ∀ i, S.chart i = U.chart (e i)) : genus S = genus U := by
  obtain ⟨ι, ft, ch, cov, holo⟩ := S
  change ι → U.ι at e
  change ∀ i, ch i = U.chart (e i) at he
  have hch : ch = fun i => U.chart (e i) := funext he
  subst hch
  exact genus_subAtlas U e ft cov

/-- The union of two atlases whose charts are pairwise holomorphically compatible. -/
def unionAtlas (S S' : FiniteHolAtlas M)
    (h : ∀ i j, transition (Sum.elim S.chart S'.chart) i j ∈ complexGroupoid) :
    FiniteHolAtlas M where
  ι := S.ι ⊕ S'.ι
  fintype := @instFintypeSum _ _ S.fintype S'.fintype
  chart := Sum.elim S.chart S'.chart
  cover p := let ⟨i, hi⟩ := S.cover p; ⟨Sum.inl i, hi⟩
  holo := h

/-- **The genus is independent of the atlas**: holomorphically compatible atlases have the same
genus. -/
theorem genus_eq_of_compatible (S S' : FiniteHolAtlas M)
    (h : ∀ i j, transition (Sum.elim S.chart S'.chart) i j ∈ complexGroupoid) :
    genus S = genus S' :=
  (genus_eq_of_charts_eq (unionAtlas S S' h) S Sum.inl fun _ => rfl).trans
    (genus_eq_of_charts_eq (unionAtlas S S' h) S' Sum.inr fun _ => rfl).symm

end ArithCoh.Theta
