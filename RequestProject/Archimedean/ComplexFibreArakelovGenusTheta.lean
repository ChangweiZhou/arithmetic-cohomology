module

public import RequestProject.Archimedean.ComplexFibreArakelovAreaDensity
public import RequestProject.Theta.Surface.AtlasIndependence

/-!
# M3 follow-up: the analytic genus of `X_σ` is the theta genus

For a finite frame partition `P`, the restriction
`complexFibreFormsToPartitionHolForms` from the actual holomorphic one-forms
(on the full, infinite frame atlas) to the junk-free forms `holForms S` of the
finite partition atlas `S = complexFibrePartitionHolAtlas P` is injective
(`complexFibreFormsToPartitionHolForms_injective`). Here it is shown surjective:
a junk-free family `η` on the finitely many frames extends to every frame chart
`k` by `w_k(z) = η_i(T_{ki} z) · T_{ki}'(z)` through any frame `i` at the point,
independently of `i` by the chain rule. Hence

* `complexFibreAnalyticGenus C σ hSmooth = ArithCoh.Theta.genus S`, and
* the same holds for every finite holomorphic atlas compatible with `S`
  (`ArithCoh.Theta.genus_eq_of_compatible`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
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

local instance arakelovGenusThetaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "S" => complexFibrePartitionHolAtlas C σ hSmooth P

/-- A chosen frame of `P` whose chart contains the point. -/
def complexFibrePartitionFrameAt (p : ComplexRationalPoint C σ) : P.frames :=
  ⟨(P.cover p).choose, (P.cover p).choose_spec.1⟩

theorem mem_complexFibrePartitionFrameAt (p : ComplexRationalPoint C σ) :
    p ∈ (φ (complexFibrePartitionFrameAt C σ hSmooth P p).val).source :=
  (P.cover p).choose_spec.2

/-- The extension value through the frame `i`: `η_i(T_{ki} z) · T_{ki}'(z)`. -/
def complexFibrePartitionExtVal (η : ArithCoh.Theta.holForms S) (k : I) (i : P.frames)
    (z : ℂ) : ℂ :=
  η.1 i (((φ k).symm.trans (φ i.val)) z) * deriv ((φ k).symm.trans (φ i.val)) z

theorem complexFibrePartitionExtVal_indep (η : ArithCoh.Theta.holForms S) (k : I)
    {i i' : P.frames} {z : ℂ} (hz : z ∈ (φ k).target)
    (hi : (φ k).symm z ∈ (φ i.val).source) (hi' : (φ k).symm z ∈ (φ i'.val).source) :
    complexFibrePartitionExtVal C σ hSmooth P η k i z =
      complexFibrePartitionExtVal C σ hSmooth P η k i' z := by
  set p := (φ k).symm z
  have hki : z ∈ ((φ k).symm.trans (φ i.val)).source := ⟨hz, hi⟩
  have hki' : z ∈ ((φ k).symm.trans (φ i'.val)).source := ⟨hz, hi'⟩
  have hii' : (φ i.val) p ∈ ((φ i.val).symm.trans (φ i'.val)).source := by
    refine ⟨(φ i.val).map_source hi, ?_⟩
    change (φ i.val).symm ((φ i.val) p) ∈ (φ i'.val).source
    rw [(φ i.val).left_inv hi]
    exact hi'
  have hco := η.2.2.2 i i' ((φ i.val) p) hii'
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem S (i := i) (j := i') hii'] at hco
  have hpt : ((φ i.val).symm.trans (φ i'.val)) ((φ i.val) p) = (φ i'.val) p := by
    change (φ i'.val) ((φ i.val).symm ((φ i.val) p)) = _
    rw [(φ i.val).left_inv hi]
  change η.1 i ((φ i.val) p) = deriv ((φ i.val).symm.trans (φ i'.val)) ((φ i.val) p) *
    η.1 i' (((φ i.val).symm.trans (φ i'.val)) ((φ i.val) p)) at hco
  rw [hpt] at hco
  have hchain := complexFibreFrameTransition_deriv_cocycle C σ hSmooth O k i.val i'.val hki hki'
  have hτ : ((φ k).symm.trans (φ i.val)) z = (φ i.val) p := rfl
  have hτ' : ((φ k).symm.trans (φ i'.val)) z = (φ i'.val) p := rfl
  unfold complexFibrePartitionExtVal
  rw [hchain, hτ, hτ', hco]
  ring

open scoped Classical in
/-- The extension of a form on the partition atlas to every frame chart. -/
def complexFibrePartitionExtFun (η : ArithCoh.Theta.holForms S) (k : I) (z : ℂ) : ℂ :=
  if z ∈ (φ k).target then
    complexFibrePartitionExtVal C σ hSmooth P η k
      (complexFibrePartitionFrameAt C σ hSmooth P ((φ k).symm z)) z
  else 0

theorem complexFibrePartitionExtFun_eq (η : ArithCoh.Theta.holForms S) (k : I)
    {i : P.frames} {z : ℂ} (hz : z ∈ (φ k).target) (hi : (φ k).symm z ∈ (φ i.val).source) :
    complexFibrePartitionExtFun C σ hSmooth P η k z =
      complexFibrePartitionExtVal C σ hSmooth P η k i z := by
  rw [complexFibrePartitionExtFun, if_pos hz]
  exact complexFibrePartitionExtVal_indep C σ hSmooth P η k hz
    (mem_complexFibrePartitionFrameAt C σ hSmooth P _) hi

theorem complexFibrePartitionExtVal_analyticAt (η : ArithCoh.Theta.holForms S) (k : I)
    (i : P.frames) {z : ℂ} (hz : z ∈ ((φ k).symm.trans (φ i.val)).source) :
    AnalyticAt ℂ (complexFibrePartitionExtVal C σ hSmooth P η k i) z := by
  have han := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O k i.val
  have hmem : ((φ k).symm.trans (φ i.val)) z ∈ (φ i.val).target :=
    (φ i.val).map_source hz.2
  have hηd : DifferentiableOn ℂ (η.1 i) (φ i.val).target := η.2.1 i
  have hη : AnalyticAt ℂ (η.1 i) (((φ k).symm.trans (φ i.val)) z) :=
    hηd.analyticAt ((φ i.val).open_target.mem_nhds hmem)
  exact (hη.comp (han z hz)).mul ((han.deriv) z hz)

theorem complexFibrePartitionExtFun_mem (η : ArithCoh.Theta.holForms S) :
    complexFibrePartitionExtFun C σ hSmooth P η ∈
      complexFibreUnitCorrectedHolomorphicOneFormSubmodule C σ hSmooth := by
  refine ⟨fun k z hz => ?_, fun k l z hz => ?_, fun k z hz => by
    simp [complexFibrePartitionExtFun, hz]⟩
  · set i := complexFibrePartitionFrameAt C σ hSmooth P ((φ k).symm z)
    have hsrc : z ∈ ((φ k).symm.trans (φ i.val)).source :=
      ⟨hz, mem_complexFibrePartitionFrameAt C σ hSmooth P _⟩
    have heq : complexFibrePartitionExtVal C σ hSmooth P η k i =ᶠ[𝓝 z]
        complexFibrePartitionExtFun C σ hSmooth P η k := by
      filter_upwards [((φ k).symm.trans (φ i.val)).open_source.mem_nhds hsrc] with w hw
      exact (complexFibrePartitionExtFun_eq C σ hSmooth P η k hw.1 hw.2).symm
    exact (complexFibrePartitionExtVal_analyticAt C σ hSmooth P η k i hsrc).congr heq
  · set p := (φ k).symm z
    set i := complexFibrePartitionFrameAt C σ hSmooth P p
    have hi := mem_complexFibrePartitionFrameAt C σ hSmooth P p
    have hwl : ((φ k).symm.trans (φ l)) z ∈ (φ l).target := (φ l).map_source hz.2
    have hpl : (φ l).symm (((φ k).symm.trans (φ l)) z) = p := (φ l).left_inv hz.2
    rw [complexFibrePartitionExtFun_eq C σ hSmooth P η k hz.1 hi,
      complexFibrePartitionExtFun_eq C σ hSmooth P η l hwl (by rw [hpl]; exact hi)]
    have hki : z ∈ ((φ k).symm.trans (φ i.val)).source := ⟨hz.1, hi⟩
    have hchain := complexFibreFrameTransition_deriv_cocycle C σ hSmooth O k l i.val hz hki
    have hpt : ((φ l).symm.trans (φ i.val)) (((φ k).symm.trans (φ l)) z) =
        ((φ k).symm.trans (φ i.val)) z := by
      change (φ i.val) ((φ l).symm (((φ k).symm.trans (φ l)) z)) = (φ i.val) p
      rw [hpl]
    unfold complexFibrePartitionExtVal
    rw [hchain, hpt]
    ring

/-- The glued global form. -/
def complexFibrePartitionExtForm (η : ArithCoh.Theta.holForms S) : Forms :=
  ⟨complexFibrePartitionExtFun C σ hSmooth P η, complexFibrePartitionExtFun_mem C σ hSmooth P η⟩

/-- **Gluing**: every junk-free form on the partition atlas is the restriction of
an actual holomorphic one-form. -/
theorem complexFibreFormsToPartitionHolForms_surjective :
    Function.Surjective (complexFibreFormsToPartitionHolForms C σ hSmooth P) := by
  intro η
  refine ⟨complexFibrePartitionExtForm C σ hSmooth P η,
    Subtype.ext (funext fun i => funext fun z => ?_)⟩
  change complexFibrePartitionExtFun C σ hSmooth P η i.val z = η.1 i z
  by_cases hz : z ∈ (φ i.val).target
  · have hi : (φ i.val).symm z ∈ (φ i.val).source := (φ i.val).map_target hz
    rw [complexFibrePartitionExtFun_eq C σ hSmooth P η i.val hz hi,
      complexFibrePartitionExtVal, complexFibreFrameTransition_deriv_self C σ hSmooth O i.val hz,
      mul_one]
    have hself : ((φ i.val).symm.trans (φ i.val)) z = z := (φ i.val).right_inv hz
    rw [hself]
  · rw [complexFibrePartitionExtFun, if_neg hz]
    exact (η.2.2.1 i z hz).symm

/-- The actual holomorphic one-forms are isomorphic to the theta forms of the
partition atlas. -/
def complexFibreFormsEquivPartitionHolForms :
    Forms ≃ₗ[ℂ] ArithCoh.Theta.holForms S :=
  LinearEquiv.ofBijective (complexFibreFormsToPartitionHolForms C σ hSmooth P)
    ⟨complexFibreFormsToPartitionHolForms_injective C σ hSmooth P,
      complexFibreFormsToPartitionHolForms_surjective C σ hSmooth P⟩

/-- **The analytic genus is the theta genus of the partition atlas.** -/
theorem complexFibreAnalyticGenus_eq_theta_genus :
    complexFibreAnalyticGenus C σ hSmooth = ArithCoh.Theta.genus S :=
  (complexFibreFormsEquivPartitionHolForms C σ hSmooth P).finrank_eq

/-- **The same for every finite holomorphic atlas compatible with the partition atlas.** -/
theorem complexFibreAnalyticGenus_eq_theta_genus_of_compatible
    (S' : ArithCoh.Jorgenson.Surface.FiniteHolAtlas (ComplexRationalPoint C σ))
    (h : ∀ i j, ArithCoh.Jorgenson.Degeneration.Conformal.transition
        (Sum.elim (complexFibrePartitionHolAtlas C σ hSmooth P).chart S'.chart) i j ∈
      ArithCoh.Jorgenson.Degeneration.Plumbing.complexGroupoid) :
    complexFibreAnalyticGenus C σ hSmooth = ArithCoh.Theta.genus S' :=
  (complexFibreAnalyticGenus_eq_theta_genus C σ hSmooth P).trans
    (ArithCoh.Theta.genus_eq_of_compatible _ S' h)

end ArithCoh.Archimedean
